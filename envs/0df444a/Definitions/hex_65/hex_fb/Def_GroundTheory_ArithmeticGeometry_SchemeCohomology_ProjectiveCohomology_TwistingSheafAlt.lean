-- Prove2me | Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:08:55.899408+00:00
-- url     : https://prove2.me/theorems/65fba1e0-21ed-5409-9054-91fbd1cfa7b5
-- title:
--   Twisting Sheaf Alt
-- statement:
--   Definitions and structural lemmas for Twisting Sheaf Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/TwistingSheafAlt.lean

import Mathlib
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
import Theorems.hex_54.hex_3c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isInvertibleSheaf_twistingSheaf
import Theorems.hex_c3.hex_e3.Thm_GroundTheory_Arith_SchemeCoh_app_smul
import Theorems.hex_d2.hex_c5.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_tensor_of_invertible
import Theorems.hex_b8.hex_d8.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_tensor_of_invertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]
end ProjTwist
section Iso
variable {X : Scheme.{u}}
theorem isCoherent_unit' : IsCoherent (𝟙_ X.Modules) := by
  refine ⟨isQuasicoherent_unit X, fun U _ => ?_⟩
  let one : Γ(𝟙_ X.Modules, U) := (1 : Γ(X, U))
  refine ⟨⟨{one}, ?_⟩⟩
  rw [eq_top_iff]
  intro m _
  have hm : m = (show Γ(X, U) from m) • one := (mul_one (show Γ(X, U) from m)).symm
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
theorem isCoherent_of_iso' {M N : X.Modules} (e : M ≅ N) (hM : IsCoherent M) :
    IsCoherent N := by
  obtain ⟨hq, hf⟩ := hM
  refine ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e hq, fun U hU => ?_⟩
  have := hf U hU
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := e.hom.app U
      map_add' := map_add _
      map_smul' := fun r m => Scheme.Modules.Hom.app_smul e.hom r m }
  refine Module.Finite.of_surjective φ fun n => ⟨e.inv.app U n, ?_⟩
  change (e.inv ≫ e.hom).app U n = n
  rw [e.inv_hom_id]
  rfl
end Iso
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
open ProjTwist
theorem isCoherent_twistingSheaf (k : ℤ) : IsCoherent (twistingSheaf (grading A n) k) :=
  isCoherent_of_iso' (λ_ _)
    (isCoherent_tensor_of_invertible isCoherent_unit' (isInvertibleSheaf_twistingSheaf k))
instance isQuasicoherent_twistingSheaf (k : ℤ) :
    (twistingSheaf (grading A n) k).IsQuasicoherent :=
  (isCoherent_twistingSheaf k).1
def twistTwistIso (G : (projectiveSpace A n).Modules) (a b : ℤ) :
    twist (twist G a) b ≅ twist G (a + b) :=
  α_ _ _ _ ≪≫ whiskerLeftIso G (twistMulIso a b)
def twistZero (G : (projectiveSpace A n).Modules) : twist G 0 ≅ G :=
  whiskerLeftIso G twistZeroIso ≪≫ ρ_ G
instance isQuasicoherent_twist (G : (projectiveSpace A n).Modules) [G.IsQuasicoherent] (k : ℤ) :
    (twist G k).IsQuasicoherent :=
  isQuasicoherent_tensor_of_invertible G (isInvertibleSheaf_twistingSheaf k)
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh


