-- Prove2me | Definitions.hex_37.hex_41.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Immersion
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Immersion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:36.129232+00:00
-- url     : https://prove2.me/theorems/3741fca1-ab7e-5775-a5a3-6a3779767065
-- title:
--   Immersion
-- statement:
--   Definitions and structural lemmas for Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/Immersion.lean

import Mathlib
import Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_2d.hex_d0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionProj
import Definitions.hex_93.hex_45.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionCech
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen
import Theorems.hex_70.hex_d5.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isAffineOpen_inter
import Theorems.hex_54.hex_3c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isInvertibleSheaf_twistingSheaf
import Theorems.hex_9c.hex_bd.Thm_GroundTheory_Arith_SchemeCoh_inter_eq_iInf
import Theorems.hex_ff.hex_08.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_pullbackUnitApp
import Theorems.hex_89.hex_01.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_isAffineHom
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
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}} (i : X ⟶ projectiveSpace A n)
  [IsClosedImmersion i]
instance isQuasicoherent_pushforward (F : X.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward i).obj F).IsQuasicoherent :=
  isQuasicoherent_pushforward_of_isAffineHom i F
omit [IsClosedImmersion i] in

theorem isInvertibleSheaf_twistingSheaf (k : ℤ) : IsInvertibleSheaf (twistingSheaf i k) := by
  intro x
  obtain ⟨j, hj⟩ : ∃ j, i.base x ∈ ProjSpace.stdOpen A n j :=
    Opens.mem_iSup.1 (by rw [ProjSpace.iSup_stdOpen]; trivial)
  exact ⟨i ⁻¹ᵁ ProjSpace.stdOpen A n j, hj, _,
    isBasisOn_pullbackUnitApp i (ProjTwist.isBasisOn_upow _ (ProjSpace.X_mem j) k)⟩
instance isQuasicoherent_twist (F : X.Modules) [F.IsQuasicoherent] (k : ℤ) :
    (twist i F k).IsQuasicoherent :=
  isQuasicoherent_tensor_of_invertible F (isInvertibleSheaf_twistingSheaf i k)
def pushforwardTwistIso (F : X.Modules) (k : ℤ) :
    ProjSpace.twist ((Scheme.Modules.pushforward i).obj F) k ≅
      (Scheme.Modules.pushforward i).obj (twist i F k) :=
  pushforwardTwistIso' i F k
variable [X.Over (Spec (.of A))] [i.IsOver (Spec (.of A))]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
def HLinearEquivPushforward (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) :
    Sheaf.H.{w'} (modulesAb F) p ≃ₗ[A]
      Sheaf.H.{w'} (modulesAb ((Scheme.Modules.pushforward i).obj F)) p :=
  have hUP : ⨆ j, ProjSpace.stdOpen A n j = ⊤ := ProjSpace.iSup_stdOpen
  have hUPaff : ∀ (m : ℕ) (t : Fin (m + 1) → Fin (n + 1)),
      IsAffineOpen (⨅ a, ProjSpace.stdOpen A n (t a)) := fun _ t => by
    rw [← inter_eq_iInf]
    exact ProjSpace.isAffineOpen_inter t
  have hUX : ⨆ j, i ⁻¹ᵁ ProjSpace.stdOpen A n j = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, ProjSpace.iSup_stdOpen]
    rfl
  have hUXaff : ∀ (m : ℕ) (t : Fin (m + 1) → Fin (n + 1)),
      IsAffineOpen (⨅ a, i ⁻¹ᵁ ProjSpace.stdOpen A n (t a)) := fun _ t => by
    have h := preimage_inter i (ProjSpace.stdOpen A n) t
    rw [← inter_eq_iInf (fun j => i ⁻¹ᵁ ProjSpace.stdOpen A n j) t, ← h]
    exact (ProjSpace.isAffineOpen_inter t).preimage i
  (cechHLinearEquivH (fun j => i ⁻¹ᵁ ProjSpace.stdOpen A n j) hUX hUXaff A F p).symm ≪≫ₗ
    (cechHPushforwardLinearEquiv i A F (ProjSpace.stdOpen A n) p).symm ≪≫ₗ
    cechHLinearEquivH (ProjSpace.stdOpen A n) hUP hUPaff A _ p
end ProjScheme
end
end GroundTheory.Arith.SchemeCoh


