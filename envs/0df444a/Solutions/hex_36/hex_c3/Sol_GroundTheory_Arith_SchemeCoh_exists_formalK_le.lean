-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_formalK_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:25:01.623257+00:00
-- url     : https://prove2.me/submissions/d01aebb5-fff5-4f80-ba5b-8f17e028e519

import Mathlib
import Definitions.hex_12.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalVanish
import Definitions.hex_b8.hex_b8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalCompare
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_6a.hex_3c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FormalFunctions
import Theorems.hex_b8.hex_f7.Thm_GroundTheory_Arith_SchemeCoh_exists_finite_affineCover
import Theorems.hex_05.hex_ea.Thm_GroundTheory_Arith_SchemeCoh_isSeparated_of_over
import Theorems.hex_0a.hex_a0.Thm_GroundTheory_Arith_SchemeCoh_cechK_succ_le
import Theorems.hex_8f.hex_6b.Thm_GroundTheory_Arith_SchemeCoh_exists_cechK_eq_pow_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  [X.Over (Spec (.of A))] {F : X.Modules}
variable [IsProper (X ↘ Spec (.of A))] (hF : IsCoherent F)
include hF
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (q : ℕ) : ∃ c, ∀ n, formalK I F q (n + c) ≤
    I ^ n • (⊤ : Submodule A (Sheaf.H.{u} (modulesAb F) q)) := by
  have := hF.1
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  have := isSeparated_of_over (A := A) (X := X)
  obtain ⟨ι, _, 𝔘, hUtop, hU⟩ := exists_finite_affineCover X
  obtain ⟨c, hc⟩ := exists_cechK_eq_pow_smul I hF 𝔘 hU q hUtop
  refine ⟨c, fun n => ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨zČ, rfl⟩ := (cechHLinearEquivH 𝔘 hUtop hU A (idealPow I F (n + c + 1)) q).surjective z
  rw [formalα, ← cechHLinearEquivH_naturality]
  have h2 := cechK_succ_le I 𝔘 q (n + c) (F := F) ⟨zČ, rfl⟩
  rw [hc n] at h2
  have hmem : cechH.linearMap 𝔘 A (idealPowι I F (n + c + 1)) q zČ ∈
      I ^ n • (⊤ : Submodule A (cechH (modulesAb F).obj 𝔘 q)) :=
    Submodule.smul_mono le_rfl le_top h2
  refine Submodule.smul_induction_on hmem (fun a ha y _ => ?_) (fun y y' hy hy' => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul ha trivial
  · rw [map_add]
    exact add_mem hy hy'
end GroundTheory.Arith.SchemeCoh
