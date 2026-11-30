-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.LocalUnit.exists_adelic_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:00:13.879903+00:00
-- url     : https://prove2.me/submissions/21802d9c-3aee-4089-a9a8-aabd5d3e6622

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
import Theorems.hex_20.hex_3a.Thm_GlobalTheory_CompanionTheory_PlaneSA_LocalUnit_q_ext
import Theorems.hex_2e.hex_40.Thm_GlobalTheory_CompanionTheory_PlaneSA_LocalUnit_qmap_glue_mem
import Theorems.hex_a9.hex_46.Thm_GlobalTheory_CompanionTheory_PlaneSA_LocalUnit_qmap_glue_not_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (T : Finset (Pl F))
    (y : (u : Pl F) → (Q d β (Kp u))ˣ),
    ∃ Y : (Q d β (AF F))ˣ, (∀ u ∈ T, qmap (proj u) (Y : Q d β (AF F)) = y u) ∧
      ∀ u, u ∉ T → qmap (proj u) (Y : Q d β (AF F)) = 1 := by
  intro F _ _ d β T y
  classical
  have hl : glue T (fun u => ((y u : (Q d β (Kp u))ˣ) : Q d β (Kp u))) *
      glue T (fun u => (((y u)⁻¹ : (Q d β (Kp u))ˣ) : Q d β (Kp u))) = 1 := by
    refine q_ext fun u => ?_
    rw [map_mul, map_one]
    by_cases h : u ∈ T
    · rw [qmap_glue_mem T _ h, qmap_glue_mem T _ h]
      exact (y u).mul_inv
    · rw [qmap_glue_not_mem T _ h, qmap_glue_not_mem T _ h, one_mul]
  have hr : glue T (fun u => (((y u)⁻¹ : (Q d β (Kp u))ˣ) : Q d β (Kp u))) *
      glue T (fun u => ((y u : (Q d β (Kp u))ˣ) : Q d β (Kp u))) = 1 := by
    refine q_ext fun u => ?_
    rw [map_mul, map_one]
    by_cases h : u ∈ T
    · rw [qmap_glue_mem T _ h, qmap_glue_mem T _ h]
      exact (y u).inv_mul
    · rw [qmap_glue_not_mem T _ h, qmap_glue_not_mem T _ h, one_mul]
  exact ⟨⟨_, _, hl, hr⟩, fun u h => qmap_glue_mem T _ h, fun u h => qmap_glue_not_mem T _ h⟩
end GlobalTheory.CompanionTheory.PlaneSA.LocalUnit
