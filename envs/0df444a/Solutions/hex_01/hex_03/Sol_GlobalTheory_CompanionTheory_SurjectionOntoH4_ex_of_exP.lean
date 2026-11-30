-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.ex_of_exP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:03:17.314576+00:00
-- url     : https://prove2.me/submissions/77244277-8c41-406b-b21d-c76e135dca6a

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_6b.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExP
import Theorems.hex_4c.hex_a5.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_cech_d_eq_dZ
import Theorems.hex_90.hex_61.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_cech_d_aug

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution : ∀ {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (P : PM.{0} R ι),
    ExP P.M (fun h x => P.res h x) → P.Ex := by
  intro R _ ι _ P h
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨cech_d_aug P, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
  · rw [one_smul]
    exact h0 x fun i => congrFun hx i
  · obtain ⟨x, hx⟩ := h1 y ((cech_d_eq_dZ P 0 y).symm.trans hy)
    exact ⟨x, (funext hx).trans (one_smul _ _).symm⟩
  · obtain ⟨b, hb⟩ := h2 n y ((cech_d_eq_dZ P (n + 1) y).symm.trans hy)
    exact ⟨b, ((cech_d_eq_dZ P n b).trans hb).trans (one_smul _ _).symm⟩
end GlobalTheory.CompanionTheory.SurjectionOntoH4
