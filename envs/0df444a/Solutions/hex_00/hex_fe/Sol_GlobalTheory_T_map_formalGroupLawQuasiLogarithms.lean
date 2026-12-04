-- Prove2me | solution 1 for GlobalTheory.T.map_formalGroupLawQuasiLogarithms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:03.63916+00:00
-- url     : https://prove2.me/submissions/10f2730d-e53e-45f8-aba4-5f988de37c76

import Mathlib
import Definitions.hex_5a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithms
import Mathlib
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithmsStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_17.hex_1a.Thm_GlobalTheory_Katz_quasiLog_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k k' : Type) [Field k] [CharP k p] [Field k'] [CharP k' p] (σ : k →+* k') (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (hμ : IsLaw μ) (hμ' : IsLaw (fun i => MvPowerSeries.map σ (μ i))), ∀ f ∈ quasiLog p hμ, MvPowerSeries.map (frMap p σ) f ∈ quasiLog p hμ' ∧ (f ∈ intBy p k (Fin d) 1 → MvPowerSeries.map (frMap p σ) f ∈ intBy p k' (Fin d) 1) ∧ (∀ t, Red p (cob1 (fun i => Katz.lift p (μ i)) f) t → Red p (cob1 (fun i => Katz.lift p (MvPowerSeries.map σ (μ i))) (MvPowerSeries.map (frMap p σ) f)) (MvPowerSeries.map σ t)) ∧ ∀ w, RedV p (lin f) w → RedV p (lin (MvPowerSeries.map (frMap p σ) f)) (fun i => σ (w i)) := by
  first | exact @GlobalTheory.Katz.quasiLog_map | exact GlobalTheory.Katz.quasiLog_map | (intros; apply GlobalTheory.Katz.quasiLog_map <;> assumption)
end _root_.GlobalTheory.T
