-- Prove2me | solution 2 for GlobalTheory.LvT.StabOrder.not_dvd_card_stepAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:21.029883+00:00
-- url     : https://prove2.me/submissions/ff37bbba-4ba3-4bc5-9d1c-155076f0120a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_a8.hex_03.Thm_GlobalTheory_LvT_StabOrder_rank_le
import Theorems.hex_43.hex_a1.Thm_GlobalTheory_LvT_StabOrder_not_dvd_card_stabilizer_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {F : Fields} {Pr : Primes F} {R : Ranks} {W : Wts F Pr.Word R} {a : ℝ}
variable {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 F.E))}
variable (sel : HeightOneSpectrum (𝓞 F.F) → HeightOneSpectrum (𝓞 F.E)) {S : Set ℕ} (mu : Tup F.F F.E F.K S)
  (cst : LocCst F (rowSG Pr sel mu)) (L : ChIdx F Pr R (QE sel (mu : Chr F.F F.E F.K)))
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime)
    (Tp : TopLev F Pr R (QE sel (mu : Chr F.F F.E F.K))) {j : ℕ} (hj : j ≤ R.m) (c : (stepAt sel mu cst L Tp u j).Cl) :
    ¬ Pr.T u ∣ Nat.card ((stepAt sel mu cst L Tp u j).Stab c) :=
  letI := (stepAt sel mu cst L Tp u j).actD c.1
  not_dvd_card_stabilizer_over hF hS u hT (rank_le R hj) (levGAt sel mu L Tp j c.1) (levQAt sel mu L Tp j c.1)
    (G := (stepAt sel mu cst L Tp u j).G c.1) (Z := (stepAt sel mu cst L Tp u j).D c.1)
    (MonoidHom.id _) Function.injective_id (fun p => p.1.1) (fun _ _ => rfl) _
end GlobalTheory.LvT.StabOrder
