-- Prove2me | solution 1 for GlobalTheory.LvT.StabOrder.not_dvd_card_stabilizer_over
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:07.078675+00:00
-- url     : https://prove2.me/submissions/2a697701-ecec-43ca-b46e-240c128dfc35

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_10.hex_fb.Thm_GlobalTheory_LvT_StabOrder_not_dvd_card_frm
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
theorem solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime) (hn : n ≤ R.N R.m)
    (Λ : LevFam F.E F.K n SG) (Θ : LevQFam F.E F.K n Q) {G Z : Type} [Group G] [MulAction G Z]
    (j : G →* FrmG Λ Θ) (hj : Function.Injective j) (π : Z → DecoF F.E n ST SG Q) (hπ : ∀ g z, π (g • z) = j g • π z) (z : Z) :
    ¬ Pr.T u ∣ Nat.card (MulAction.stabilizer G z) := by
  exact not_dvd_card_frm hF hS u hT hn Λ Θ (π z) (j.comp (MulAction.stabilizer G z).subtype) (hj.comp Subtype.val_injective)
    fun g => (hπ g.1 z).symm.trans (congrArg π g.2)
