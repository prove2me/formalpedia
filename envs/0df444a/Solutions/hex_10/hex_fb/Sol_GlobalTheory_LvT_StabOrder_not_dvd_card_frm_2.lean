-- Prove2me | solution 2 for GlobalTheory.LvT.StabOrder.not_dvd_card_frm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:28.883777+00:00
-- url     : https://prove2.me/submissions/9c5cf35c-d5a0-4b8c-8e1e-20196b998be7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_af.hex_fc.Thm_GlobalTheory_LvT_StabOrder_finite_and_prime_le_frm
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big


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
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word) (hT : (Pr.T u).Prime) (hn : n ≤ R.N R.m)
    (Λ : LevFam F.E F.K n SG) (Θ : LevQFam F.E F.K n Q) (p : DecoF F.E n ST SG Q)
    {G : Type} [Group G] (j : G →* FrmG Λ Θ) (hj : Function.Injective j) (hfix : ∀ g, j g • p = p) :
    ¬ Pr.T u ∣ Nat.card G := fun hd => by
  have h1 := (finite_and_prime_le_frm hF Λ Θ p j hj hfix).2 _ hT hd
  have h2 := hS.T_big u
  have h3 := Nat.mul_le_mul_left (2 * F.f) hn
  omega
end GlobalTheory.LvT.StabOrder
