-- Prove2me | solution 1 for GlobalTheory.LvT.StabOrder.prime_le_and_lt_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:17.246604+00:00
-- url     : https://prove2.me/submissions/a691aed4-8e74-4043-be9d-d2ca403df815

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_LvT_StabOrder_prime_le_and_lt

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
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution (hF : F.Ok) (hS : Sizes Pr W a) (u : Pr.Word)
    (Γ : Subgroup (UF F.E (R.N R.m - 1))) [Finite Γ] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card Γ) :
    p ≤ 2 * F.f * R.N R.m + 1 ∧ 2 * F.f * R.N R.m + 1 < Pr.T u :=
  prime_le_and_lt hF hS u (Nat.sub_le _ _) Γ hp hd
end GlobalTheory.LvT.StabOrder
