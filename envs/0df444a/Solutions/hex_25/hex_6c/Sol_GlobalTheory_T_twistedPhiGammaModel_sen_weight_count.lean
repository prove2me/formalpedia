-- Prove2me | solution 1 for GlobalTheory.T.twistedPhiGammaModel_sen_weight_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:25:21.730437+00:00
-- url     : https://prove2.me/submissions/72e0cade-9fef-4bb2-a2ea-db02e9db13c8

import Mathlib
import Definitions.hex_bf.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCount
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_ed.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCountStatement
import Theorems.hex_ae.hex_47.Thm_GlobalTheory_ModelCount_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k G : Type} [Field k] [Group G] {l n : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l} (F : DFun R n G) {r : ℕ} {Dt : TopData n r} (M : ModTh F Dt), Dt.T1 l → Dt.T2 l → Dt.T3 l → ∀ N : Lats k n M.T.m, M.Model M.T N → (∀ i, M.Nstd i ≤ N i) → ∀ i, (∀ a : ℕ, a ≤ Dt.sg l i + 1 → sen ((F.D M.T).γ i) (N i) (a : k) = 0) ∧ (Dt.ty i = LType.G → ∑ j ∈ Finset.range (Dt.w i).toNat, sen ((F.D M.T).γ i) (N i) ((-Dt.w i + j : ℤ) : k) = Dt.d i) ∧ (Dt.ty i = LType.Bd → Dt.d i + ∑ a ∈ Finset.range ((Dt.wst i).toNat + 1), sen ((F.D M.T).γ i) (N i) (a : k) = r) := by
  first | exact @GlobalTheory.ModelCount.count | exact GlobalTheory.ModelCount.count | (intros; apply GlobalTheory.ModelCount.count <;> assumption)
end _root_.GlobalTheory.T
