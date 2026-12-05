-- Prove2me | solution 1 for GlobalTheory.T.quasiLogarithm_levelOne_defect_frobenius_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:50:59.550378+00:00
-- url     : https://prove2.me/submissions/a43c503c-f276-4a14-9f76-945680aa6703

import Mathlib
import Definitions.hex_db.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmLevelOneDefectFrobeniusPow
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_94.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmLevelOneDefectFrobeniusPowStatement
import Theorems.hex_b2.hex_bc.Thm_GlobalTheory_QLog_defect_frob_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (μ' : Fin d → MvPowerSeries (Fin d ⊕ Fin d) F.B), IsLift F.θ μ' → (∀ i, map F.θ (μ' i) = c.μ i) → ∀ (f g : MvPowerSeries (Fin d) F.Q) (a b : MvPowerSeries (Fin d) F.B), QL μ' ⊤ f → QL μ' ⊤ g → In (⊤ : Ideal F.B) (frob p F.s f - g) → map (algebraMap F.B F.Q) a = defect μ' p f → map (algebraMap F.B F.Q) b = defect μ' p g → c.ev 1 (map F.θ b) - c.ev 1 (map F.θ a) ^ p ∈ Ideal.span (algebraMap O (G.A 1) '' {o | ¬IsUnit o}) := by
  first | exact @GlobalTheory.QLog.defect_frob_pow | exact GlobalTheory.QLog.defect_frob_pow | (intros; apply GlobalTheory.QLog.defect_frob_pow <;> assumption)
