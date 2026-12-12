-- Prove2me | solution 1 for GlobalTheory.JetExp.norm_factorial_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T13:48:45.779951+00:00
-- url     : https://prove2.me/submissions/5df2ea3b-121d-40bf-9a14-6161781401b4

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_ee.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorialInvLe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD)
open GlobalTheory GlobalTheory.JetExp
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
theorem solution {l : ℕ} [Fact l.Prime] (n : ℕ) : ‖((n.factorial : ℂ_[l]))‖⁻¹ ≤ (l : ℝ) ^ (n : ℝ) := by
  have h : ((n.factorial : ℂ_[l])) = (((n.factorial : ℚ) : ℚ_[l]) : ℂ_[l]) := by simp
  rw [h, PadicComplex.norm_extends', Real.rpow_natCast, Padic.eq_padicNorm]
  have hne : ((n.factorial : ℚ)) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [padicNorm.eq_zpow_of_nonzero hne, padicValRat.of_nat]
  push_cast
  rw [← zpow_neg, neg_neg, ← zpow_natCast]
  have hl : (1:ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  apply zpow_le_zpow_right₀ hl
  exact_mod_cast padicValNat_factorial_le l n
