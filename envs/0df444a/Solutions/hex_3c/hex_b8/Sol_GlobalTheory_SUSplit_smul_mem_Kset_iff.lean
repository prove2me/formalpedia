-- Prove2me | solution 1 for GlobalTheory.SUSplit.smul_mem_Kset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:56:37.41922+00:00
-- url     : https://prove2.me/submissions/8cfbec56-8d10-4de2-8852-00e19bf63f81

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_c7.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocal
import Theorems.hex_6f.hex_b2.Thm_GlobalTheory_SUSplit_star_mul_self_of_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUSplit
variable {n : ℕ}
namespace GlobalTheory.SUSplit
theorem _root_.solution {ε : Fin n → Bool} {x : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : ‖c‖ = 1) :
    c • x ∈ Kset ε ↔ x ∈ Kset ε := by
  have hcc := star_mul_self_of_norm hc
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  show (c • x ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ c • x * Jm ε = Jm ε * (c • x)) ↔
    (x ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ x * Jm ε = Jm ε * x)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have e1 : c • x * star (c • x) = (c * star c) • (x * star x) := by
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e2 : c • x * Jm ε = c • (x * Jm ε) := Matrix.smul_mul _ _ _
  have e3 : Jm ε * (c • x) = c • (Jm ε * x) := Matrix.mul_smul _ _ _
  rw [e1, e2, e3, mul_comm, hcc, one_smul, smul_right_inj hc0]
end GlobalTheory.SUSplit
