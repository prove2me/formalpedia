-- Prove2me | solution 1 for GlobalTheory.SUSplit.smul_mem_UJset_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:21.565152+00:00
-- url     : https://prove2.me/submissions/02e24ac5-c4b8-435d-a34f-2f0cdd2a1c02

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
    c • x ∈ UJset ε ↔ x ∈ UJset ε := by
  have hcc := star_mul_self_of_norm hc
  show inUJ ε (c • x) ↔ inUJ ε x
  unfold inUJ
  have : (c • x)ᴴ * Jm ε * (c • x) = (star c * c) • (xᴴ * Jm ε * x) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [this, hcc, one_smul]
end GlobalTheory.SUSplit
