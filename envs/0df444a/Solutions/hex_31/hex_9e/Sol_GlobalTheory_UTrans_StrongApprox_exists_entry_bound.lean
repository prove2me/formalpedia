-- Prove2me | solution 1 for GlobalTheory.UTrans.StrongApprox.exists_entry_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:06.672876+00:00
-- url     : https://prove2.me/submissions/94729863-7dba-4afa-9418-e1431c42cf61

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAnisotropicOrthogonalBasisHermitian
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_13.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidAdjustIntegralAwayStatement
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_0a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryEqQuasiReflectionMulTransvectionsStatement
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOneStatement
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Theorems.hex_23.hex_09.Thm_GlobalTheory_UTrans_StrongApprox_natCast_smul_mem
import Theorems.hex_3c.hex_48.Thm_GlobalTheory_UTrans_StrongApprox_mem_scal
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.UTrans.StrongApprox
theorem _root_.solution {H : AddSubgroup (Fin n → R)}
    (hb : ∀ A : Matrix (Fin n) (Fin n) R, ∃ d : ℕ, 0 < d ∧ (d : R) • A ∈ stab H) :
    ∃ d : ℕ, 0 < d ∧ ∀ B ∈ stab H, ∀ i j, (d : R) * B i j ∈ scal H := by
  classical
  choose f hf0 hf using fun p : Fin n × Fin n => hb (Matrix.single p.1 p.2 1)
  have h1 : ∀ a b, ((∏ p, f p : ℕ) : R) • Matrix.single a b (1 : R) ∈ stab H := by
    intro a b
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ (a, b))
    rw [hk, mul_comm, Nat.cast_mul, mul_smul]
    exact natCast_smul_mem k (hf (a, b))
  have h0 : 0 < ∏ p, f p := Finset.prod_pos fun p _ => hf0 p
  generalize ∏ p, f p = d at h1 h0
  refine ⟨d * d, Nat.mul_pos h0 h0, fun B hB i j => ?_⟩
  rw [mem_scal]
  have e : (((d * d : ℕ) : R) * B i j) • (1 : Matrix (Fin n) (Fin n) R) =
      ∑ k, ((d : R) • Matrix.single k i (1 : R)) * B * ((d : R) • Matrix.single j k (1 : R)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_mul_single, smul_smul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · by_cases h : a = b <;> simp [h]
    · intro c _ hc; simp [hc]
    · simp
  rw [e]
  exact sum_mem fun k _ => mul_mem (mul_mem (h1 _ _) hB) (h1 _ _)
end GlobalTheory.UTrans.StrongApprox
