-- Prove2me | solution 1 for MFHeisGibbs.coherent_Pn_perp_bound
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T05:07:15.277948+00:00
-- url     : https://prove2.me/submissions/77203fca-5c27-4cfb-beb2-8838aa53fc82

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS
import Definitions.hex_40.hex_c1.Def_MFHeisGibbs_Supplement_Transfer
import Theorems.hex_0d.hex_73.Thm_MFHeisGibbs_theorem_2

open Matrix MFHeisGibbs MFHeisGibbs.Supplement MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace PnAux

variable {n : ℕ}

/-! ### Nonnegativity of the KMS norm -/

/-- `e^{−rH_n}`. -/
noncomputable def expH (n : ℕ) (r : ℝ) : Op n := NormedSpace.exp ((-(r : ℂ)) • Hn n)

theorem smulH_herm (r : ℝ) : ((-(r : ℂ)) • Hn n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (Hn_isHermitian n).eq]
  simp

theorem expH_herm (r : ℝ) : (expH n r).IsHermitian := (smulH_herm r).exp

theorem expH_mul (a b : ℝ) : expH n a * expH n b = expH n (a + b) := by
  unfold expH
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (Hn n)).smul_left _ |>.smul_right _)]
  congr 1
  push_cast
  rw [neg_add, add_smul]

theorem trace_expH_pos (r : ℝ) : 0 < trace (expH n r) := by
  have hsplit : expH n r = (expH n (r / 2))ᴴ * expH n (r / 2) := by
    rw [(expH_herm (r / 2)).eq, expH_mul]; congr 1; ring
  rw [hsplit]
  refine lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg ?_
  intro h
  have h0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm
  have hu : IsUnit (expH n (r / 2)) := Matrix.isUnit_exp _
  have : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
  exact hu.ne_zero h0

theorem partition_pos (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (trace_expH_pos (n := n) β)).1

theorem trace_expH_eq (β : ℝ) : trace (expH n β) = (partition β n : ℂ) := by
  have h := Complex.pos_iff.mp (trace_expH_pos (n := n) β)
  apply Complex.ext
  · rfl
  · simp [← h.2]

theorem rhoPow_eq (β a : ℝ) :
    rhoPow β a n = ((partition β n ^ (-a) : ℝ) : ℂ) • expH n (a * β) := rfl

theorem rhoPow_herm (β a : ℝ) : (rhoPow β a n).IsHermitian := by
  rw [rhoPow_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (expH_herm _).eq]
  simp

theorem rhoPow_mul (β a b : ℝ) : rhoPow β a n * rhoPow β b n = rhoPow β (a + b) n := by
  rw [rhoPow_eq, rhoPow_eq, rhoPow_eq, smul_mul_smul_comm, expH_mul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos β)]
  congr 2
  · ring_nf
  · ring

theorem trace_rho (β : ℝ) : trace (rhoPow β 1 n) = 1 := by
  rw [rhoPow_eq, trace_smul, one_mul, trace_expH_eq, smul_eq_mul, ← Complex.ofReal_mul,
    Real.rpow_neg_one, inv_mul_cancel₀ (partition_pos β).ne']
  simp

theorem kmsNormSq_nonneg (β : ℝ) (X : Op n) : 0 ≤ kmsNormSq β X := by
  set R := rhoPow β (1 / 4) n
  have hR : Rᴴ = R := (rhoPow_herm β (1 / 4)).eq
  have hP : rhoPow β (1 / 2) n = R * R := by rw [rhoPow_mul]; norm_num
  have key : kmsInner β X X = trace ((R * X * R)ᴴ * (R * X * R)) := by
    rw [kmsInner, hP, conjTranspose_mul, conjTranspose_mul, hR]
    rw [show R * R * Xᴴ * (R * R) * X = R * (R * Xᴴ * R * (R * X)) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h := (posSemidef_conjTranspose_mul_self (R * X * R)).trace_nonneg
  rw [← key] at h
  exact (Complex.nonneg_iff.mp h).1

end PnAux

open MFHeisGibbs PnAux

theorem solution (h : ℝ → ℂ) (hh : KMSRel h) (β : ℝ) (hβ : 0 ≤ β)
    (hm : 0 < mf β h) (n : ℕ) (hn : 2 ≤ n) (X : Op n) (hX : X ∈ hsPerp (Pn n)) :
    mf β h ^ 4 / (54 * Nf β h ^ 2) * kmsNormSq β X ≤ dirichlet β (LC β h n) X := by
  obtain ⟨h1, h2, -, -⟩ := theorem_2 h hh β hβ hm n hn
  exact (mul_le_mul_of_nonneg_right h2 (kmsNormSq_nonneg β X)).trans (h1 X hX)
