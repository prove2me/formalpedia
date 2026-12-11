-- Prove2me | solution 1 for MFInterchange.piBeta_pos_sum_one
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:57:12.625148+00:00
-- url     : https://prove2.me/submissions/029d30ab-87c4-4c58-8095-546e7b88137c

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_ea.hex_3c.Thm_MFInterchange_lemma_C_2
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

open Matrix Filter Topology

namespace PiBetaAux

open MFInterchange

/-- Extend a row vector by zeros. -/
def ext {d : ℕ} (r : Fin d → ℕ) (i : ℕ) : ℕ := if h : i < d then r ⟨i, h⟩ else 0

theorem ext_anti {d : ℕ} {r : Fin d → ℕ} (hr : Antitone r) : Antitone (ext r) := by
  intro i j hij
  unfold ext
  by_cases hj : j < d
  · rw [dif_pos hj, dif_pos (lt_of_le_of_lt hij hj)]
    exact hr (Fin.mk_le_mk.mpr hij)
  · rw [dif_neg hj]; exact Nat.zero_le _

/-- The Young diagram with row lengths `r`. -/
def diag {d : ℕ} (r : Fin d → ℕ) (hr : Antitone r) : YoungDiagram where
  cells := (Finset.range d ×ˢ Finset.range (ext r 0)).filter fun c => c.2 < ext r c.1
  isLowerSet := by
    rintro ⟨i2, j2⟩ ⟨i1, j1⟩ ⟨hi : i1 ≤ i2, hj : j1 ≤ j2⟩ hcell
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
      at hcell ⊢
    have h1 := ext_anti hr hi
    have h2 := ext_anti hr (Nat.zero_le i1)
    refine ⟨⟨by omega, by omega⟩, by omega⟩

theorem mem_diag {d : ℕ} {r : Fin d → ℕ} {hr : Antitone r} (i j : ℕ) :
    (i, j) ∈ diag r hr ↔ j < ext r i := by
  change (i, j) ∈ (Finset.range d ×ˢ Finset.range (ext r 0)).filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h2 := ext_anti hr (Nat.zero_le i)
    refine ⟨⟨?_, by omega⟩, h⟩
    by_contra hi
    simp [ext, hi] at h

theorem rowLen_diag {d : ℕ} {r : Fin d → ℕ} {hr : Antitone r} (i : ℕ) :
    (diag r hr).rowLen i = ext r i := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    have := (YoungDiagram.mem_iff_lt_rowLen (μ := diag r hr)).mpr h
    rw [mem_diag] at this
    omega
  · by_contra h
    rw [not_le] at h
    have := (mem_diag (hr := hr) i _).mpr h
    rw [YoungDiagram.mem_iff_lt_rowLen] at this
    omega

theorem colLen_diag {d : ℕ} {r : Fin d → ℕ} {hr : Antitone r} : (diag r hr).colLen 0 ≤ d := by
  by_contra h
  rw [not_le] at h
  have := (YoungDiagram.mem_iff_lt_colLen (μ := diag r hr) (i := d) (j := 0)).mpr h
  rw [mem_diag] at this
  simp [ext] at this

theorem card_eq_sum (μ : YoungDiagram) (d : ℕ) (h : μ.colLen 0 ≤ d) :
    μ.card = ∑ i : Fin d, μ.rowLen i := by
  have h' : μ.card = ∑ i ∈ Finset.range d, μ.rowLen i := by
    simp_rw [YoungDiagram.rowLen_eq_card]
    apply Finset.card_eq_sum_card_fiberwise
    exact fun c hc => Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le
      ((μ.colLen_anti 0 c.2 c.2.zero_le).trans h))
  rw [h', ← Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i)]

/-- The element of `Ω_{n,d}` with row vector `r`. -/
def mkOmega {d n : ℕ} (r : Fin d → ℕ) (hr : Antitone r) (hs : ∑ i, r i = n) : Omega d n :=
  ⟨diag r hr, by
    rw [card_eq_sum _ d colLen_diag, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowLen_diag]; simp [ext], colLen_diag⟩

theorem rows_mkOmega {d n : ℕ} (r : Fin d → ℕ) (hr : Antitone r) (hs : ∑ i, r i = n) (i : Fin d) :
    rows (mkOmega r hr hs) i = r i := by
  simp [rows, mkOmega, rowLen_diag, ext]


theorem omega_nonempty {d n : ℕ} (hd : 0 < d) : Nonempty (Omega d n) := by
  refine ⟨mkOmega (fun i : Fin d => if i = ⟨0, hd⟩ then n else 0) ?_ ?_⟩
  · intro i j hij
    by_cases hj : j = ⟨0, hd⟩
    · have hi : i = ⟨0, hd⟩ := by
        subst hj; ext; have := Fin.le_def.mp hij; simp at this ⊢; omega
      simp [hi, hj]
    · simp [hj]
  · simp

open scoped Matrix.Norms.Operator in
theorem exp_eigen_projector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P : Matrix ι ι ℂ) (c : ℂ) (h : A * P = c • P) :
    NormedSpace.exp A * P = Complex.exp c • P := by
  have hc : SemiconjBy P (algebraMap ℂ (Matrix ι ι ℂ) c) A := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, h]
  have he := hc.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, ← Complex.exp_eq_exp_ℂ] at he
  exact he

theorem exp_sector {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    NormedSpace.exp (-(β : ℂ) • Ham d n) * Pi a = (Real.exp (-β * energy a) : ℂ) • Pi a := by
  rw [Complex.ofReal_exp]
  apply exp_eigen_projector
  simp only [Matrix.smul_mul, MFInterchange.lemma_C_2 d n hd hn a, smul_smul, Complex.ofReal_mul,
    Complex.ofReal_neg]

theorem weighted_trace {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    (Matrix.trace (NormedSpace.exp (-(β : ℂ) • Ham d n) * Pi a)).re =
      Real.exp (-β * energy a) * (Matrix.trace (Pi a)).re := by
  rw [exp_sector hd hn, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

open ComplexOrder in
/-- The trace of a nonzero orthogonal projector is positive. -/
theorem trace_Pi_pos {d n : ℕ} (a : Omega d n) : 0 < (Matrix.trace (Pi a)).re := by
  obtain ⟨hne, hh, hid, -⟩ := KWSpectrum.Estimator.eq_2_4_projections a
  change Pi a ≠ 0 at hne
  change (Pi a)ᴴ = Pi a at hh
  change Pi a * Pi a = Pi a at hid
  have heq : ((Pi a)ᴴ * Pi a).trace = (Pi a).trace := by rw [hh, hid]
  have hnn : 0 ≤ ((Pi a)ᴴ * Pi a).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (Pi a)).trace_nonneg
  have hne0 : ((Pi a)ᴴ * Pi a).trace ≠ 0 := fun h =>
    hne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  have hpos : 0 < (Pi a).trace := heq ▸ lt_of_le_of_ne hnn (Ne.symm hne0)
  exact (Complex.lt_def.mp hpos).1

theorem Z_eq_sum {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) :
    Zβ d n β = ∑ b : Omega d n, Real.exp (-β * energy b) * (Matrix.trace (Pi b)).re := by
  have hs := (KWSpectrum.Estimator.eq_2_4_projections (@Classical.arbitrary (Omega d n) (omega_nonempty (by omega)))).2.2.2.2.1
  change (∑ b : Omega d n, Pi b) = 1 at hs
  unfold Zβ
  conv_lhs => arg 1; arg 1; rw [← Matrix.mul_one (NormedSpace.exp _), ← hs, Finset.mul_sum]
  rw [Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun b _ => weighted_trace hd hn β b

theorem Z_pos {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) : 0 < Zβ d n β := by
  rw [Z_eq_sum hd hn]
  exact Finset.sum_pos (fun b _ => mul_pos (Real.exp_pos _) (trace_Pi_pos b))
    (@Finset.univ_nonempty _ _ (omega_nonempty (by omega)))

theorem gibbs_weight_trace {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    piβ β a = (Real.exp (-β * energy a) * (Matrix.trace (Pi a)).re) / Zβ d n β := by
  simp only [piβ, rho, SysBathGibbs.gibbsPow, one_mul, Zβ, Real.rpow_neg_one, Matrix.smul_mul,
    exp_sector hd hn, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]
  ring

end PiBetaAux

open MFInterchange PiBetaAux

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    (∀ lam : Omega d n, 0 < piβ β lam) ∧ ∑ lam : Omega d n, piβ β lam = 1 := by
  refine ⟨fun lam => ?_, ?_⟩
  · rw [gibbs_weight_trace hd hn]
    exact div_pos (mul_pos (Real.exp_pos _) (trace_Pi_pos lam)) (Z_pos hd hn β)
  · simp_rw [gibbs_weight_trace hd hn β]
    rw [← Finset.sum_div, ← Z_eq_sum hd hn]
    exact div_self (Z_pos hd hn β).ne'
