-- Prove2me | solution 1 for SharpQMix.eq_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:39:23.652492+00:00
-- url     : https://prove2.me/submissions/e25d5c74-6b0b-4484-879a-c947ae6bcc76

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

set_option linter.unusedSimpArgs false

open Matrix
open scoped ComplexOrder MatrixOrder

open SharpQMix

namespace SQM15

variable {n : Type} [Fintype n] [DecidableEq n]

set_option linter.unusedSectionVars false

lemma contOn (A : Matrix n n ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  (Matrix.finite_real_spectrum (A := A)).continuousOn f

/-- `Re Tr(τ X†X) ≥ 0` for `τ ≥ 0`. -/
lemma tr_nonneg {τ : Matrix n n ℂ} (hτ : τ.PosSemidef) (X : Matrix n n ℂ) :
    0 ≤ (trace (τ * (Xᴴ * X))).re := by
  have h := (hτ.mul_mul_conjTranspose_same X).trace_nonneg
  have e : trace (τ * (Xᴴ * X)) = trace (X * τ * Xᴴ) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [e]
  exact (Complex.nonneg_iff.mp h).1

/-- A contraction `M` (with `1 - M†M = A†A + B†B`) has `Re Tr(τ M) ≤ Re Tr τ` for `τ ≥ 0`. -/
lemma re_tr_le {τ M A B : Matrix n n ℂ} (hτ : τ.PosSemidef)
    (hM : 1 - Mᴴ * M = Aᴴ * A + Bᴴ * B) : (trace (τ * M)).re ≤ (trace τ).re := by
  have h1 := tr_nonneg hτ (1 - M)
  have h2 := tr_nonneg hτ A
  have h3 := tr_nonneg hτ B
  have hτH : τᴴ = τ := hτ.1
  have hstar : (trace (τ * Mᴴ)).re = (trace (τ * M)).re := by
    have : trace (τ * Mᴴ) = star (trace (τ * M)) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hτH, Matrix.trace_mul_comm]
    rw [this]
    simp
  have e : (1 - M)ᴴ * (1 - M) = 1 - M - Mᴴ + (1 - (Aᴴ * A + Bᴴ * B)) := by
    rw [← hM, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring
  rw [e] at h1
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re] at h1
  linarith

/-- `1 - M†M` is a sum of two Gram matrices for `M = PS - SP`. -/
lemma comm_contraction {P S : Matrix n n ℂ} (hPH : Pᴴ = P) (hPP : P * P = P) (hSS : Sᴴ * S = 1) :
    1 - (P * S - S * P)ᴴ * (P * S - S * P) =
      ((1 - P) * S * (1 - P))ᴴ * ((1 - P) * S * (1 - P)) + (P * S * P)ᴴ * (P * S * P) := by
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have hPP' : ∀ X : Matrix n n ℂ, P * (P * X) = P * X := fun X => by
    rw [← Matrix.mul_assoc, hPP]
  have hSS' : ∀ X : Matrix n n ℂ, Sᴴ * (S * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, hPP,
    hPP', hSS, hSS']
  abel

/-- The trace norm of an anti-Hermitian `C` is `Re Tr(S (iC))` for a unitary `S`
(the sign of the Hermitian `iC`). -/
lemma traceNorm_antiherm (C : Matrix n n ℂ) (hC : Cᴴ = -C) :
    ∃ S : Matrix n n ℂ, Sᴴ * S = 1 ∧
      WildeQIT.traceNorm C = (trace (S * (Complex.I • C))).re := by
  set H := Complex.I • C with hH
  have hHsa : IsSelfAdjoint H := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, hH, Matrix.conjTranspose_smul, hC]
    simp [Complex.star_def]
  set sgn : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1 with hsgn
  set S := cfc sgn H with hS
  have hSsa : IsSelfAdjoint S := cfc_predicate sgn H
  have hSS : S * S = 1 := by
    rw [hS, ← cfc_mul sgn sgn H (contOn H sgn) (contOn H sgn)]
    have : (fun x => sgn x * sgn x) = fun _ => (1 : ℝ) := by
      funext x; simp only [hsgn]; split_ifs <;> norm_num
    rw [this, cfc_const_one ℝ H]
  refine ⟨S, ?_, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose, hSsa.star_eq]; exact hSS
  · unfold WildeQIT.traceNorm
    have hCC : Cᴴ * C = H * H := by
      rw [hC, hH, smul_mul_smul_comm, Complex.I_mul_I]
      simp
    have hsqrt : CFC.sqrt (Cᴴ * C) = cfc (fun x : ℝ => |x|) H := by
      rw [hCC]
      apply CFC.sqrt_unique
      · rw [← cfc_mul (fun x : ℝ => |x|) (fun x : ℝ => |x|) H (contOn H _) (contOn H _)]
        have : (fun x : ℝ => |x| * |x|) = fun x => x * x := by
          funext x; exact abs_mul_abs_self x
        rw [this, cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) H (contOn H _) (contOn H _),
          cfc_id' ℝ H hHsa]
      · exact cfc_nonneg (fun x _ => abs_nonneg x)
    have habs : cfc (fun x : ℝ => |x|) H = S * H := by
      have : (fun x : ℝ => |x|) = fun x => sgn x * x := by
        funext x
        simp only [hsgn]
        split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (not_le.mp h)]; ring
      rw [this, cfc_mul sgn (fun x : ℝ => x) H (contOn H _) (contOn H _), cfc_id' ℝ H hHsa]
    rw [hsqrt, habs]

/-- `‖[τ, P]‖₁ ≤ 1` for a density matrix `τ` and an orthogonal projection `P`. -/
lemma key {τ P : Matrix n n ℂ} (hτ : τ.PosSemidef) (htr : τ.trace = 1) (hPH : Pᴴ = P)
    (hPP : P * P = P) : WildeQIT.traceNorm (SharpQMix.comm τ P) ≤ 1 := by
  have hτH : τᴴ = τ := hτ.1
  have hC : (SharpQMix.comm τ P)ᴴ = -SharpQMix.comm τ P := by
    simp only [SharpQMix.comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hτH, hPH]
    abel
  obtain ⟨S, hSS, hnorm⟩ := traceNorm_antiherm _ hC
  rw [hnorm]
  have htr_eq : trace (S * (Complex.I • SharpQMix.comm τ P)) =
      trace (τ * (Complex.I • (P * S - S * P))) := by
    simp only [SharpQMix.comm, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub,
      Matrix.trace_sub]
    congr 2
    · rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [htr_eq]
  have hM : 1 - (Complex.I • (P * S - S * P))ᴴ * (Complex.I • (P * S - S * P)) =
      ((1 - P) * S * (1 - P))ᴴ * ((1 - P) * S * (1 - P)) + (P * S * P)ᴴ * (P * S * P) := by
    rw [← comm_contraction hPH hPP hSS, Matrix.conjTranspose_smul, smul_mul_smul_comm]
    congr 2
    simp [Complex.star_def]
  have := re_tr_le hτ hM
  rw [htr] at this
  simpa using this

lemma traceNorm_smul (r : ℝ) (hr : 0 ≤ r) (Y : Matrix n n ℂ) :
    WildeQIT.traceNorm ((r : ℂ) • Y) = r * WildeQIT.traceNorm Y := by
  unfold WildeQIT.traceNorm
  have hZ : 0 ≤ Yᴴ * Y :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self Y)
  have e : ((r : ℂ) • Y)ᴴ * ((r : ℂ) • Y) = ((r ^ 2 : ℝ) : ℂ) • (Yᴴ * Y) := by
    rw [Matrix.conjTranspose_smul, smul_mul_smul_comm]
    congr 1
    simp [Complex.conj_ofReal]
    ring
  have hs : CFC.sqrt (((r ^ 2 : ℝ) : ℂ) • (Yᴴ * Y)) = (r : ℂ) • CFC.sqrt (Yᴴ * Y) := by
    apply CFC.sqrt_unique
    · rw [smul_mul_smul_comm, CFC.sqrt_mul_sqrt_self _ hZ]
      congr 1
      push_cast
      ring
    · rw [Matrix.nonneg_iff_posSemidef]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Yᴴ * Y))).smul
        (Complex.zero_le_real.mpr hr)
  rw [e, hs, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

end SQM15

/-- **Eq. (15)** (arXiv:2609.39814v1, p. 2). For density matrices `ρ, σ` on a finite-dimensional
space and `P_t = {ρ > tσ}`, `‖[σ, P_t]‖₁ ≤ min{1, t⁻¹}` for every `t > 0`. -/
theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (t : ℝ) (ht : 0 < t) :
    WildeQIT.traceNorm (comm σ (layerProj ρ σ t)) ≤ min 1 t⁻¹ := by
  set X := ρ - (t : ℂ) • σ with hX
  set ind : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) with hind
  have hP : layerProj ρ σ t = cfc ind X := rfl
  set P := layerProj ρ σ t with hPdef
  have hσsa : IsSelfAdjoint σ := hσ.1.1
  have hρsa : IsSelfAdjoint ρ := hρ.1.1
  have hXsa : IsSelfAdjoint X := by
    rw [hX]
    refine hρsa.sub ?_
    have ht' : IsSelfAdjoint (t : ℂ) := by
      rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
    exact ht'.smul hσsa
  have hPsa : IsSelfAdjoint P := by rw [hP]; exact cfc_predicate ind X
  have hPH : Pᴴ = P := by rw [← Matrix.star_eq_conjTranspose]; exact hPsa.star_eq
  have hPP : P * P = P := by
    rw [hP, ← cfc_mul ind ind X (SQM15.contOn X _) (SQM15.contOn X _)]
    congr 1
    funext x
    simp only [hind, Set.indicator]
    split_ifs <;> norm_num
  have hcomm : Commute X P := by
    rw [hP]
    have := cfc_commute_cfc (fun x : ℝ => x) ind X
    rwa [cfc_id' ℝ X hXsa] at this
  have b1 : WildeQIT.traceNorm (comm σ P) ≤ 1 := SQM15.key hσ.1 hσ.2 hPH hPP
  have b2 : WildeQIT.traceNorm (comm σ P) ≤ t⁻¹ := by
    have e : comm σ P = ((t⁻¹ : ℝ) : ℂ) • comm ρ P := by
      have h1 : comm X P = 0 := by
        unfold SharpQMix.comm; rw [hcomm.eq, sub_self]
      have h2 : comm X P = comm ρ P - (t : ℂ) • comm σ P := by
        simp only [SharpQMix.comm, hX, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, smul_sub]
        abel
      rw [h1] at h2
      have h3 : (t : ℂ) • comm σ P = comm ρ P := by
        have := sub_eq_zero.mp h2.symm
        exact this.symm
      rw [← h3, smul_smul]
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [show ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 by push_cast; exact inv_mul_cancel₀ ht0, one_smul]
    rw [e, SQM15.traceNorm_smul _ (inv_nonneg.mpr ht.le)]
    have := SQM15.key hρ.1 hρ.2 hPH hPP
    calc t⁻¹ * WildeQIT.traceNorm (comm ρ P) ≤ t⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr ht.le)
      _ = t⁻¹ := mul_one _
  exact le_min b1 b2
