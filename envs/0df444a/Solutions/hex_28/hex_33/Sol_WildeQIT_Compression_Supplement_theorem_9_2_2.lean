-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_9_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:17:20.472701+00:00
-- url     : https://prove2.me/submissions/c38f4a23-43cb-47a7-ab43-afdf318334ed

import Mathlib
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_41.hex_aa.Def_WildeQIT_QMemory_IsPOVM

open WildeQIT

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 9.2.2, p. 272.
-/


/-- **Theorem 9.2.2 (Measurement Achieves Fidelity)** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 272, (9.151)): for
`ρ, σ ∈ D(H)`, `F(ρ, σ) = min_{Λ_x} [∑_{x∈X} √(Tr{Λ_x ρ} Tr{Λ_x σ})]²`, "where the minimization
is with respect to all POVMs".

Formalization Note: the minimum is stated as its two clauses: (1) the bound (9.150) for every
POVM with any finite outcome set `X`, and (2) attainment by some POVM, with a finite outcome set
`Fin k`. `F` is the published squared fidelity `‖√ρ√σ‖₁²`; POVMs are the published
`WildeQIT.QMemory.IsPOVM`; `Tr{Λ_x ρ}` is real for these operators and its real part is taken. -/
theorem solution {n : Type} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) :
    (∀ (X : Type) [Fintype X] (Λ : X → Matrix n n ℂ), WildeQIT.QMemory.IsPOVM Λ →
      fidelity ρ σ ≤ (∑ x, Real.sqrt ((Λ x * ρ).trace.re * (Λ x * σ).trace.re)) ^ 2) ∧
    ∃ (k : ℕ) (Λ : Fin k → Matrix n n ℂ), WildeQIT.QMemory.IsPOVM Λ ∧
      fidelity ρ σ = (∑ x, Real.sqrt ((Λ x * ρ).trace.re * (Λ x * σ).trace.re)) ^ 2 := by
        open scoped ComplexOrder MatrixOrder in
        open Matrix in (
        have hsub : ∀ (X : Matrix n n ℂ) (f g : ℝ → ℝ),
            cfc f X - cfc g X = cfc (fun x => f x - g x) X := fun X f g =>
          (cfc_sub f g X (Matrix.finite_real_spectrum.continuousOn _)
            (Matrix.finite_real_spectrum.continuousOn _)).symm
        have hre : ∀ z : ℂ, 0 ≤ z → 0 ≤ z.re := fun z h => by simpa using (Complex.le_def.mp h).1
        have hmul : ∀ (X : Matrix n n ℂ), IsSelfAdjoint X → ∀ (f g : ℝ → ℝ),
            cfc f X * cfc g X = cfc (fun x => f x * g x) X := fun X hX f g =>
          (cfc_mul f g X (Matrix.finite_real_spectrum.continuousOn _)
            (Matrix.finite_real_spectrum.continuousOn _)).symm
        have hCS : ∀ A B : Matrix n n ℂ, ‖(A*B).trace‖^2 ≤ (A*Aᴴ).trace.re * (Bᴴ*B).trace.re := by
          intro A B
          have h1 : (A*B).trace = ∑ p : n × n, A p.1 p.2 * B p.2 p.1 := by
            simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
          have h2 : (A*Aᴴ).trace.re = ∑ p : n × n, ‖A p.1 p.2‖^2 := by
            simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
          have h3 : (Bᴴ*B).trace.re = ∑ p : n × n, ‖B p.2 p.1‖^2 := by
            simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Complex.conj_mul',
              ← Complex.ofReal_pow]
          rw [h1, h2, h3]
          calc ‖∑ p : n × n, A p.1 p.2 * B p.2 p.1‖^2
              ≤ (∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.2 p.1‖)^2 := by
                gcongr
                exact (norm_sum_le _ _).trans (by simp [norm_mul])
            _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hρp : ρ.PosSemidef := hρ.1
        have hσp : σ.PosSemidef := hσ.1
        set a := CFC.sqrt ρ with ha_def
        set b := CFC.sqrt σ with hb_def
        have ha : aᴴ = a := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
        have hb : bᴴ = b := (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq
        have haa : a * a = ρ := CFC.sqrt_mul_sqrt_self ρ hρp.nonneg
        have hbb : b * b = σ := CFC.sqrt_mul_sqrt_self σ hσp.nonneg
        set M := a * b with hM_def
        set P := CFC.sqrt (Mᴴ * M) with hP_def
        have hPpsd : P.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
        have hPh : Pᴴ = P := hPpsd.isHermitian.eq
        have hPsa : IsSelfAdjoint P := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
        have hPP : P * P = Mᴴ * M :=
          CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg
        have hPid : cfc (fun x : ℝ => x) P = P := cfc_id' ℝ P
        have hrF : rootFidelity ρ σ = P.trace.re := rfl
        clear_value a b M P
        refine ⟨?_, ?_⟩
        · set Q := cfc (fun x : ℝ => x⁻¹) P with hQ_def
          have hQh : Qᴴ = Q := (cfc_predicate (fun x : ℝ => x⁻¹) P : IsSelfAdjoint Q)
          have hQPP : Q * (P * P) = P := by
            calc Q * (P * P) = cfc (fun x : ℝ => x⁻¹) P * (cfc (fun x : ℝ => x) P * cfc (fun x : ℝ => x) P) := by
                  rw [hPid]
              _ = cfc (fun x : ℝ => x⁻¹ * (x * x)) P := by rw [hmul P hPsa, hmul P hPsa]
              _ = cfc (fun x : ℝ => x) P := cfc_congr (fun x _ => by
                  by_cases hx : x = 0
                  · simp [hx]
                  · field_simp)
              _ = P := hPid
          have hR : (1 - (Q * Mᴴ) * (Q * Mᴴ)ᴴ).PosSemidef := by
            have : (Q * Mᴴ) * (Q * Mᴴ)ᴴ = cfc (fun x : ℝ => x⁻¹ * (x * x) * x⁻¹) P := by
              rw [conjTranspose_mul, hQh, conjTranspose_conjTranspose]
              calc Q * Mᴴ * (M * Q) = Q * (P * P) * Q := by rw [hPP]; simp only [mul_assoc]
                _ = cfc (fun x : ℝ => x⁻¹) P * (cfc (fun x : ℝ => x) P * cfc (fun x : ℝ => x) P)
                    * cfc (fun x : ℝ => x⁻¹) P := by rw [hPid]
                _ = _ := by rw [hmul P hPsa, hmul P hPsa, hmul P hPsa]
            rw [this, ← cfc_const_one ℝ P, hsub]
            · rw [← nonneg_iff_posSemidef]
              apply cfc_nonneg
              intro x _
              by_cases hx : x = 0
              · simp [hx]
              · field_simp; simp
          intro X _ Λ hΛ
          obtain ⟨hΛp, hΛs⟩ := hΛ
          have hW : P.trace = ∑ x, (Q * Mᴴ * a * Λ x * b).trace := by
            have hPQ : P = Q * Mᴴ * M := by rw [mul_assoc, ← hPP, hQPP]
            rw [← trace_sum]
            congr 1
            calc P = Q * Mᴴ * a * (∑ x, Λ x) * b := by rw [hΛs, hPQ, hM_def]; simp [mul_assoc]
              _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]
          have hterm : ∀ x, ‖(Q * Mᴴ * a * Λ x * b).trace‖ ≤
              Real.sqrt ((Λ x * ρ).trace.re * (Λ x * σ).trace.re) := by
            intro x
            obtain ⟨c, hc_def⟩ : ∃ c, c = CFC.sqrt (Λ x) := ⟨_, rfl⟩
            have hc : cᴴ = c := by rw [hc_def]; exact (CFC.sqrt_nonneg (Λ x)).posSemidef.isHermitian.eq
            have hcc : c * c = Λ x := by rw [hc_def]; exact CFC.sqrt_mul_sqrt_self _ (hΛp x).nonneg
            obtain ⟨W, hW_def⟩ : ∃ W, W = Q * Mᴴ := ⟨_, rfl⟩
            rw [← hW_def] at hR
            rw [← hW_def]
            have e1 : (W * a * Λ x * b).trace = ((c * b * W) * (a * c)).trace := by
              calc (W * a * Λ x * b).trace = (b * (W * a * (c * c))).trace := by
                    rw [hcc, trace_mul_comm]
                _ = ((b * W * a * c) * c).trace := by simp only [mul_assoc]
                _ = (c * (b * W * a * c)).trace := by rw [trace_mul_comm]
                _ = _ := by simp only [mul_assoc]
            have k1 : (c * b * W) * (c * b * W)ᴴ = (c * b) * (W * Wᴴ) * (c * b)ᴴ := by
              simp only [conjTranspose_mul, mul_assoc]
            have k2 : ((c * b) * (1 : Matrix n n ℂ) * (c * b)ᴴ).trace = (Λ x * σ).trace := by
              rw [conjTranspose_mul, hb, hc, mul_one]
              calc (c * b * (b * c)).trace = (c * (σ * c)).trace := by rw [← hbb]; simp only [mul_assoc]
                _ = (σ * c * c).trace := by rw [trace_mul_comm]
                _ = (Λ x * σ).trace := by rw [mul_assoc, hcc, trace_mul_comm]
            have k3 := hre _ (hR.mul_mul_conjTranspose_same (c * b)).trace_nonneg
            rw [mul_sub, sub_mul, trace_sub, k2, Complex.sub_re, ← k1] at k3
            have k4 : ((a * c)ᴴ * (a * c)).trace = (Λ x * ρ).trace := by
              rw [conjTranspose_mul, ha, hc]
              calc (c * a * (a * c)).trace = (c * (ρ * c)).trace := by rw [← haa]; simp only [mul_assoc]
                _ = (ρ * c * c).trace := by rw [trace_mul_comm]
                _ = (Λ x * ρ).trace := by rw [mul_assoc, hcc, trace_mul_comm]
            have k5 := hre _ (posSemidef_conjTranspose_mul_self (a * c)).trace_nonneg
            rw [k4] at k5
            rw [← Real.sqrt_sq (norm_nonneg _)]
            apply Real.sqrt_le_sqrt
            calc ‖(W * a * Λ x * b).trace‖ ^ 2
                ≤ ((c * b * W) * (c * b * W)ᴴ).trace.re * ((a * c)ᴴ * (a * c)).trace.re := by
                  rw [e1]; exact hCS _ _
              _ ≤ (Λ x * σ).trace.re * (Λ x * ρ).trace.re := by
                  rw [k4]; exact mul_le_mul_of_nonneg_right (by linarith) k5
              _ = _ := mul_comm _ _
          have hS : rootFidelity ρ σ ≤ ∑ x, Real.sqrt ((Λ x * ρ).trace.re * (Λ x * σ).trace.re) := by
            rw [hrF, hW, Complex.re_sum]
            exact Finset.sum_le_sum (fun x _ => (Complex.re_le_norm _).trans (hterm x))
          have h0 : 0 ≤ rootFidelity ρ σ := by rw [hrF]; exact hre _ hPpsd.trace_nonneg
          exact pow_le_pow_left₀ h0 hS 2
        · have hσsa : IsSelfAdjoint σ := IsSelfAdjoint.of_nonneg hσp.nonneg
          have hb_cfc : b = cfc Real.sqrt σ := by
            rw [hb_def, CFC.sqrt_eq_real_sqrt σ hσp.nonneg, cfcₙ_eq_cfc]
          obtain ⟨t, ht⟩ : ∃ t, t = cfc (fun x : ℝ => (Real.sqrt x)⁻¹) σ := ⟨_, rfl⟩
          obtain ⟨Pr, hPi⟩ : ∃ Pr, Pr = cfc (fun x : ℝ => Real.sqrt x * (Real.sqrt x)⁻¹) σ := ⟨_, rfl⟩
          have hth : tᴴ = t := by
            rw [ht]; exact (cfc_predicate (fun x : ℝ => (Real.sqrt x)⁻¹) σ : IsSelfAdjoint _)
          have hPih : Prᴴ = Pr := by
            rw [hPi]
            exact (cfc_predicate (fun x : ℝ => Real.sqrt x * (Real.sqrt x)⁻¹) σ : IsSelfAdjoint _)
          have hbt : b * t = Pr := by rw [hb_cfc, ht, hPi, hmul σ hσsa]
          have htb : t * b = Pr := by
            rw [hb_cfc, ht, hPi, hmul σ hσsa]; exact cfc_congr fun x _ => mul_comm _ _
          have hPib : Pr * b = b := by
            rw [hPi, hb_cfc, hmul σ hσsa]
            exact cfc_congr fun x _ => by
              by_cases h : Real.sqrt x = 0
              · simp [h]
              · field_simp
          have hbPi : b * Pr = b := by
            rw [hPi, hb_cfc, hmul σ hσsa]
            exact cfc_congr fun x _ => by
              by_cases h : Real.sqrt x = 0
              · simp [h]
              · field_simp
          have hPiPi : Pr * Pr = Pr := by
            calc Pr * Pr = Pr * (b * t) := by rw [hbt]
              _ = (Pr * b) * t := by rw [mul_assoc]
              _ = Pr := by rw [hPib, hbt]
          have htσt : t * σ * t = Pr := by
            rw [← hbb]
            calc t * (b * b) * t = (t * b) * (b * t) := by simp only [mul_assoc]
              _ = Pr := by rw [htb, hbt, hPiPi]
          have hMM : Mᴴ * M = b * ρ * b := by
            rw [hM_def, conjTranspose_mul, ha, hb, ← haa]; simp only [mul_assoc]
          have hPPi : P * Pr = P := by
            have h0 : (P * (1 - Pr))ᴴ * (P * (1 - Pr)) = 0 := by
              rw [conjTranspose_mul, hPh, conjTranspose_sub, conjTranspose_one, hPih]
              calc (1 - Pr) * P * (P * (1 - Pr)) = ((1 - Pr) * b) * ρ * (b * (1 - Pr)) := by
                    rw [show (1 - Pr) * P * (P * (1 - Pr)) = (1 - Pr) * (P * P) * (1 - Pr) by
                      simp only [mul_assoc], hPP, hMM]
                    simp only [mul_assoc]
                _ = 0 := by rw [mul_sub, mul_one, hbPi, sub_self, mul_zero]
            have := conjTranspose_mul_self_eq_zero.mp h0
            rw [mul_sub, mul_one, sub_eq_zero] at this
            exact this.symm
          have hPiP : Pr * P = P := by
            have := congrArg conjTranspose hPPi
            rwa [conjTranspose_mul, hPh, hPih] at this
          obtain ⟨G, hG⟩ : ∃ G, G = t * P * t := ⟨_, rfl⟩
          have hGσG : G * σ * G = Pr * ρ * Pr := by
            calc G * σ * G = t * P * (t * σ * t) * P * t := by rw [hG]; simp only [mul_assoc]
              _ = t * (P * P) * t := by rw [htσt, mul_assoc t P Pr, hPPi]; simp only [mul_assoc]
              _ = (t * b) * ρ * (b * t) := by rw [hPP, hMM]; simp only [mul_assoc]
              _ = Pr * ρ * Pr := by rw [htb, hbt]
          have hGtr : (G * σ).trace = P.trace := by
            calc (G * σ).trace = (t * (P * t * σ)).trace := by rw [hG]; simp only [mul_assoc]
              _ = (P * (t * σ * t)).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
              _ = P.trace := by rw [htσt, hPPi]
          have hGpsd : G.PosSemidef := by
            have := hPpsd.conjTranspose_mul_mul_same t
            rwa [hth, ← hG] at this
          have hGh := hGpsd.1
          obtain ⟨U, hU⟩ : ∃ U : Matrix n n ℂ, U = (hGh.eigenvectorUnitary : Matrix n n ℂ) := ⟨_, rfl⟩
          obtain ⟨d, hd⟩ : ∃ d : n → ℝ, d = hGh.eigenvalues := ⟨_, rfl⟩
          have hd0 : ∀ i, 0 ≤ d i := fun i => by rw [hd]; exact hGpsd.eigenvalues_nonneg i
          obtain ⟨D, hD⟩ : ∃ D : Matrix n n ℂ, D = diagonal (fun i => ((d i : ℝ) : ℂ)) := ⟨_, rfl⟩
          have hspec : G = U * D * Uᴴ := by
            have := hGh.spectral_theorem
            rw [Unitary.conjStarAlgAut_apply] at this
            rw [hU, hD, hd, ← star_eq_conjTranspose]
            exact this
          have hUU : Uᴴ * U = 1 := by
            rw [hU, ← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
          have hUU' : U * Uᴴ = 1 := by
            rw [hU, ← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
          have hUG : Uᴴ * G = D * Uᴴ := by
            rw [hspec, ← mul_assoc, ← mul_assoc, hUU, one_mul]
          have hGU : G * U = U * D := by
            rw [hspec, mul_assoc, mul_assoc, hUU, mul_one]
          obtain ⟨E, hE⟩ : ∃ E : n → Matrix n n ℂ, E = fun x => diagonal (Pi.single x 1) := ⟨_, rfl⟩
          obtain ⟨L, hL⟩ : ∃ L : n → Matrix n n ℂ, L = fun x => Pr * U * E x * Uᴴ * Pr := ⟨_, rfl⟩
          have hLtr : ∀ x A, (L x * A).trace = (Uᴴ * (Pr * A * Pr) * U) x x := by
            intro x A
            rw [hL, hE]
            calc ((Pr * U * diagonal (Pi.single x 1) * Uᴴ * Pr) * A).trace
                = ((Pr * U) * (diagonal (Pi.single x 1) * (Uᴴ * Pr * A))).trace := by
                  simp only [mul_assoc]
              _ = (diagonal (Pi.single x 1) * (Uᴴ * Pr * A) * (Pr * U)).trace := by
                  rw [trace_mul_comm]
              _ = (diagonal (Pi.single x 1) * (Uᴴ * (Pr * A * Pr) * U)).trace := by
                  simp only [mul_assoc]
              _ = _ := by
                  simp [trace, diagonal_mul, Pi.single_apply]
          obtain ⟨B, hB⟩ : ∃ B : Matrix n n ℂ, B = Uᴴ * σ * U := ⟨_, rfl⟩
          have hBpsd : B.PosSemidef := by rw [hB]; exact hσp.conjTranspose_mul_mul_same U
          have hPiσPi : Pr * σ * Pr = σ := by
            rw [← hbb, ← mul_assoc, hPib, mul_assoc, hbPi]
          have hLσ : ∀ x, (L x * σ).trace = B x x := by
            intro x; rw [hLtr, hPiσPi, hB]
          have hLρ : ∀ x, (L x * ρ).trace = (d x : ℂ) * B x x * (d x : ℂ) := by
            intro x
            rw [hLtr, ← hGσG]
            have : Uᴴ * (G * σ * G) * U = D * B * D := by
              rw [hB]
              calc Uᴴ * (G * σ * G) * U = (Uᴴ * G) * σ * (G * U) := by simp only [mul_assoc]
                _ = D * (Uᴴ * σ * U) * D := by rw [hUG, hGU]; simp only [mul_assoc]
            rw [this, hD]
            simp [diagonal_mul, mul_diagonal]
          have hBre : ∀ x, 0 ≤ (B x x).re := fun x => hre _ hBpsd.diag_nonneg
          have hterm : ∀ x, Real.sqrt ((L x * ρ).trace.re * (L x * σ).trace.re) = d x * (B x x).re := by
            intro x
            rw [hLρ, hLσ]
            have : ((d x : ℂ) * B x x * (d x : ℂ)).re * (B x x).re
                = (d x * (B x x).re) * (d x * (B x x).re) := by
              simp [Complex.mul_re]; ring
            rw [this, Real.sqrt_mul_self (mul_nonneg (hd0 x) (hBre x))]
          have hsum : ∑ x, d x * (B x x).re = rootFidelity ρ σ := by
            rw [hrF, ← hGtr, hspec]
            have : (U * D * Uᴴ * σ).trace = (D * B).trace := by
              rw [hB]
              calc (U * D * Uᴴ * σ).trace = (U * (D * Uᴴ * σ)).trace := by simp only [mul_assoc]
                _ = (D * Uᴴ * σ * U).trace := by rw [trace_mul_comm]
                _ = _ := by simp only [mul_assoc]
            rw [this, hD]
            simp [trace, diagonal_mul, Complex.re_sum]
          have hLsum : ∑ x, L x = Pr := by
            have hEs : ∑ x, E x = 1 := by
              rw [hE]; ext i j
              simp [Matrix.sum_apply, diagonal, Pi.single_apply, one_apply]
            calc ∑ x, L x = Pr * U * (∑ x, E x) * Uᴴ * Pr := by
                  rw [hL, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              _ = Pr := by rw [hEs, mul_one, mul_assoc Pr U Uᴴ, hUU', mul_one, hPiPi]
          have hLpsd : ∀ x, (L x).PosSemidef := by
            intro x
            have hEp : (E x).PosSemidef := by
              rw [hE]
              apply PosSemidef.diagonal
              intro i
              by_cases h : i = x
              · subst h; simp
              · simp [Pi.single_apply, h]
            have := hEp.mul_mul_conjTranspose_same (Pr * U)
            rwa [conjTranspose_mul, hPih, ← mul_assoc, show Pr * U * E x * Uᴴ * Pr = L x by rw [hL]] at this
          have h1Pi : (1 - Pr).PosSemidef := by
            have := posSemidef_conjTranspose_mul_self (1 - Pr)
            rwa [conjTranspose_sub, conjTranspose_one, hPih, sub_mul, one_mul, mul_sub, mul_one,
              hPiPi, sub_self, sub_zero] at this
          refine ⟨Fintype.card n + 1, Fin.cons (1 - Pr) (fun j => L ((Fintype.equivFin n).symm j)), ⟨?_, ?_⟩, ?_⟩
          · intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa using h1Pi
            · simpa using hLpsd _
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [Equiv.sum_comp (Fintype.equivFin n).symm L, hLsum, sub_add_cancel]
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            rw [Equiv.sum_comp (Fintype.equivFin n).symm (fun x => Real.sqrt ((L x * ρ).trace.re * (L x * σ).trace.re))]
            have h0 : ((1 - Pr) * σ).trace = 0 := by
              rw [sub_mul, one_mul, ← hbb, ← mul_assoc, hPib, sub_self, trace_zero]
            rw [h0, Complex.zero_re, mul_zero, Real.sqrt_zero, zero_add]
            simp_rw [hterm]
            rw [hsum]
            rfl)
