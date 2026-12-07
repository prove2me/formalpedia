-- Prove2me | solution 1 for Chi2QEC.Supplement.rotation_hamming_bound
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:21:25.752309+00:00
-- url     : https://prove2.me/submissions/4a61a54f-98da-47f6-b30a-f21f6e114533

import Mathlib
import Definitions.hex_66.hex_9c.Def_Chi2QEC_SatisfiesKL
import Definitions.hex_4d.hex_e8.Def_Chi2QEC_IsNondegenerate
import Definitions.hex_b7.hex_9f.Def_Chi2QEC_Supplement_rotationError

open Chi2QEC
open Chi2QEC.Supplement

/-- Niu–Chuang–Shapiro, *Hardware-Efficient Bosonic QEC Codes Based on Symmetry Operators*,
arXiv:1709.05302v1, Theorem 1, eq. (102), p.15: the generalized quantum Hamming bound for
qudit-rotation errors. A code `C ≤ (ℂ^q)^{⊗n}` of dimension `bᵏ` (k logical qudits of dimension
`b`) that corrects every qudit-rotation error on at most `t` qudits, and is nondegenerate for
these errors, satisfies
`Σ_{j=0}^{t} C(n, j)(q² − 1)ʲ bᵏ ≤ qⁿ`.

**Formalization Note.** "Corrects t-physical-qudit rotation errors" (Sec. I, p.3) is condition (23)
(`SatisfiesKL`, cross terms included) for the family `rotationError n q t` of generalized Pauli
errors of weight `≤ t`. Nondegeneracy (`IsNondegenerate` for the same family) is not printed in
the theorem and is read from its context: the proof takes the number of "independent error
operators" to be the dimension of the errors of each codeword, which is nondegeneracy, and
Theorems 2–4, which apply (102), are printed for nondegenerate codes. Without it the inequality
fails for one-dimensional codes (`n = t = 1`, `q = 2`, `k = 0`: `4 ≤ 2`). `[NeZero q]` says a
qudit has at least one basis state; it makes `q² − 1` exact natural-number subtraction. Every
`n, t, b, k` is admitted, including `n = 0` and `t > n`. -/
theorem solution (n q t b k : ℕ) [NeZero q]
    (C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx n q)))
    (hdim : Module.finrank ℂ C = b ^ k)
    (hKL : SatisfiesKL C (rotationError n q t))
    (hnd : IsNondegenerate C (rotationError n q t)) :
    (∑ j ∈ Finset.range (t + 1), n.choose j * (q ^ 2 - 1) ^ j) * b ^ k ≤ q ^ n := by
      have main : Fintype.card {e : Fin n → Fin q × Fin q // errorWeight e ≤ t} *
          Module.finrank ℂ C ≤ q ^ n := by
        obtain ⟨α, hα⟩ := hKL
        rcases Nat.eq_zero_or_pos (Module.finrank ℂ C) with h0 | hpos
        · rw [h0]; simp
        have hne : C ≠ ⊥ := by
          intro h; rw [h] at hpos; simp at hpos
        obtain ⟨ψ, hψC, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        set φ : EuclideanSpace ℂ (QuditIdx n q) := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ with hφ
        have hφC : φ ∈ C := C.smul_mem _ hψC
        have hφn : ‖φ‖ = 1 := by
          rw [hφ, norm_smul]
          simp [hψ0]
        have hdet := hnd φ hφC hφn
        let A : Matrix {e : Fin n → Fin q × Fin q // errorWeight e ≤ t}
            {e : Fin n → Fin q × Fin q // errorWeight e ≤ t} ℂ := α
        have hAeq : (Matrix.of fun a b =>
            inner ℂ (Matrix.toEuclideanLin (rotationError n q t a) φ)
              (Matrix.toEuclideanLin (rotationError n q t b) φ)) = A := by
          ext a b
          simp only [Matrix.of_apply]
          rw [hα a b φ hφC φ hφC, inner_self_eq_norm_sq_to_K, hφn]
          simp [A]
        rw [hAeq] at hdet
        have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
        set L := fun a => Matrix.toEuclideanLin (rotationError n q t a) with hL
        let w := Module.finBasis ℂ C
        have hli : LinearIndependent ℂ (fun p : {e : Fin n → Fin q × Fin q // errorWeight e ≤ t} ×
            Fin (Module.finrank ℂ C) => L p.1 (w p.2 : EuclideanSpace ℂ (QuditIdx n q))) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          set c : {e : Fin n → Fin q × Fin q // errorWeight e ≤ t} → EuclideanSpace ℂ (QuditIdx n q) :=
            fun a => ∑ i, g (a, i) • (w i : EuclideanSpace ℂ (QuditIdx n q)) with hc
          have hcC : ∀ a, c a ∈ C := fun a =>
            C.sum_mem fun i _ => C.smul_mem _ (w i).2
          have hsum : ∑ a, L a (c a) = 0 := by
            rw [← hg, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [hc, map_sum, map_smul]
          set z := fun b => ∑ a, α b a • c a with hz
          have hzC : ∀ b, z b ∈ C := fun b => C.sum_mem fun a _ => C.smul_mem _ (hcC a)
          have hz0 : ∀ b, z b = 0 := by
            intro b
            have key : ∀ u ∈ C, inner ℂ u (z b) = 0 := by
              intro u hu
              have h1 : inner ℂ (L b u) (∑ a, L a (c a)) = 0 := by rw [hsum, inner_zero_right]
              rw [inner_sum] at h1
              rw [hz, inner_sum]
              rw [← h1]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [inner_smul_right, hL, hα b a u hu (c a) (hcC a)]
            exact inner_self_eq_zero.mp (key _ (hzC b))
          have hc0 : ∀ d, c d = 0 := by
            intro d
            have : c d = ∑ b, A⁻¹ d b • z b := by
              simp only [hz, Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              simp only [← Finset.sum_smul]
              have : ∀ a, (∑ b, A⁻¹ d b * α b a) = (A⁻¹ * A) d a := fun a => by
                rw [Matrix.mul_apply]
              simp only [this, hinv, Matrix.one_apply, ite_smul, one_smul, zero_smul,
                Finset.sum_ite_eq, Finset.mem_univ, if_true]
            rw [this]
            simp [hz0]
          intro p
          have h1 := hc0 p.1
          have h2 : (∑ i, g (p.1, i) • w i : C) = 0 := by
            apply Subtype.ext
            simpa [hc] using h1
          exact (Fintype.linearIndependent_iff.mp w.linearIndependent) (fun i => g (p.1, i)) h2 p.2
        have := hli.fintype_card_le_finrank
        simpa [Fintype.card_prod, finrank_euclideanSpace] using this
      have hcount : Fintype.card {e : Fin n → Fin q × Fin q // errorWeight e ≤ t} =
          ∑ j ∈ Finset.range (t + 1), n.choose j * (q ^ 2 - 1) ^ j := by
        let P : Fin q × Fin q → Prop := fun x => ((x.1 : ℕ) ≠ 0 ∨ (x.2 : ℕ) ≠ 0)
        have hnotP : (Finset.univ.filter fun x : Fin q × Fin q => ¬ P x) = {(0, 0)} := by
          ext x
          rcases x with ⟨a, c⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P, not_or,
            not_not, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨Fin.ext (by simpa using h1), Fin.ext (by simpa using h2)⟩
          · rintro ⟨rfl, rfl⟩
            simp
        have hPcard : (Finset.univ.filter fun x : Fin q × Fin q => P x).card = q ^ 2 - 1 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q × Fin q))) P
          rw [hnotP, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
          simp only [Finset.card_singleton] at this
          rw [sq, ← this, Nat.add_sub_cancel]
        let supp : (Fin n → Fin q × Fin q) → Finset (Fin n) := fun e =>
          Finset.univ.filter fun ℓ => P (e ℓ)
        have hwt : ∀ e, errorWeight e = (supp e).card := fun e => rfl
        have hfib : ∀ s : Finset (Fin n),
            (Finset.univ.filter fun e : Fin n → Fin q × Fin q => supp e = s).card = (q ^ 2 - 1) ^ s.card := by
          intro s
          have : (Finset.univ.filter fun e : Fin n → Fin q × Fin q => supp e = s) =
              Fintype.piFinset (fun ℓ => if ℓ ∈ s then Finset.univ.filter (fun x => P x)
                else Finset.univ.filter (fun x => ¬ P x)) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
            rw [Finset.ext_iff]
            apply forall_congr'
            intro ℓ
            by_cases h : ℓ ∈ s <;> simp [h, supp]
          rw [this, Fintype.card_piFinset]
          simp only [apply_ite Finset.card, hPcard, hnotP, Finset.card_singleton]
          rw [Finset.prod_ite_mem]
          simp
        rw [Fintype.card_subtype]
        rw [Finset.card_eq_sum_card_fiberwise (f := supp)
          (t := (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card ≤ t))]
        swap
        · intro e he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
            Finset.mem_powerset, Finset.subset_univ] at he ⊢
          rw [← hwt]; exact he
        have hfib' : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s => s.card ≤ t),
            ((Finset.univ.filter fun e : Fin n → Fin q × Fin q => errorWeight e ≤ t).filter
              fun e => supp e = s).card = (q ^ 2 - 1) ^ s.card := by
          intro s hs
          rw [Finset.mem_filter] at hs
          rw [Finset.filter_filter, ← hfib s]
          congr 1
          apply Finset.filter_congr
          intro e _
          constructor
          · exact fun h => h.2
          · intro h; refine ⟨?_, h⟩; rw [hwt, h]; exact hs.2
        rw [Finset.sum_congr rfl hfib', Finset.sum_filter]
        rw [Finset.sum_powerset_apply_card (fun m => if m ≤ t then (q ^ 2 - 1) ^ m else 0)]
        simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_zero]
        have e1 : ∑ m ∈ Finset.range (n + 1), (if m ≤ t then n.choose m * (q ^ 2 - 1) ^ m else 0) =
            ∑ m ∈ Finset.range (n + t + 1), (if m ≤ t then n.choose m * (q ^ 2 - 1) ^ m else 0) := by
          apply Finset.sum_subset
          · intro m; simp only [Finset.mem_range]; omega
          · intro m hm hm'
            simp only [Finset.mem_range] at hm hm'
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        have e2 : ∑ m ∈ Finset.range (t + 1), n.choose m * (q ^ 2 - 1) ^ m =
            ∑ m ∈ Finset.range (n + t + 1), (if m ≤ t then n.choose m * (q ^ 2 - 1) ^ m else 0) := by
          rw [← Finset.sum_filter]
          congr 1
          ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
        rw [e1, e2]
      rw [← hdim, ← hcount]
      exact main
