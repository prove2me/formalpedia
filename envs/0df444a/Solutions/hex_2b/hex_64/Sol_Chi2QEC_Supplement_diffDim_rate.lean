-- Prove2me | solution 1 for Chi2QEC.Supplement.diffDim_rate
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:22:37.179294+00:00
-- url     : https://prove2.me/submissions/e47290e7-5291-4574-9e56-780ea47ac280

import Mathlib
import Definitions.hex_66.hex_9c.Def_Chi2QEC_SatisfiesKL
import Definitions.hex_4d.hex_e8.Def_Chi2QEC_IsNondegenerate
import Definitions.hex_b7.hex_9f.Def_Chi2QEC_Supplement_rotationError

open Chi2QEC
open Chi2QEC.Supplement

/-- Niu–Chuang–Shapiro, *Hardware-Efficient Bosonic QEC Codes Based on Symmetry Operators*,
arXiv:1709.05302v1, Theorem 3 and its proof, eq. (106), p.16, corrected. Printed: for
nondegenerate `[[n log₂ q, log₂ b, 3]]` codes, `max_b (1/n) = 1/3` is achieved with `b = 2` for
all `q ≥ 6`.

Four clauses, for every `q ≥ 2`:
1. every code `C ≤ (ℂ^q)^{⊗n}` of dimension `b ≥ 2` (one logical qudit of dimension `b`, `k = 1`)
   satisfying (23) and nondegenerate for the single-qudit rotation errors (`t = 1`) has `n ≥ 5`;
2. such a code exists with `n = 5` and `b = 2`, so the maximum of `1/n` over these codes is `1/5`
   and it is achieved with `b = 2`;
3. the bound (102) at `k = t = 1` and `b ≥ 2` forces `n ≥ 3`;
4. at `n = 3`, `b = 2` that bound holds if and only if `q ≥ 6`.

**Formalization Note.** The printed theorem is false: by clause 1 no such code has `n = 3`
(quantum Singleton bound), so `1/3` is achieved for no `q`. Clauses 1–2 are the corrected theorem
about codes. Clauses 3–4 are what the printed proof shows about the parameters permitted by
(102), each written as an instance of the sum in (102). The restriction `b ≥ 2` is the proof's
("cannot be satisfied for b ≥ 2 and q ≥ 2"). -/
theorem solution (q : ℕ) (hq : 2 ≤ q) :
    (∀ (n b : ℕ) (C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx n q))),
        2 ≤ b → Module.finrank ℂ C = b →
        SatisfiesKL C (rotationError n q 1) →
        IsNondegenerate C (rotationError n q 1) → 5 ≤ n) ∧
      (∃ C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx 5 q)),
        Module.finrank ℂ C = 2 ∧
        SatisfiesKL C (rotationError 5 q 1) ∧
        IsNondegenerate C (rotationError 5 q 1)) ∧
      (∀ n b : ℕ, 2 ≤ b →
        (∑ j ∈ Finset.range (1 + 1), n.choose j * (q ^ 2 - 1) ^ j) * b ^ 1 ≤ q ^ n → 3 ≤ n) ∧
      ((∑ j ∈ Finset.range (1 + 1), Nat.choose 3 j * (q ^ 2 - 1) ^ j) * 2 ^ 1 ≤ q ^ 3 ↔
        6 ≤ q) := by
          have c34 : (∀ n b : ℕ, 2 ≤ b →
                (∑ j ∈ Finset.range (1 + 1), n.choose j * (q ^ 2 - 1) ^ j) * b ^ 1 ≤ q ^ n → 3 ≤ n) ∧
              ((∑ j ∈ Finset.range (1 + 1), Nat.choose 3 j * (q ^ 2 - 1) ^ j) * 2 ^ 1 ≤ q ^ 3 ↔
                6 ≤ q) := by
            have hk : q ^ 2 - 1 + 1 = q ^ 2 := Nat.sub_add_cancel (by nlinarith)
            have hk4 : 3 ≤ q ^ 2 - 1 := by have : 4 ≤ q ^ 2 := by nlinarith
                                           omega
            constructor
            · intro n b hb h
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, pow_zero, Nat.choose_zero_right,
                Nat.choose_one_right, zero_add, mul_one] at h
              by_contra hlt
              interval_cases n
              · simp at h; omega
              · simp only [pow_one] at h; nlinarith
              · nlinarith
            · simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_one, pow_zero, Nat.choose_zero_right,
                Nat.choose_one_right, zero_add, mul_one]
              constructor
              · intro h
                by_contra hlt
                have : q ≤ 5 := by omega
                interval_cases q <;> simp_all
              · intro h
                nlinarith
          obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
          let z : Fin (m+2) → ZMod (m+2) := fun k => k
          have z_val : ∀ a, ((a.val : ℕ) : ZMod (m+2)) = z a := fun a => ZMod.natCast_zmod_val (z a)
          let χ : ZMod (m+2) → ℂ := fun k => ZMod.stdAddChar k
          have hW : ∀ {n : ℕ} (e : Fin n → Fin (m+2) × Fin (m+2)) (u : EuclideanSpace ℂ (QuditIdx n (m+2))) (x : QuditIdx n (m+2)),
              (Matrix.toEuclideanLin (weylError n (m+2) e) u) x =
             (∏ ℓ, χ (z (e ℓ).2 * z (x ℓ - (e ℓ).1))) * u (fun ℓ => x ℓ - (e ℓ).1) := by
            intro n e u x
            change (∑ y, weylError n (m+2) e x y * u y) = _
            rw [Finset.sum_eq_single (fun ℓ => x ℓ - (e ℓ).1)]
            · congr 1
              unfold weylError
              refine Finset.prod_congr rfl (fun ℓ _ => ?_)
              rw [if_pos (by simp)]
              simp only [χ, ZMod.stdAddChar_apply]
              rw [← z_val (e ℓ).2, ← z_val (x ℓ - (e ℓ).1), ← Nat.cast_mul, ZMod.toCircle_natCast]
            · intro y _ hy
              have : ∃ ℓ, y ℓ ≠ x ℓ - (e ℓ).1 := by
                by_contra h; push Not at h; exact hy (funext h)
              obtain ⟨ℓ, hℓ⟩ := this
              rw [weylError, Finset.prod_eq_zero (Finset.mem_univ ℓ), zero_mul]
              rw [if_neg]; intro h; apply hℓ; rw [h]; simp
            · simp
          have hinner : ∀ {k : ℕ} (u v : EuclideanSpace ℂ (QuditIdx k (m+2))), inner ℂ u v = ∑ i, (starRingEnd ℂ) (u i) * v i := by
            intro k u v; simp [PiLp.inner_apply, mul_comm]
          have χadd : ∀ a b, χ (a + b) = χ a * χ b := fun a b => AddChar.map_add_eq_mul _ a b
          have χzero : χ 0 = 1 := AddChar.map_zero_eq_one _
          have χconj : ∀ a, (starRingEnd ℂ) (χ a) = χ (-a) := by
            intro a; simp only [χ, ZMod.stdAddChar_apply]; rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
          have χinj : ∀ a, χ a = 1 → a = 0 := by
            intro a h; rw [← χzero] at h; exact ZMod.injective_stdAddChar h
          have χsum : ∀ c : ZMod (m+2), ∑ b : ZMod (m+2), χ (b * c) = if c = 0 then (m+2 : ℂ) else 0 := by
            intro c; rw [AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar _)]; simp
          have hsum0 : ∀ {n : ℕ} (D : QuditIdx n (m+2) → ZMod (m+2)) (δ : QuditIdx n (m+2)) (κ : ZMod (m+2)),
              (∀ x, D (x + δ) = D x + κ) → κ ≠ 0 → ∑ x, χ (D x) = 0 := by
            intro n D δ κ hD hκ
            have h1 : ∑ x, χ (D x) = χ κ * ∑ x, χ (D x) := by
              conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight δ) (fun x => χ (D x))]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              simp only [Equiv.coe_addRight, hD, χadd, mul_comm]
            have h2 : χ κ ≠ 1 := fun h => hκ (χinj κ h)
            have h3 : (1 - χ κ) * ∑ x, χ (D x) = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
            rcases mul_eq_zero.mp h3 with h | h
            · exact absurd (sub_eq_zero.mp h).symm h2
            · exact h
          have χsp : ∀ {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ZMod (m+2)), χ (∑ ℓ ∈ s, f ℓ) = ∏ ℓ ∈ s, χ (f ℓ) := by
            intro n s f
            induction s using Finset.induction_on with
            | empty => simp [χzero]
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, χadd, ih]
          refine ⟨?_, ?_, c34.1, c34.2⟩
          · intro n b C hb hfin hKL _
            by_contra hn5
            have hn : n ≤ 4 := by omega
            have hz0 : z 0 = 0 := rfl
            have χsumF : ∀ c : ZMod (m+2), ∑ b : Fin (m+2), χ (z b * c) = if c = 0 then (m+2 : ℂ) else 0 := χsum
            have hW1 : ∀ (ℓ0 : Fin n) (a0 b0 : Fin (m+2)) (u : EuclideanSpace ℂ (QuditIdx n (m+2))) (x : QuditIdx n (m+2)),
                (Matrix.toEuclideanLin (weylError n (m+2) (Pi.single ℓ0 (a0, b0))) u) x =
                χ (z b0 * z (x ℓ0 - a0)) * u (x - Pi.single ℓ0 a0) := by
              intro ℓ0 a0 b0 u x
              rw [hW]
              congr 1
              · rw [Finset.prod_eq_single ℓ0]
                · simp
                · intro ℓ _ hℓ
                  simp [Pi.single_apply, hℓ, hz0, χzero]
                · simp
              · have : (fun ℓ => x ℓ - ((Pi.single ℓ0 (a0, b0) : Fin n → Fin (m+2) × Fin (m+2)) ℓ).1) = x - Pi.single ℓ0 a0 := by
                  funext ℓ
                  by_cases hℓ : ℓ = ℓ0
                  · subst hℓ; simp
                  · simp [Pi.single_apply, hℓ]
                rw [this]
            have hwt : ∀ (ℓ0 : Fin n) (v : Fin (m+2) × Fin (m+2)), errorWeight (Pi.single ℓ0 v) ≤ 1 := by
              intro ℓ0 v
              unfold errorWeight
              refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
              have key : ∀ c ∈ (Finset.univ.filter fun ℓ => (((Pi.single ℓ0 v : Fin n → Fin (m+2) × Fin (m+2)) ℓ).1 : ℕ) ≠ 0 ∨
                  (((Pi.single ℓ0 v : Fin n → Fin (m+2) × Fin (m+2)) ℓ).2 : ℕ) ≠ 0), c = ℓ0 := by
                intro c hc
                by_contra hne
                simp [Pi.single_apply, hne] at hc
              rw [key a ha, key b hb]
            obtain ⟨α, hα⟩ := hKL
            have FL : ∀ (ℓ0 ℓ1 : Fin n) (a0 a1 t0 t1 : Fin (m+2)), ∃ γ : ℂ, ∀ u ∈ C, ∀ v ∈ C,
                ∑ x : QuditIdx n (m+2), (if x ℓ0 = t0 ∧ x ℓ1 = t1 then
                  (starRingEnd ℂ) (u (x - Pi.single ℓ0 a0)) * v (x - Pi.single ℓ1 a1) else 0) = γ * inner ℂ u v := by
              intro ℓ0 ℓ1 a0 a1 t0 t1
              let s0 := z (t0 - a0)
              let s1 := z (t1 - a1)
              let hh : Fin (m+2) → {e : Fin n → Fin (m+2) × Fin (m+2) // errorWeight e ≤ 1} :=
                fun b0 => ⟨Pi.single ℓ0 (a0, b0), hwt _ _⟩
              let jj : Fin (m+2) → {e : Fin n → Fin (m+2) × Fin (m+2) // errorWeight e ≤ 1} :=
                fun b1 => ⟨Pi.single ℓ1 (a1, b1), hwt _ _⟩
              refine ⟨(∑ b0 : Fin (m+2), ∑ b1 : Fin (m+2), χ (z b0 * s0) * χ (-(z b1 * s1)) * α (hh b0) (jj b1)) / ((m+2 : ℂ)^2), ?_⟩
              intro u hu v hv
              have key : ∀ b0 b1, ∑ x : QuditIdx n (m+2), (χ (-(z b0 * z (x ℓ0 - a0))) * χ (z b1 * z (x ℓ1 - a1))) *
                  ((starRingEnd ℂ) (u (x - Pi.single ℓ0 a0)) * v (x - Pi.single ℓ1 a1)) = α (hh b0) (jj b1) * inner ℂ u v := by
                intro b0 b1
                have := hα (hh b0) (jj b1) u hu v hv
                rw [← this, hinner]
                refine Finset.sum_congr rfl (fun x _ => ?_)
                simp only [rotationError, hh, jj]
                rw [hW1, hW1, map_mul, χconj]; ring
              have hq : (m+2 : ℂ) ≠ 0 := by norm_cast
              have hfour0 : ∀ w : Fin (m+2), ∑ b0 : Fin (m+2), χ (z b0 * s0) * χ (-(z b0 * z (w - a0))) =
                  if w = t0 then (m+2 : ℂ) else 0 := by
                intro w
                rw [Finset.sum_congr rfl (fun b0 _ => (by rw [← χadd]; congr 1; ring :
                  χ (z b0 * s0) * χ (-(z b0 * z (w - a0))) = χ (z b0 * (s0 - z (w - a0))))), χsumF]
                by_cases hw : w = t0
                · subst hw; simp [s0]
                · rw [if_neg, if_neg hw]
                  intro h; apply hw
                  have h2 : z t0 - z a0 - (z w - z a0) = 0 := h
                  rw [sub_sub_sub_cancel_right, sub_eq_zero] at h2
                  exact h2.symm
              have hfour1 : ∀ w : Fin (m+2), ∑ b1 : Fin (m+2), χ (-(z b1 * s1)) * χ (z b1 * z (w - a1)) =
                  if w = t1 then (m+2 : ℂ) else 0 := by
                intro w
                rw [Finset.sum_congr rfl (fun b1 _ => (by rw [← χadd]; congr 1; ring :
                  χ (-(z b1 * s1)) * χ (z b1 * z (w - a1)) = χ (z b1 * (z (w - a1) - s1)))), χsumF]
                by_cases hw : w = t1
                · subst hw; simp [s1]
                · rw [if_neg, if_neg hw]
                  intro h; apply hw
                  have h2 : z w - z a1 - (z t1 - z a1) = 0 := h
                  rw [sub_sub_sub_cancel_right, sub_eq_zero] at h2
                  exact h2
              calc ∑ x : QuditIdx n (m+2), (if x ℓ0 = t0 ∧ x ℓ1 = t1 then
                    (starRingEnd ℂ) (u (x - Pi.single ℓ0 a0)) * v (x - Pi.single ℓ1 a1) else 0)
                  = ∑ x : QuditIdx n (m+2), (1 / (m+2 : ℂ)^2) * ((∑ b0 : Fin (m+2), χ (z b0 * s0) * χ (-(z b0 * z (x ℓ0 - a0)))) *
                    (∑ b1 : Fin (m+2), χ (-(z b1 * s1)) * χ (z b1 * z (x ℓ1 - a1)))) *
                    ((starRingEnd ℂ) (u (x - Pi.single ℓ0 a0)) * v (x - Pi.single ℓ1 a1)) := by
                    refine Finset.sum_congr rfl (fun x _ => ?_)
                    rw [hfour0, hfour1]
                    by_cases h0 : x ℓ0 = t0 <;> by_cases h1 : x ℓ1 = t1 <;> simp [h0, h1] <;> field_simp
                _ = (1 / (m+2 : ℂ)^2) * ∑ b1 : Fin (m+2), ∑ b0 : Fin (m+2), (χ (z b0 * s0) * χ (-(z b1 * s1))) *
                    ∑ x : QuditIdx n (m+2), (χ (-(z b0 * z (x ℓ0 - a0))) * χ (z b1 * z (x ℓ1 - a1))) *
                    ((starRingEnd ℂ) (u (x - Pi.single ℓ0 a0)) * v (x - Pi.single ℓ1 a1)) := by
                    simp only [Finset.mul_sum, Finset.sum_mul]
                    conv_lhs => rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun b0 _ => ?_)
                    conv_lhs => rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun b1 _ => ?_)
                    refine Finset.sum_congr rfl (fun x _ => ?_)
                    ring
                _ = _ := by
                    simp only [key]
                    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun b0 _ => Finset.sum_congr rfl (fun b1 _ => ?_))
                    ring

            have hn1 : 1 ≤ n := by
              by_contra h0
              have : n = 0 := by omega
              subst this
              have h1 := Submodule.finrank_le C
              rw [finrank_euclideanSpace] at h1
              simp at h1; omega
            let e := Equiv.piEquivPiSubtypeProd (fun ℓ : Fin n => ℓ.val < 2) (fun _ => Fin (m+2))
            have he : ∀ a c ℓ, e.symm (a, c) ℓ = if h : ℓ.val < 2 then a ⟨ℓ, h⟩ else c ⟨ℓ, h⟩ := fun _ _ _ => rfl
            have hsumE : ∀ (F : QuditIdx n (m+2) → ℂ), ∑ x, F x = ∑ a, ∑ c, F (e.symm (a, c)) := by
              intro F
              rw [← Fintype.sum_prod_type']
              simp only [Prod.mk.eta]
              exact (Equiv.sum_comp e.symm F).symm
            have CLA : ∀ (ℓ0 ℓ1 : Fin n) (h0 : ℓ0.val < 2) (h1 : ℓ1.val < 2)
                (hcov : ∀ ℓ : Fin n, ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ1) (t0 t1 : Fin (m+2)) (hcons : ℓ0 = ℓ1 → t0 = t1)
                (F : QuditIdx n (m+2) → ℂ),
                ∑ x, (if x ℓ0 = t0 ∧ x ℓ1 = t1 then F x else 0) =
                  ∑ c, F (e.symm (fun i => if i.1 = ℓ0 then t0 else t1, c)) := by
              intro ℓ0 ℓ1 h0 h1 hcov t0 t1 hcons F
              rw [hsumE, Finset.sum_eq_single (fun i : {ℓ : Fin n // ℓ.val < 2} => if i.1 = ℓ0 then t0 else t1)]
              · refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [if_pos]
                refine ⟨?_, ?_⟩
                · rw [he, dif_pos h0]; simp
                · rw [he, dif_pos h1]
                  by_cases h : ℓ1 = ℓ0
                  · simp [h]; exact hcons h.symm
                  · simp [h]
              · intro a _ ha
                refine Finset.sum_eq_zero (fun c _ => ?_)
                rw [if_neg]
                rintro ⟨hA, hB⟩
                apply ha
                funext i
                rw [he, dif_pos h0] at hA
                rw [he, dif_pos h1] at hB
                rcases hcov i.1 i.2 with h | h
                · have : i = ⟨ℓ0, h0⟩ := Subtype.ext h
                  subst this; simp [hA]
                · have : i = ⟨ℓ1, h1⟩ := Subtype.ext h
                  subst this
                  by_cases h' : ℓ1 = ℓ0
                  · subst h'; simp [hA]
                  · simp [h', hB]
              · simp
            have CLB : ∀ (ℓ0 ℓ1 : Fin n) (h0 : ¬ ℓ0.val < 2) (h1 : ¬ ℓ1.val < 2)
                (hcov : ∀ ℓ : Fin n, ¬ ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ1) (t0 t1 : Fin (m+2)) (hcons : ℓ0 = ℓ1 → t0 = t1)
                (F : QuditIdx n (m+2) → ℂ),
                ∑ x, (if x ℓ0 = t0 ∧ x ℓ1 = t1 then F x else 0) =
                  ∑ a, F (e.symm (a, fun i => if i.1 = ℓ0 then t0 else t1)) := by
              intro ℓ0 ℓ1 h0 h1 hcov t0 t1 hcons F
              rw [hsumE, Finset.sum_comm]
              rw [Finset.sum_eq_single (fun i : {ℓ : Fin n // ¬ ℓ.val < 2} => if i.1 = ℓ0 then t0 else t1)]
              · refine Finset.sum_congr rfl (fun c _ => ?_)
                rw [if_pos]
                refine ⟨?_, ?_⟩
                · rw [he, dif_neg h0]; simp
                · rw [he, dif_neg h1]
                  by_cases h : ℓ1 = ℓ0
                  · simp [h]; exact hcons h.symm
                  · simp [h]
              · intro a _ ha
                refine Finset.sum_eq_zero (fun c _ => ?_)
                rw [if_neg]
                rintro ⟨hA, hB⟩
                apply ha
                funext i
                rw [he, dif_neg h0] at hA
                rw [he, dif_neg h1] at hB
                rcases hcov i.1 i.2 with h | h
                · have : i = ⟨ℓ0, h0⟩ := Subtype.ext h
                  subst this; simp [hA]
                · have : i = ⟨ℓ1, h1⟩ := Subtype.ext h
                  subst this
                  by_cases h' : ℓ1 = ℓ0
                  · subst h'; simp [hA]
                  · simp [h', hB]
              · simp

            have LemA : ∀ a a' : ({ℓ : Fin n // ℓ.val < 2} → Fin (m+2)), ∃ γ : ℂ, ∀ u ∈ C, ∀ v ∈ C,
                ∑ c, (starRingEnd ℂ) (u (e.symm (a, c))) * v (e.symm (a', c)) = γ * inner ℂ u v := by
              intro a a'
              by_cases hn2 : 2 ≤ n
              · let ℓ0 : Fin n := ⟨0, by omega⟩
                let ℓ1 : Fin n := ⟨1, by omega⟩
                have h0 : ℓ0.val < 2 := by simp [ℓ0]
                have h1 : ℓ1.val < 2 := by simp [ℓ1]
                have h01 : ℓ0 ≠ ℓ1 := by simp [ℓ0, ℓ1, Fin.ext_iff]
                have hcov : ∀ ℓ : Fin n, ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ1 := by
                  intro ℓ hl
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
                  · left; exact Fin.ext (by simp [ℓ0]; omega)
                  · right; exact Fin.ext (by simp [ℓ1]; omega)
                obtain ⟨γ, hγ⟩ := FL ℓ0 ℓ1 (a' ⟨ℓ0, h0⟩ - a ⟨ℓ0, h0⟩) (a ⟨ℓ1, h1⟩ - a' ⟨ℓ1, h1⟩) (a' ⟨ℓ0, h0⟩) (a ⟨ℓ1, h1⟩)
                refine ⟨γ, fun u hu v hv => ?_⟩
                rw [← hγ u hu v hv, CLA ℓ0 ℓ1 h0 h1 hcov _ _ (fun h => absurd h h01)]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                have hu' : e.symm ((fun i : {ℓ : Fin n // ℓ.val < 2} => if i.1 = ℓ0 then a' ⟨ℓ0, h0⟩ else a ⟨ℓ1, h1⟩), c)
                    - Pi.single ℓ0 (a' ⟨ℓ0, h0⟩ - a ⟨ℓ0, h0⟩) = e.symm (a, c) := by
                  funext ℓ
                  simp only [Pi.sub_apply, he]
                  by_cases hl : ℓ.val < 2
                  · rw [dif_pos hl, dif_pos hl]
                    rcases hcov ℓ hl with rfl | rfl
                    · simp
                    · simp [Pi.single_apply, h01.symm]
                  · rw [dif_neg hl, dif_neg hl]
                    have : ℓ ≠ ℓ0 := fun h => hl (h ▸ h0)
                    simp [Pi.single_apply, this]
                have hv' : e.symm ((fun i : {ℓ : Fin n // ℓ.val < 2} => if i.1 = ℓ0 then a' ⟨ℓ0, h0⟩ else a ⟨ℓ1, h1⟩), c)
                    - Pi.single ℓ1 (a ⟨ℓ1, h1⟩ - a' ⟨ℓ1, h1⟩) = e.symm (a', c) := by
                  funext ℓ
                  simp only [Pi.sub_apply, he]
                  by_cases hl : ℓ.val < 2
                  · rw [dif_pos hl, dif_pos hl]
                    rcases hcov ℓ hl with rfl | rfl
                    · simp [Pi.single_apply, h01]
                    · simp [h01.symm]
                  · rw [dif_neg hl, dif_neg hl]
                    have : ℓ ≠ ℓ1 := fun h => hl (h ▸ h1)
                    simp [Pi.single_apply, this]
                rw [hu', hv']
              · let ℓ0 : Fin n := ⟨0, by omega⟩
                have h0 : ℓ0.val < 2 := by simp [ℓ0]
                have hcov : ∀ ℓ : Fin n, ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ0 := by
                  intro ℓ hl; left; exact Fin.ext (by simp [ℓ0]; omega)
                obtain ⟨γ, hγ⟩ := FL ℓ0 ℓ0 0 (a ⟨ℓ0, h0⟩ - a' ⟨ℓ0, h0⟩) (a ⟨ℓ0, h0⟩) (a ⟨ℓ0, h0⟩)
                refine ⟨γ, fun u hu v hv => ?_⟩
                rw [← hγ u hu v hv, CLA ℓ0 ℓ0 h0 h0 hcov _ _ (fun _ => rfl)]
                refine Finset.sum_congr rfl (fun c _ => ?_)
                have hu' : e.symm ((fun i : {ℓ : Fin n // ℓ.val < 2} => if i.1 = ℓ0 then a ⟨ℓ0, h0⟩ else a ⟨ℓ0, h0⟩), c)
                    - Pi.single ℓ0 0 = e.symm (a, c) := by
                  funext ℓ
                  simp only [Pi.sub_apply, he]
                  by_cases hl : ℓ.val < 2
                  · rw [dif_pos hl, dif_pos hl]
                    rcases hcov ℓ hl with rfl | rfl <;> simp
                  · rw [dif_neg hl, dif_neg hl]
                    have : ℓ ≠ ℓ0 := fun h => hl (h ▸ h0)
                    simp [Pi.single_apply, this]
                have hv' : e.symm ((fun i : {ℓ : Fin n // ℓ.val < 2} => if i.1 = ℓ0 then a ⟨ℓ0, h0⟩ else a ⟨ℓ0, h0⟩), c)
                    - Pi.single ℓ0 (a ⟨ℓ0, h0⟩ - a' ⟨ℓ0, h0⟩) = e.symm (a', c) := by
                  funext ℓ
                  simp only [Pi.sub_apply, he]
                  by_cases hl : ℓ.val < 2
                  · rw [dif_pos hl, dif_pos hl]
                    rcases hcov ℓ hl with rfl | rfl <;> simp
                  · rw [dif_neg hl, dif_neg hl]
                    have : ℓ ≠ ℓ0 := fun h => hl (h ▸ h0)
                    simp [Pi.single_apply, this]
                rw [hu', hv']

            have LemB : ∀ c c' : ({ℓ : Fin n // ¬ ℓ.val < 2} → Fin (m+2)), ∃ γ : ℂ, ∀ u ∈ C, ∀ v ∈ C,
                ∑ a, (starRingEnd ℂ) (u (e.symm (a, c))) * v (e.symm (a, c')) = γ * inner ℂ u v := by
              intro c c'
              by_cases hn3 : 3 ≤ n
              · by_cases hn4 : 4 ≤ n
                · let ℓ0 : Fin n := ⟨2, by omega⟩
                  let ℓ1 : Fin n := ⟨3, by omega⟩
                  have h0 : ¬ ℓ0.val < 2 := by simp [ℓ0]
                  have h1 : ¬ ℓ1.val < 2 := by simp [ℓ1]
                  have h01 : ℓ0 ≠ ℓ1 := by simp [ℓ0, ℓ1, Fin.ext_iff]
                  have hcov : ∀ ℓ : Fin n, ¬ ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ1 := by
                    intro ℓ hl
                    have := ℓ.2
                    by_cases h : ℓ.val = 2
                    · left; exact Fin.ext (by simp [ℓ0]; omega)
                    · right; exact Fin.ext (by simp [ℓ1]; omega)
                  obtain ⟨γ, hγ⟩ := FL ℓ0 ℓ1 (c' ⟨ℓ0, h0⟩ - c ⟨ℓ0, h0⟩) (c ⟨ℓ1, h1⟩ - c' ⟨ℓ1, h1⟩) (c' ⟨ℓ0, h0⟩) (c ⟨ℓ1, h1⟩)
                  refine ⟨γ, fun u hu v hv => ?_⟩
                  rw [← hγ u hu v hv, CLB ℓ0 ℓ1 h0 h1 hcov _ _ (fun h => absurd h h01)]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  have hu' : e.symm (a, (fun i : {ℓ : Fin n // ¬ ℓ.val < 2} => if i.1 = ℓ0 then c' ⟨ℓ0, h0⟩ else c ⟨ℓ1, h1⟩))
                      - Pi.single ℓ0 (c' ⟨ℓ0, h0⟩ - c ⟨ℓ0, h0⟩) = e.symm (a, c) := by
                    funext ℓ
                    simp only [Pi.sub_apply, he]
                    by_cases hl : ℓ.val < 2
                    · rw [dif_pos hl, dif_pos hl]
                      have : ℓ ≠ ℓ0 := fun h => h0 (h ▸ hl)
                      simp [Pi.single_apply, this]
                    · rw [dif_neg hl, dif_neg hl]
                      rcases hcov ℓ hl with rfl | rfl
                      · simp
                      · simp [Pi.single_apply, h01.symm]
                  have hv' : e.symm (a, (fun i : {ℓ : Fin n // ¬ ℓ.val < 2} => if i.1 = ℓ0 then c' ⟨ℓ0, h0⟩ else c ⟨ℓ1, h1⟩))
                      - Pi.single ℓ1 (c ⟨ℓ1, h1⟩ - c' ⟨ℓ1, h1⟩) = e.symm (a, c') := by
                    funext ℓ
                    simp only [Pi.sub_apply, he]
                    by_cases hl : ℓ.val < 2
                    · rw [dif_pos hl, dif_pos hl]
                      have : ℓ ≠ ℓ1 := fun h => h1 (h ▸ hl)
                      simp [Pi.single_apply, this]
                    · rw [dif_neg hl, dif_neg hl]
                      rcases hcov ℓ hl with rfl | rfl
                      · simp [Pi.single_apply, h01]
                      · simp [h01.symm]
                  rw [hu', hv']
                · let ℓ0 : Fin n := ⟨2, by omega⟩
                  have h0 : ¬ ℓ0.val < 2 := by simp [ℓ0]
                  have hcov : ∀ ℓ : Fin n, ¬ ℓ.val < 2 → ℓ = ℓ0 ∨ ℓ = ℓ0 := by
                    intro ℓ hl; left; have := ℓ.2; exact Fin.ext (by simp [ℓ0]; omega)
                  obtain ⟨γ, hγ⟩ := FL ℓ0 ℓ0 0 (c ⟨ℓ0, h0⟩ - c' ⟨ℓ0, h0⟩) (c ⟨ℓ0, h0⟩) (c ⟨ℓ0, h0⟩)
                  refine ⟨γ, fun u hu v hv => ?_⟩
                  rw [← hγ u hu v hv, CLB ℓ0 ℓ0 h0 h0 hcov _ _ (fun _ => rfl)]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  have hu' : e.symm (a, (fun i : {ℓ : Fin n // ¬ ℓ.val < 2} => if i.1 = ℓ0 then c ⟨ℓ0, h0⟩ else c ⟨ℓ0, h0⟩))
                      - Pi.single ℓ0 0 = e.symm (a, c) := by
                    funext ℓ
                    simp only [Pi.sub_apply, he]
                    by_cases hl : ℓ.val < 2
                    · rw [dif_pos hl, dif_pos hl]
                      have : ℓ ≠ ℓ0 := fun h => h0 (h ▸ hl)
                      simp [Pi.single_apply, this]
                    · rw [dif_neg hl, dif_neg hl]
                      rcases hcov ℓ hl with rfl | rfl <;> simp
                  have hv' : e.symm (a, (fun i : {ℓ : Fin n // ¬ ℓ.val < 2} => if i.1 = ℓ0 then c ⟨ℓ0, h0⟩ else c ⟨ℓ0, h0⟩))
                      - Pi.single ℓ0 (c ⟨ℓ0, h0⟩ - c' ⟨ℓ0, h0⟩) = e.symm (a, c') := by
                    funext ℓ
                    simp only [Pi.sub_apply, he]
                    by_cases hl : ℓ.val < 2
                    · rw [dif_pos hl, dif_pos hl]
                      have : ℓ ≠ ℓ0 := fun h => h0 (h ▸ hl)
                      simp [Pi.single_apply, this]
                    · rw [dif_neg hl, dif_neg hl]
                      rcases hcov ℓ hl with rfl | rfl <;> simp
                  rw [hu', hv']
              · have hcc : ∀ c'' : ({ℓ : Fin n // ¬ ℓ.val < 2} → Fin (m+2)), c'' = c := by
                  intro c''; funext i; exact absurd (lt_of_lt_of_le i.1.2 (by omega)) i.2
                refine ⟨1, fun u hu v hv => ?_⟩
                rw [hinner, hsumE, one_mul]
                refine Finset.sum_congr rfl (fun a _ => ?_)
                rw [Finset.sum_eq_single c (fun c'' _ h => absurd (hcc c'') h) (by simp), hcc c']
            have ML : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (M N : Matrix ι κ ℂ),
                M * M.conjTranspose = N * N.conjTranspose → M.conjTranspose * N = 0 → M = 0 := by
              intro ι κ _ _ _ _ M N h1 h2
              have hP : (M * M.conjTranspose).conjTranspose * (M * M.conjTranspose) = 0 := by
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
                calc M * M.conjTranspose * (M * M.conjTranspose) = M * M.conjTranspose * (N * N.conjTranspose) := by rw [h1]
                  _ = M * (M.conjTranspose * N) * N.conjTranspose := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [h2]; simp
              have h3 : M * M.conjTranspose = 0 := by
                open ComplexOrder in exact Matrix.conjTranspose_mul_self_eq_zero.mp hP
              have h4 : M.conjTranspose.conjTranspose * M.conjTranspose = 0 := by
                rw [Matrix.conjTranspose_conjTranspose]; exact h3
              have h5 : M.conjTranspose = 0 := by
                open ComplexOrder in exact Matrix.conjTranspose_mul_self_eq_zero.mp h4
              rw [← Matrix.conjTranspose_conjTranspose M, h5, Matrix.conjTranspose_zero]
            have hfr : 2 ≤ Module.finrank ℂ C := hfin ▸ hb
            let OB := stdOrthonormalBasis ℂ C
            let i0 : Fin (Module.finrank ℂ C) := ⟨0, by omega⟩
            let i1 : Fin (Module.finrank ℂ C) := ⟨1, by omega⟩
            let ψ1 : EuclideanSpace ℂ (QuditIdx n (m+2)) := (OB i0 : C)
            let ψ2 : EuclideanSpace ℂ (QuditIdx n (m+2)) := (OB i1 : C)
            have hψ1 : ψ1 ∈ C := (OB i0).2
            have hψ2 : ψ2 ∈ C := (OB i1).2
            have hon := OB.orthonormal
            rw [orthonormal_iff_ite] at hon
            have h11 : inner ℂ ψ1 ψ1 = 1 := by
              have := hon i0 i0; simp only [if_true] at this; rw [← this]; rfl
            have h22 : inner ℂ ψ2 ψ2 = 1 := by
              have := hon i1 i1; simp only [if_true] at this; rw [← this]; rfl
            have h12 : inner ℂ ψ1 ψ2 = 0 := by
              have := hon i0 i1
              rw [if_neg (by simp [i0, i1, Fin.ext_iff])] at this; rw [← this]; rfl
            let M : Matrix ({ℓ : Fin n // ℓ.val < 2} → Fin (m+2)) ({ℓ : Fin n // ¬ ℓ.val < 2} → Fin (m+2)) ℂ :=
              Matrix.of fun a c => ψ1 (e.symm (a, c))
            let N : Matrix ({ℓ : Fin n // ℓ.val < 2} → Fin (m+2)) ({ℓ : Fin n // ¬ ℓ.val < 2} → Fin (m+2)) ℂ :=
              Matrix.of fun a c => ψ2 (e.symm (a, c))
            have hMN : M * M.conjTranspose = N * N.conjTranspose := by
              ext a a'
              rw [Matrix.mul_apply, Matrix.mul_apply]
              simp only [Matrix.conjTranspose_apply, M, N, Matrix.of_apply]
              obtain ⟨γ, hγ⟩ := LemA a' a
              have e1 := hγ ψ1 hψ1 ψ1 hψ1
              have e2 := hγ ψ2 hψ2 ψ2 hψ2
              rw [h11] at e1; rw [h22] at e2
              simp only [RCLike.star_def] at *
              rw [Finset.sum_congr rfl (fun c _ => mul_comm _ _), e1,
                Finset.sum_congr rfl (fun c _ => mul_comm _ _), e2]
            have hMN2 : M.conjTranspose * N = 0 := by
              ext c c'
              rw [Matrix.mul_apply]
              simp only [Matrix.conjTranspose_apply, M, N, Matrix.zero_apply, Matrix.of_apply]
              obtain ⟨γ, hγ⟩ := LemB c c'
              have e1 := hγ ψ1 hψ1 ψ2 hψ2
              rw [h12, mul_zero] at e1
              simpa only [RCLike.star_def] using e1
            have hM0 := ML M N hMN hMN2
            have : inner ℂ ψ1 ψ1 = 0 := by
              rw [hinner, hsumE]
              refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun c _ => ?_))
              have h' : M a c = 0 := by rw [hM0]; rfl
              have h'' : ψ1 (e.symm (a, c)) = 0 := h'
              rw [h'', mul_zero]
            rw [h11] at this
            exact one_ne_zero this
          · have hlin0 : ∀ (A B : Fin 5 → ZMod (m+2)) (d : ZMod (m+2)) (p' : Fin 5),
                (∀ ℓ, ℓ ≠ 0 → ℓ ≠ p' → A ℓ = 0 ∧ B ℓ = 0) →
                (∀ ℓ : Fin 5, B ℓ - A (ℓ + 4) - A (ℓ + 1) + d = 0) →
                (∀ ℓ, A ℓ = 0 ∧ B ℓ = 0) ∧ d = 0 := by
              intro A B d p' hs hE
              have E0 := hE 0
              have E1 := hE 1
              have E2 := hE 2
              have E3 := hE 3
              have E4 := hE 4
              simp only [Fin.reduceAdd] at E0 E1 E2 E3 E4
              fin_cases p'
              · obtain ⟨zA1, zB1⟩ := hs 1 (by decide) (by decide)
                obtain ⟨zA2, zB2⟩ := hs 2 (by decide) (by decide)
                obtain ⟨zA3, zB3⟩ := hs 3 (by decide) (by decide)
                obtain ⟨zA4, zB4⟩ := hs 4 (by decide) (by decide)
                refine ⟨fun ℓ => ?_, by linear_combination (-2) * E1 + (-1) * E2 + (2) * E3 + (2) * E4 + (2) * zA4 + (-1) * zA1 + (2) * zB1 + (1) * zB2 + (1) * zA3 + (-2) * zB3 + (-2) * zB4⟩
                fin_cases ℓ
                · exact ⟨(by linear_combination (-2) * E1 + (-1) * E2 + (2) * E3 + (1) * E4 + (2) * zA4 + (-1) * zA1 + (2) * zB1 + (1) * zB2 + (-2) * zB3 + (-1) * zB4 : A 0 = 0), (by linear_combination (1) * E0 + (-2) * E1 + (-2) * E2 + (1) * E3 + (2) * E4 + (2) * zA4 + (-1) * zA1 + (2) * zB1 + (-1) * zA2 + (2) * zB2 + (-1) * zB3 + (-2) * zB4 : B 0 = 0)⟩
                · exact ⟨zA1, zB1⟩
                · exact ⟨zA2, zB2⟩
                · exact ⟨zA3, zB3⟩
                · exact ⟨zA4, zB4⟩
              · obtain ⟨zA2, zB2⟩ := hs 2 (by decide) (by decide)
                obtain ⟨zA3, zB3⟩ := hs 3 (by decide) (by decide)
                obtain ⟨zA4, zB4⟩ := hs 4 (by decide) (by decide)
                refine ⟨fun ℓ => ?_, by linear_combination (1) * E3 + (1) * zA4 + (1) * zA2 + (-1) * zB3⟩
                fin_cases ℓ
                · exact ⟨(by linear_combination (1) * E3 + (-1) * E4 + (1) * zA4 + (1) * zA2 + (-1) * zA3 + (-1) * zB3 + (1) * zB4 : A 0 = 0), (by linear_combination (1) * E0 + (-1) * E2 + (1) * zA4 + (1) * zB2 + (-1) * zA3 : B 0 = 0)⟩
                · exact ⟨(by linear_combination (-1) * E2 + (1) * E3 + (1) * zA4 + (1) * zA2 + (1) * zB2 + (-1) * zA3 + (-1) * zB3 : A 1 = 0), (by linear_combination (1) * E1 + (-1) * E4 + (1) * zA2 + (-1) * zA3 + (1) * zB4 : B 1 = 0)⟩
                · exact ⟨zA2, zB2⟩
                · exact ⟨zA3, zB3⟩
                · exact ⟨zA4, zB4⟩
              · obtain ⟨zA1, zB1⟩ := hs 1 (by decide) (by decide)
                obtain ⟨zA3, zB3⟩ := hs 3 (by decide) (by decide)
                obtain ⟨zA4, zB4⟩ := hs 4 (by decide) (by decide)
                refine ⟨fun ℓ => ?_, by linear_combination (-1) * E1 + (1) * E3 + (1) * E4 + (1) * zA4 + (1) * zB1 + (1) * zA3 + (-1) * zB3 + (-1) * zB4⟩
                fin_cases ℓ
                · exact ⟨(by linear_combination (-1) * E1 + (1) * E3 + (1) * zA4 + (1) * zB1 + (-1) * zB3 : A 0 = 0), (by linear_combination (1) * E0 + (1) * E1 + (-1) * E3 + (-1) * E4 + (1) * zA1 + (-1) * zB1 + (-1) * zA3 + (1) * zB3 + (1) * zB4 : B 0 = 0)⟩
                · exact ⟨zA1, zB1⟩
                · exact ⟨(by linear_combination (-1) * E1 + (1) * E4 + (1) * zB1 + (1) * zA3 + (-1) * zB4 : A 2 = 0), (by linear_combination (1) * E1 + (1) * E2 + (-1) * E3 + (-1) * E4 + (-1) * zA4 + (1) * zA1 + (-1) * zB1 + (1) * zB3 + (1) * zB4 : B 2 = 0)⟩
                · exact ⟨zA3, zB3⟩
                · exact ⟨zA4, zB4⟩
              · obtain ⟨zA1, zB1⟩ := hs 1 (by decide) (by decide)
                obtain ⟨zA2, zB2⟩ := hs 2 (by decide) (by decide)
                obtain ⟨zA4, zB4⟩ := hs 4 (by decide) (by decide)
                refine ⟨fun ℓ => ?_, by linear_combination (1) * E1 + (1) * E2 + (-1) * E4 + (1) * zA1 + (-1) * zB1 + (1) * zA2 + (-1) * zB2 + (1) * zB4⟩
                fin_cases ℓ
                · exact ⟨(by linear_combination (1) * E2 + (-1) * E4 + (1) * zA1 + (-1) * zB2 + (1) * zB4 : A 0 = 0), (by linear_combination (1) * E0 + (-1) * E1 + (-1) * E2 + (1) * E4 + (1) * zA4 + (1) * zB1 + (-1) * zA2 + (1) * zB2 + (-1) * zB4 : B 0 = 0)⟩
                · exact ⟨zA1, zB1⟩
                · exact ⟨zA2, zB2⟩
                · exact ⟨(by linear_combination (1) * E1 + (-1) * E4 + (-1) * zB1 + (1) * zA2 + (1) * zB4 : A 3 = 0), (by linear_combination (-1) * E1 + (-1) * E2 + (1) * E3 + (1) * E4 + (1) * zA4 + (-1) * zA1 + (1) * zB1 + (1) * zB2 + (-1) * zB4 : B 3 = 0)⟩
                · exact ⟨zA4, zB4⟩
              · obtain ⟨zA1, zB1⟩ := hs 1 (by decide) (by decide)
                obtain ⟨zA2, zB2⟩ := hs 2 (by decide) (by decide)
                obtain ⟨zA3, zB3⟩ := hs 3 (by decide) (by decide)
                refine ⟨fun ℓ => ?_, by linear_combination (1) * E2 + (1) * zA1 + (-1) * zB2 + (1) * zA3⟩
                fin_cases ℓ
                · exact ⟨(by linear_combination (-1) * E1 + (1) * E2 + (1) * zA1 + (1) * zB1 + (-1) * zA2 + (-1) * zB2 + (1) * zA3 : A 0 = 0), (by linear_combination (1) * E0 + (-1) * E3 + (1) * zA1 + (-1) * zA2 + (1) * zB3 : B 0 = 0)⟩
                · exact ⟨zA1, zB1⟩
                · exact ⟨zA2, zB2⟩
                · exact ⟨zA3, zB3⟩
                · exact ⟨(by linear_combination (1) * E2 + (-1) * E3 + (1) * zA1 + (-1) * zA2 + (-1) * zB2 + (1) * zA3 + (1) * zB3 : A 4 = 0), (by linear_combination (-1) * E1 + (1) * E4 + (1) * zB1 + (-1) * zA2 + (1) * zA3 : B 4 = 0)⟩
            have hlin : ∀ (A B : Fin 5 → ZMod (m+2)) (d : ZMod (m+2)) (p p' : Fin 5),
                (∀ ℓ, ℓ ≠ p → ℓ ≠ p' → A ℓ = 0 ∧ B ℓ = 0) →
                (∀ ℓ : Fin 5, B ℓ - A (ℓ + 4) - A (ℓ + 1) + d = 0) →
                (∀ ℓ, A ℓ = 0 ∧ B ℓ = 0) ∧ d = 0 := by
              intro A B d p p' hs hE
              have key := hlin0 (fun ℓ => A (ℓ + p)) (fun ℓ => B (ℓ + p)) d (p' - p)
                (fun ℓ h0 h1 => hs (ℓ + p) (fun h => h0 (by rw [← add_sub_cancel_right ℓ p, h, sub_self]))
                  (fun h => h1 (by rw [← h, add_sub_cancel_right])))
                (fun ℓ => by
                  have := hE (ℓ + p)
                  rwa [add_right_comm ℓ p 4, add_right_comm ℓ p 1] at this)
              refine ⟨fun ℓ => ?_, key.2⟩
              have := key.1 (ℓ - p)
              simpa only [sub_add_cancel] using this
            -- the pentagon graph code
            let Q : QuditIdx 5 (m+2) → ZMod (m+2) := fun x => z (x 0) * z (x 1) + z (x 1) * z (x 2) + z (x 2) * z (x 3) + z (x 3) * z (x 4) + z (x 4) * z (x 0)
            let S : QuditIdx 5 (m+2) → ZMod (m+2) := fun x => z (x 0) + z (x 1) + z (x 2) + z (x 3) + z (x 4)
            let ψ : ZMod (m+2) → EuclideanSpace ℂ (QuditIdx 5 (m+2)) := fun c => WithLp.toLp 2 (fun x => χ (Q x + c * S x))
            let Φ : (Fin 5 → Fin (m+2) × Fin (m+2)) → ZMod (m+2) → QuditIdx 5 (m+2) → ZMod (m+2) :=
              fun e c x => (∑ ℓ, z (e ℓ).2 * z (x ℓ - (e ℓ).1)) + Q (fun ℓ => x ℓ - (e ℓ).1) + c * S (fun ℓ => x ℓ - (e ℓ).1)
            have hEψ : ∀ e c x, (Matrix.toEuclideanLin (weylError 5 (m+2) e) (ψ c)) x = χ (Φ e c x) := by
              intro e c x
              rw [hW]
              show (∏ ℓ, χ (z (e ℓ).2 * z (x ℓ - (e ℓ).1))) * χ (Q (fun ℓ => x ℓ - (e ℓ).1) + c * S (fun ℓ => x ℓ - (e ℓ).1)) = _
              simp only [Φ, χadd, χsp, mul_assoc]
            have hIΦ : ∀ e c e' c', inner ℂ (Matrix.toEuclideanLin (weylError 5 (m+2) e) (ψ c))
                (Matrix.toEuclideanLin (weylError 5 (m+2) e') (ψ c')) = ∑ x, χ (Φ e' c' x - Φ e c x) := by
              intro e c e' c'
              rw [hinner]
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [hEψ, hEψ, χconj, ← χadd]; ring_nf
            have hz : ∀ (a b : Fin (m+2)), z (a - b) = z a - z b := fun a b => rfl
            have hz2 : ∀ (a b : Fin (m+2)), z (a + b) = z a + z b := fun a b => rfl
            have hz0' : z 0 = 0 := rfl
            have hz1 : z 1 = 1 := rfl
            have hshift1 : ∀ e c (ℓ0 : Fin 5) x, Φ e c (x + Pi.single ℓ0 1) = Φ e c x +
                (z (e ℓ0).2 + c + z (x (ℓ0 + 4)) + z (x (ℓ0 + 1)) - z (e (ℓ0 + 4)).1 - z (e (ℓ0 + 1)).1) := by
              intro e c ℓ0 x
              fin_cases ℓ0 <;>
              simp only [Φ, Q, S, Fin.sum_univ_five, Pi.add_apply, hz, hz2, Fin.isValue, Fin.reduceAdd, Pi.single_apply] <;>
              simp [hz0', hz1] <;> ring
            have hshift : ∀ e c e' c' (ℓ0 : Fin 5) x, Φ e' c' (x + Pi.single ℓ0 1) - Φ e c (x + Pi.single ℓ0 1) =
                (Φ e' c' x - Φ e c x) + ((z (e' ℓ0).2 - z (e ℓ0).2) - (z (e' (ℓ0 + 4)).1 - z (e (ℓ0 + 4)).1)
                  - (z (e' (ℓ0 + 1)).1 - z (e (ℓ0 + 1)).1) + (c' - c)) := by
              intro e c e' c' ℓ0 x
              rw [hshift1, hshift1]; ring
            have hsupp : ∀ (e : Fin 5 → Fin (m+2) × Fin (m+2)), errorWeight e ≤ 1 →
                ∃ p, ∀ ℓ, ℓ ≠ p → z (e ℓ).1 = 0 ∧ z (e ℓ).2 = 0 := by
              intro e he
              unfold errorWeight at he
              have key : ∀ ℓ, ℓ ∉ (Finset.univ.filter fun ℓ => ((e ℓ).1 : ℕ) ≠ 0 ∨ ((e ℓ).2 : ℕ) ≠ 0) →
                  z (e ℓ).1 = 0 ∧ z (e ℓ).2 = 0 := by
                intro ℓ hl
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hl
                refine ⟨?_, ?_⟩
                · rw [← z_val, hl.1, Nat.cast_zero]
                · rw [← z_val, hl.2, Nat.cast_zero]
              by_cases hne : (Finset.univ.filter fun ℓ => ((e ℓ).1 : ℕ) ≠ 0 ∨ ((e ℓ).2 : ℕ) ≠ 0).Nonempty
              · obtain ⟨p, hp⟩ := hne
                exact ⟨p, fun ℓ hℓ => key ℓ (fun hl => hℓ (Finset.card_le_one.mp he ℓ hl p hp))⟩
              · rw [Finset.not_nonempty_iff_eq_empty] at hne
                exact ⟨0, fun ℓ _ => key ℓ (by rw [hne]; simp)⟩
            have hG : ∀ (h j : {e : Fin 5 → Fin (m+2) × Fin (m+2) // errorWeight e ≤ 1}) (c c' : ZMod (m+2)),
                ∑ x, χ (Φ j.1 c' x - Φ h.1 c x) = if h = j ∧ c = c' then ((m+2 : ℂ))^5 else 0 := by
              intro h j c c'
              split_ifs with H
              · obtain ⟨rfl, rfl⟩ := H
                simp [χzero]
              · by_cases hκ : ∃ ℓ0 : Fin 5, ((z (j.1 ℓ0).2 - z (h.1 ℓ0).2) - (z (j.1 (ℓ0 + 4)).1 - z (h.1 (ℓ0 + 4)).1)
                    - (z (j.1 (ℓ0 + 1)).1 - z (h.1 (ℓ0 + 1)).1) + (c' - c)) ≠ 0
                · obtain ⟨ℓ0, hℓ0⟩ := hκ
                  exact hsum0 _ (Pi.single ℓ0 1) _ (fun x => hshift h.1 c j.1 c' ℓ0 x) hℓ0
                · push Not at hκ
                  exfalso; apply H
                  obtain ⟨p, hp⟩ := hsupp h.1 h.2
                  obtain ⟨p', hp'⟩ := hsupp j.1 j.2
                  obtain ⟨h1, h2⟩ := hlin (fun ℓ => z (j.1 ℓ).1 - z (h.1 ℓ).1) (fun ℓ => z (j.1 ℓ).2 - z (h.1 ℓ).2) (c' - c) p p'
                    (fun ℓ hl hl' => ⟨by rw [(hp ℓ hl).1, (hp' ℓ hl').1, sub_zero], by rw [(hp ℓ hl).2, (hp' ℓ hl').2, sub_zero]⟩) hκ
                  refine ⟨Subtype.ext (funext fun ℓ => Prod.ext (sub_eq_zero.mp (h1 ℓ).1).symm (sub_eq_zero.mp (h1 ℓ).2).symm), (sub_eq_zero.mp h2).symm⟩
            haveI : Fact (1 < m+2) := ⟨by omega⟩
            have hz0 : z 0 = 0 := rfl
            have hN : ((m+2 : ℂ))^5 ≠ 0 := pow_ne_zero _ (by norm_cast)
            have hId : ∀ v : EuclideanSpace ℂ (QuditIdx 5 (m+2)), Matrix.toEuclideanLin (weylError 5 (m+2) 0) v = v := by
              intro v
              refine PiLp.ext (fun x => ?_)
              rw [hW]
              simp [hz0, χzero]
            have w0 : errorWeight (0 : Fin 5 → Fin (m+2) × Fin (m+2)) ≤ 1 := by unfold errorWeight; simp
            have hψψ : ∀ c c', inner ℂ (ψ c) (ψ c') = if c = c' then ((m+2 : ℂ))^5 else 0 := by
              intro c c'
              have := hG ⟨0, w0⟩ ⟨0, w0⟩ c c'
              rw [← hIΦ, hId, hId] at this
              simpa using this
            have hE : ∀ (h j : {e : Fin 5 → Fin (m+2) × Fin (m+2) // errorWeight e ≤ 1}) c c',
                inner ℂ (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 h) (ψ c))
                  (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 j) (ψ c')) = (if h = j then 1 else 0) * inner ℂ (ψ c) (ψ c') := by
              intro h j c c'
              simp only [rotationError]
              rw [hIΦ, hG, hψψ]
              by_cases hhj : h = j <;> by_cases hc : c = c' <;> simp [hhj, hc]
            let C : Submodule ℂ (EuclideanSpace ℂ (QuditIdx 5 (m+2))) := Submodule.span ℂ (Set.range ![ψ 0, ψ 1])
            have hKLC : ∀ (h j : {e : Fin 5 → Fin (m+2) × Fin (m+2) // errorWeight e ≤ 1}), ∀ u ∈ C, ∀ v ∈ C,
                inner ℂ (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 h) u)
                  (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 j) v) = (if h = j then 1 else 0) * inner ℂ u v := by
              intro h j u hu v hv
              obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
              obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
              simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              simp only [_root_.map_add, _root_.map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hE]
              ring
            refine ⟨C, ?_, ⟨fun h j => if h = j then 1 else 0, hKLC⟩, ?_⟩
            · rw [finrank_span_eq_card]
              · simp
              · refine LinearIndependent.pair_iff.mpr (fun s t hst => ?_)
                have h0 := congrArg (inner ℂ (ψ 0)) hst
                have h1 := congrArg (inner ℂ (ψ 1)) hst
                simp only [inner_add_right, inner_smul_right, hψψ, inner_zero_right] at h0 h1
                simp at h0 h1
                exact ⟨h0.resolve_right (by norm_cast), h1.resolve_right (by norm_cast)⟩
            · intro φ hφ hn
              have : (Matrix.of fun a b => inner ℂ (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 a) φ)
                  (Matrix.toEuclideanLin (rotationError 5 (m+2) 1 b) φ)) = 1 := by
                ext a b
                rw [Matrix.of_apply, hKLC a b φ hφ φ hφ, inner_self_eq_norm_sq_to_K, hn]
                simp [Matrix.one_apply]
              rw [this, Matrix.det_one]
              exact one_ne_zero
