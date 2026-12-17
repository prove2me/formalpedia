-- Prove2me | solution 1 for OracleDistill.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:35:53.107235+00:00
-- url     : https://prove2.me/submissions/40c4fc71-d5a4-4e22-bf52-c2fec729ddd3

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace A8Lemma9

lemma sgn_prod {n : ℕ} (a z : Bits n) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn dotB
  rw [← Finset.prod_const, Finset.prod_filter]

lemma sgn_xor {n : ℕ} (a y x : Bits n) : sgn a (xorB y x) = sgn a y * sgn a x := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases y i <;> cases x i <;> simp

lemma sgn_sq {n : ℕ} (a x : Bits n) : sgn a x * sgn a x = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma xorB_xorB {n : ℕ} (y x : Bits n) : xorB (xorB y x) x = y := by
  funext i
  unfold xorB
  cases y i <;> cases x i <;> rfl

/-- Translation by `x` on bitstrings. -/
def xorEquiv {n : ℕ} (x : Bits n) : Bits n ≃ Bits n where
  toFun z := xorB z x
  invFun z := xorB z x
  left_inv z := xorB_xorB z x
  right_inv z := xorB_xorB z x

lemma enc_ket {n L : ℕ} (Θs : Bits n → ℂ) (x : Bits n) (q : QI n L) (y : Bits n) :
    (encIV Θs L *ᵥ ket x) (q, y) = if y = x then ∏ l, queryState Θs x (q l) else 0 := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [encIV, ket]
  · intro b _ hb
    simp [ket, hb]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma zop_apply {n L : ℕ} (e : Fin L → Bits n) (w : QI n L × Bits n → ℂ) (q : QI n L)
    (y : Bits n) :
    ((piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *ᵥ w) (q, y) =
      (∏ l, sgn (e l) (q l)) * w (q, y) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single y]
    · simp [piMat, zStr, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
    · intro b _ hb
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ y) h
  · intro q' _ hq'
    apply Finset.sum_eq_zero
    intro y' _
    obtain ⟨l, hl⟩ : ∃ l, q l ≠ q' l := by
      by_contra h
      push_neg at h
      exact hq' (funext h).symm
    have h0 : piMat (fun l => zStr (e l)) q q' = 0 := by
      simp only [piMat, Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      simp [zStr, Matrix.diagonal_apply, hl]
    simp [Matrix.kroneckerMap_apply, h0]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- One block of the inner product: the EOC of the seed, transported by `X^x`. -/
lemma block {n r : ℕ} (Θs : Bits n → ℂ) (hEOC : EOC Θs r) (x : Bits n) (a b : Bits n)
    (ha : weight a ≤ r) (hb : weight b ≤ r) :
    ∑ z, star (queryState Θs x z) * (sgn a z * sgn b z * queryState Θs x z) =
      if a = b then 1 else 0 := by
  have h := hEOC a b ha hb
  unfold ip at h
  simp only [zStr, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal] at h
  have hsub : ∑ z, star (queryState Θs x z) * (sgn a z * sgn b z * queryState Θs x z) =
      sgn a x * sgn b x * ∑ y, star (Θs y) * (sgn a y * sgn b y * Θs y) := by
    rw [← Equiv.sum_comp (xorEquiv x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [xorEquiv, Equiv.coe_fn_mk, queryState, xorB_xorB, sgn_xor]
    ring
  rw [hsub, h]
  split_ifs with hab
  · rw [hab, sgn_sq, mul_one]
  · rw [mul_zero]

end A8Lemma9

open A8Lemma9 in
/-- **Lemma 9** (Index logical subspace satisfies the KLC; arXiv:2609.31596v1, Lemma 9, p. 36).
Suppose each query state satisfies the EOC (A2) for `r` errors. Then the index logical states
`|x̄_I⟩ = ⊗_l |Θ(x)⟩_{QI_l} ⊗ |x⟩_{DI}` satisfy the KLC for a non-degenerate code with respect to the
error set `{Z^{e⃗} : e⃗ ∈ K_r^L}`: `⟨x̄'_I| Z^{e⃗} Z^{e⃗'} |x̄_I⟩ = δ_{x,x'} δ_{e⃗,e⃗'}` (B17).
The query states are generated from the seed `Θ_s` (Eq. (19)); the EOC are stated for the seed,
which is equivalent (PDF 10). -/
theorem solution {n : ℕ} (Θs : Bits n → ℂ) (r L : ℕ) (hEOC : EOC Θs r) (x x' : Bits n)
    (e e' : Fin L → Bits n) (he : ∀ l, weight (e l) ≤ r) (he' : ∀ l, weight (e' l) ≤ r) :
    ip (encIV Θs L *ᵥ ket x')
        (((piMat (fun l => zStr (e l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) *
          (piMat (fun l => zStr (e' l)) ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ))) *ᵥ
            (encIV Θs L *ᵥ ket x)) =
      if x = x' ∧ e = e' then 1 else 0 := by
  rw [← Matrix.mulVec_mulVec]
  unfold ip
  rw [Fintype.sum_prod_type]
  simp only [zop_apply, enc_ket]
  by_cases hx : x = x'
  · subst hx
    -- only `y = x` contributes
    have h1 : ∀ q : QI n L, (∑ y : Bits n, star (if y = x then ∏ l, queryState Θs x (q l) else 0) *
        ((∏ l, sgn (e l) (q l)) * ((∏ l, sgn (e' l) (q l)) *
          (if y = x then ∏ l, queryState Θs x (q l) else 0)))) =
        ∏ l, (star (queryState Θs x (q l)) *
          (sgn (e l) (q l) * sgn (e' l) (q l) * queryState Θs x (q l))) := by
      intro q
      rw [Finset.sum_eq_single x]
      · simp only [if_true, star_prod]
        try simp only [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro l _
        ring
      · intro y _ hy
        simp [hy]
      · intro h
        exact absurd (Finset.mem_univ x) h
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (l : Fin L) (z : Bits n) => star (queryState Θs x z) *
      (sgn (e l) z * sgn (e' l) z * queryState Θs x z))]
    simp_rw [block Θs hEOC x _ _ (he _) (he' _)]
    rw [Finset.prod_boole]
    simp only [true_and, Finset.mem_univ, forall_const]
    by_cases hee : e = e'
    · simp [hee]
    · have : ¬ ∀ l, e l = e' l := fun h => hee (funext h)
      simp [hee, this]
  · rw [if_neg (fun h => hx h.1)]
    apply Finset.sum_eq_zero
    intro q _
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y = x
    · subst hy
      simp [hx]
    · simp [hy]
