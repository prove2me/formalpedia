-- Prove2me | Definitions.hex_33.hex_07.Def_RNotes_P2M_PartI_theorem_4_2_1_gordon_biseries
-- name    : RNotes_P2M_PartI_theorem_4_2_1_gordon_biseries
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:10:02.451258+00:00
-- url     : https://prove2.me/theorems/3307b9d6-0be7-56e3-bfba-f5c8b880d620
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_4_2_1_gordon_biseries
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_4_2_1_gordon_biseries` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_4_2_1_gordon_biseries of the rnote repository at ea7f0168.

import Mathlib
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gordon's theorem, Package A: bivariate formal-series infrastructure.

Ambient ring `R = ℤ[[q]]`, `𝓡 = R[[x]] = PowerSeries (PowerSeries ℤ)`.
The outer variable is `x` (number of parts), the inner variable is `q` (weight).
-/
namespace RamanujanLostNotebook.PartI
open PowerSeries

open scoped BigOperators

noncomputable section

/-- Bivariate coefficient `[x^m q^n]F`. -/
def bicoeff (F : PowerSeries (PowerSeries ℤ)) (m n : ℕ) : ℤ :=
  (F.coeff m).coeff n

/-- Extensionality for bivariate power series. -/
theorem bicoeff_ext {F G : PowerSeries (PowerSeries ℤ)}
    (h : ∀ m n, bicoeff F m n = bicoeff G m n) : F = G := by
  apply PowerSeries.ext
  intro m
  apply PowerSeries.ext
  intro n
  exact h m n

/-- Admissibility condition (1.1): `q`-weight is at least the number of parts. -/
def Adm (F : PowerSeries (PowerSeries ℤ)) : Prop :=
  ∀ m n, n < m → bicoeff F m n = 0

theorem adm_zero : Adm 0 := by
  intro m n h
  simp [bicoeff]

theorem adm_one : Adm 1 := by
  intro m n h
  have hm : m ≠ 0 := by omega
  simp [bicoeff, hm]

theorem adm_add {F G : PowerSeries (PowerSeries ℤ)} (hF : Adm F) (hG : Adm G) :
    Adm (F + G) := by
  intro m n h
  rw [bicoeff]
  simp only [map_add]
  have hF' : (PowerSeries.coeff n) ((PowerSeries.coeff m) F) = 0 := by
    simpa [bicoeff] using hF m n h
  have hG' : (PowerSeries.coeff n) ((PowerSeries.coeff m) G) = 0 := by
    simpa [bicoeff] using hG m n h
  rw [hF', hG']
  simp

theorem adm_neg {F : PowerSeries (PowerSeries ℤ)} (hF : Adm F) : Adm (-F) := by
  intro m n h
  rw [bicoeff]
  simp only [map_neg]
  have hF' : (PowerSeries.coeff n) ((PowerSeries.coeff m) F) = 0 := by
    simpa [bicoeff] using hF m n h
  rw [hF']
  simp

theorem adm_mul {F G : PowerSeries (PowerSeries ℤ)} (hF : Adm F) (hG : Adm G) :
    Adm (F * G) := by
  intro m n h
  rw [bicoeff, PowerSeries.coeff_mul]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = m := by simpa using hp
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hq' : q.1 + q.2 = n := by simpa using hq
  by_cases h1 : q.1 < p.1
  · have hF' : (PowerSeries.coeff q.1) ((PowerSeries.coeff p.1) F) = 0 := by
      simpa [bicoeff] using hF p.1 q.1 h1
    rw [hF']
    simp
  · have h2 : q.2 < p.2 := by omega
    have hG' : (PowerSeries.coeff q.2) ((PowerSeries.coeff p.2) G) = 0 := by
      simpa [bicoeff] using hG p.2 q.2 h2
    rw [hG']
    simp

/-! ## Evaluation at `x = 1` -/

/-- Evaluation at `x = 1`, defined on the admissible subring by (1.2). -/
def evalXOne (F : PowerSeries (PowerSeries ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => ∑ m ∈ Finset.range (n + 1), bicoeff F m n)

theorem evalXOne_coeff (F : PowerSeries (PowerSeries ℤ)) (n : ℕ) :
    (evalXOne F).coeff n = ∑ m ∈ Finset.range (n + 1), bicoeff F m n := by
  simp [evalXOne]

theorem evalXOne_zero : evalXOne 0 = 0 := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_coeff]
  simp [bicoeff]

theorem evalXOne_one : evalXOne 1 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_coeff]
  have h : ∀ m ∈ Finset.range (n + 1),
      bicoeff 1 m n = if m = 0 then (1 : PowerSeries ℤ).coeff n else 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simp [bicoeff]
    · simp [bicoeff, hm0]
  rw [Finset.sum_congr rfl h]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hne
    simp [hne]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

theorem evalXOne_add (F G : PowerSeries (PowerSeries ℤ)) :
    evalXOne (F + G) = evalXOne F + evalXOne G := by
  apply PowerSeries.ext
  intro n
  simp only [evalXOne_coeff, map_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  simp [bicoeff, map_add]

theorem evalXOne_neg (F : PowerSeries (PowerSeries ℤ)) :
    evalXOne (-F) = -evalXOne F := by
  apply PowerSeries.ext
  intro n
  simp only [evalXOne_coeff, map_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  simp [bicoeff, map_neg]

/-! ## A reindexing lemma -/

/-- Summing over `p` with `p.1 + p.2 ≤ n` is the same as summing over the square
`range (n+1) × range (n+1)`, provided the summand vanishes outside the triangle. -/
theorem sum_range_antidiagonal_eq (n : ℕ) (h : ℕ × ℕ → ℤ)
    (hzero : ∀ p, n < p.1 + p.2 → h p = 0) :
    (∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, h p)
      = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), h p := by
  let S₁ : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.range (n + 1)).sigma (fun m => Finset.HasAntidiagonal.antidiagonal m)
  let S₂ : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let S₃ : Finset (ℕ × ℕ) := S₂.filter (fun p => p.1 + p.2 ≤ n)
  have h1 : (∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, h p)
      = ∑ x ∈ S₁, h x.2 := by
    rw [Finset.sum_sigma']
  have h2 : (∑ x ∈ S₁, h x.2) = ∑ p ∈ S₃, h p := by
    refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S₁, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      obtain ⟨hx1, hx2⟩ := hx
      simp only [S₃, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [S₁, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      obtain ⟨_, hx₁'⟩ := hx₁
      obtain ⟨_, hx₂'⟩ := hx₂
      rcases x₁ with ⟨m₁, p₁⟩
      rcases x₂ with ⟨m₂, p₂⟩
      simp only at heq
      subst heq
      simp only at hx₁' hx₂'
      have hm : m₁ = m₂ := by rw [← hx₁', ← hx₂']
      subst hm
      rfl
    · intro p hp
      simp only [S₃, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      refine ⟨Sigma.mk (p.1 + p.2) p, ?_, rfl⟩
      simp only [S₁, Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · intro x hx
      rfl
  have h3 : (∑ p ∈ S₃, h p) = ∑ p ∈ S₂, h p := by
    apply Finset.sum_subset
    · intro p hp
      exact (Finset.mem_filter.mp hp).1
    · intro p hpS2 hpS3
      simp only [S₃, Finset.mem_filter, not_and_or, not_le] at hpS3
      rcases hpS3 with h | h
      · exact absurd hpS2 h
      · exact hzero p h
  rw [h1, h2, h3]

/-! ## Multiplicativity of `evalXOne` -/

theorem bicoeff_mul (F G : PowerSeries (PowerSeries ℤ)) (m n : ℕ) :
    bicoeff (F * G) m n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          bicoeff F p.1 q.1 * bicoeff G p.2 q.2 := by
  rw [bicoeff, PowerSeries.coeff_mul]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [PowerSeries.coeff_mul]
  simp only [bicoeff]

theorem evalXOne_mul {F G : PowerSeries (PowerSeries ℤ)} (hF : Adm F) (hG : Adm G) :
    evalXOne (F * G) = evalXOne F * evalXOne G := by
  apply PowerSeries.ext
  intro n
  rw [evalXOne_coeff, PowerSeries.coeff_mul]
  simp only [evalXOne_coeff]
  have hL : (∑ m ∈ Finset.range (n+1), bicoeff (F*G) m n)
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
            bicoeff F i q.1 * bicoeff G j q.2 := by
    simp only [bicoeff_mul]
    rw [Finset.sum_sigma']
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_sigma]
    rw [sum_range_antidiagonal_eq (n := n)
      (h := fun p => bicoeff F p.1 q.1 * bicoeff G p.2 q.2)]
    · rw [Finset.sum_product]
    · intro p hp
      have hq' : q.1 + q.2 = n := by simpa using hq
      by_cases h1 : q.1 < p.1
      · have : bicoeff F p.1 q.1 = 0 := hF p.1 q.1 h1
        simp [this]
      · have h2 : q.2 < p.2 := by omega
        have : bicoeff G p.2 q.2 = 0 := hG p.2 q.2 h2
        simp [this]
  have hR : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ i ∈ Finset.range (p.1+1), bicoeff F i p.1) *
        (∑ j ∈ Finset.range (p.2+1), bicoeff G j p.2))
      = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
          ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1),
            bicoeff F i q.1 * bicoeff G j q.2 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_mul_sum]
    have hp' : p.1 + p.2 = n := by simpa using hp
    have hp1 : p.1 ≤ n := by omega
    have hp2 : p.2 ≤ n := by omega
    have hinner : ∀ i,
        (∑ j ∈ Finset.range (p.2+1), bicoeff F i p.1 * bicoeff G j p.2)
          = ∑ j ∈ Finset.range (n+1), bicoeff F i p.1 * bicoeff G j p.2 := by
      intro i
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j hj hjnot
        simp only [Finset.mem_range] at hj hjnot
        have : bicoeff G j p.2 = 0 := hG j p.2 (by omega)
        simp [this]
    simp_rw [hinner]
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i hi hinot
      simp only [Finset.mem_range] at hi hinot
      have : bicoeff F i p.1 = 0 := hF i p.1 (by omega)
      simp [this]
  rw [hL, hR]

/-! ## The `x ↦ xq` endomorphism -/

/-- The substitution `x ↦ xq`, defined by `[x^m]σ(F) = q^m [x^m]F`. -/
def xqSubst (F : PowerSeries (PowerSeries ℤ)) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk (fun m => (PowerSeries.X : PowerSeries ℤ)^m * (PowerSeries.coeff m F))

theorem xqSubst_coeff (F : PowerSeries (PowerSeries ℤ)) (m : ℕ) :
    (xqSubst F).coeff m = (PowerSeries.X : PowerSeries ℤ)^m * (PowerSeries.coeff m F) := by
  simp [xqSubst]

theorem xqSubst_adm (F : PowerSeries (PowerSeries ℤ)) : Adm (xqSubst F) := by
  intro m n h
  rw [bicoeff, xqSubst_coeff, PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = n := by simpa using hp
  by_cases hpm : p.1 = m
  · subst hpm
    omega
  · rw [PowerSeries.coeff_X_pow, if_neg hpm]
    simp

theorem xqSubst_zero : xqSubst 0 = 0 := by
  apply PowerSeries.ext
  intro m
  simp [xqSubst_coeff]

theorem xqSubst_one : xqSubst 1 = 1 := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff]
  by_cases hm : m = 0
  · subst hm
    simp
  · simp [hm]

theorem xqSubst_add (F G : PowerSeries (PowerSeries ℤ)) :
    xqSubst (F + G) = xqSubst F + xqSubst G := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, map_add, map_add, xqSubst_coeff, xqSubst_coeff, mul_add]

theorem xqSubst_neg (F : PowerSeries (PowerSeries ℤ)) :
    xqSubst (-F) = -xqSubst F := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, map_neg, map_neg, xqSubst_coeff, mul_neg]

theorem xqSubst_mul (F G : PowerSeries (PowerSeries ℤ)) :
    xqSubst (F * G) = xqSubst F * xqSubst G := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, PowerSeries.coeff_mul, Finset.mul_sum]
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = m := by simpa using hp
  rw [xqSubst_coeff, xqSubst_coeff]
  rw [← hp', pow_add]
  ring

theorem xqSubst_X_pow (d : ℕ) :
    xqSubst ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^d)
      = ((PowerSeries.X : PowerSeries (PowerSeries ℤ)) *
          PowerSeries.C (PowerSeries.X : PowerSeries ℤ))^d := by
  apply PowerSeries.ext
  intro m
  rw [xqSubst_coeff, PowerSeries.coeff_X_pow]
  rw [mul_pow, PowerSeries.coeff_mul]
  by_cases hm : m = d
  · rw [hm]
    rw [if_pos rfl, Finset.sum_eq_single (d, 0)]
    · simp [PowerSeries.coeff_X_pow]
    · intro b hb hne
      have hb' : b.1 + b.2 = d := by simpa using hb
      by_cases hb1 : b.1 = d
      · rw [PowerSeries.coeff_X_pow, if_pos hb1]
        have hb2 : b.2 = 0 := by omega
        have hb_eq : b = (d, 0) := Prod.ext hb1 hb2
        rw [hb_eq] at hne
        simp at hne
      · rw [PowerSeries.coeff_X_pow, if_neg hb1]
        simp
    · intro h
      exfalso
      apply h
      simp
  · rw [if_neg hm, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p.1 + p.2 = m := by simpa using hp
    by_cases hp1 : p.1 = d
    · rw [PowerSeries.coeff_X_pow, if_pos hp1]
      have hp2 : p.2 ≠ 0 := by
        intro h2
        apply hm
        rw [← hp', h2, add_zero]
        exact hp1
      rw [← map_pow, PowerSeries.coeff_C, if_neg hp2]
      simp
    · rw [PowerSeries.coeff_X_pow, if_neg hp1]
      simp

theorem xqSubst_X_pow_mul (F : PowerSeries (PowerSeries ℤ)) (d : ℕ) :
    xqSubst ((PowerSeries.X : PowerSeries (PowerSeries ℤ))^d * F)
      = ((PowerSeries.X : PowerSeries (PowerSeries ℤ)) *
          PowerSeries.C (PowerSeries.X : PowerSeries ℤ))^d * xqSubst F := by
  rw [xqSubst_mul, xqSubst_X_pow]

/-! ## Locally finite sums -/

/-- The locally finite sum of a family of series, defined coefficientwise. -/
def lfSum (A : ℕ → PowerSeries (PowerSeries ℤ)) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk (fun m => ∑ r ∈ Finset.range (m+1), (PowerSeries.coeff m) (A r))

theorem lfSum_coeff (A : ℕ → PowerSeries (PowerSeries ℤ)) (m : ℕ) :
    (lfSum A).coeff m = ∑ r ∈ Finset.range (m+1), (PowerSeries.coeff m) (A r) := by
  simp [lfSum]

theorem lfSum_zero : lfSum (fun _ => 0) = 0 := by
  apply PowerSeries.ext
  intro m
  simp [lfSum_coeff]

theorem lfSum_add (A B : ℕ → PowerSeries (PowerSeries ℤ)) :
    lfSum (fun r => A r + B r) = lfSum A + lfSum B := by
  apply PowerSeries.ext
  intro m
  rw [lfSum_coeff]
  simp_rw [map_add]
  rw [Finset.sum_add_distrib, lfSum_coeff, lfSum_coeff]

theorem lfSum_neg (A : ℕ → PowerSeries (PowerSeries ℤ)) :
    lfSum (fun r => -A r) = -lfSum A := by
  apply PowerSeries.ext
  intro m
  rw [lfSum_coeff]
  simp_rw [map_neg]
  rw [Finset.sum_neg_distrib, lfSum_coeff]

theorem lfSum_succ_reindex (A : ℕ → PowerSeries (PowerSeries ℤ))
    (h : ∀ m r, m < r → (PowerSeries.coeff m) (A r) = 0) :
    lfSum (fun r => A (r+1)) = lfSum A - A 0 := by
  apply PowerSeries.ext
  intro m
  rw [lfSum_coeff, map_sub, lfSum_coeff]
  have hsum : (∑ r ∈ Finset.range (m+1), (PowerSeries.coeff m) (A (r+1)))
      = (∑ r ∈ Finset.range (m+1), (PowerSeries.coeff m) (A r))
        - (PowerSeries.coeff m) (A 0) := by
    have h1 := Finset.sum_range_succ' (fun s => (PowerSeries.coeff m) (A s)) (m+1)
    have h2 := Finset.sum_range_succ (fun s => (PowerSeries.coeff m) (A s)) (m+1)
    rw [h2, h m (m+1) (by omega), add_zero] at h1
    rw [h1]
    abel
  rw [hsum]

end
end RamanujanLostNotebook.PartI


