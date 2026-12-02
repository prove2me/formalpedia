-- Prove2me | solution 1 for RobustQueueRatio.SPStability.completelyS_rank_one_segment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:37:12.921522+00:00
-- url     : https://prove2.me/submissions/7cb27dbf-d681-4c4c-a970-35563d8faf94

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Theorems.hex_b8.hex_d9.Thm_RobustQueueRatio_SPStability_ville_alternative

open Matrix RobustQueueRatio.SPStability


namespace CSSeg

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `A` is an S-matrix on the principal block `c`, witnessed by a vector supported on `c`. -/
def SOn (A : Matrix ι ι ℝ) (c : Finset ι) : Prop :=
  ∃ u : ι → ℝ, (∀ i ∈ c, 0 < u i) ∧ (∀ i ∉ c, u i = 0) ∧ ∀ i ∈ c, 0 < (A *ᵥ u) i

noncomputable def supp (v : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => v i ≠ 0)

lemma mem_supp {v : ι → ℝ} {i : ι} : i ∈ supp v ↔ v i ≠ 0 := by simp [supp]

lemma ssm_aux (A : Matrix ι ι ℝ) : ∀ (n : ℕ) (v : ι → ℝ), (supp v).card ≤ n → (∀ i, 0 ≤ v i) →
    v ≠ 0 → (∀ c, c ⊆ supp v → c.Nonempty → SOn A c) → ∃ i, 0 < v i ∧ 0 < (A *ᵥ v) i := by
  intro n
  induction n with
  | zero =>
    intro v hcard _ hv0 _
    exfalso; apply hv0
    have : supp v = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    funext i
    by_contra h
    have : i ∈ supp v := mem_supp.mpr h
    simp_all
  | succ n ih =>
    intro v hcard hv hv0 hS
    by_contra hcon
    push Not at hcon
    have hDne : (supp v).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hv0; funext i; by_contra h
      have : i ∈ supp v := mem_supp.mpr h
      simp_all
    obtain ⟨u, hupos, huzero, hAu⟩ := hS (supp v) (Finset.Subset.refl _) hDne
    set s := (supp v).inf' hDne (fun i => v i / u i) with hs
    obtain ⟨i₀, hi₀D, hi₀⟩ := Finset.exists_mem_eq_inf' hDne (fun i => v i / u i)
    have hvpos : ∀ i ∈ supp v, 0 < v i := fun i hi =>
      lt_of_le_of_ne (hv i) (Ne.symm (mem_supp.mp hi))
    have hspos : 0 < s := by
      rw [hs, Finset.lt_inf'_iff]
      intro i hi; exact div_pos (hvpos i hi) (hupos i hi)
    set v' : ι → ℝ := v - s • u with hv'
    have hv'nn : ∀ i, 0 ≤ v' i := by
      intro i
      simp only [hv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ supp v
      · have h1 : s ≤ v i / u i := Finset.inf'_le _ hi
        rw [le_div_iff₀ (hupos i hi)] at h1
        linarith
      · rw [huzero i hi]
        have : v i = 0 := by simpa [mem_supp] using hi
        simp [this]
    have hv'i₀ : v' i₀ = 0 := by
      simp only [hv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hs] at hi₀
      rw [hi₀, div_mul_cancel₀ _ (hupos i₀ hi₀D).ne']
      ring
    have hsub : supp v' ⊆ (supp v).erase i₀ := by
      intro i hi
      rw [mem_supp] at hi
      rw [Finset.mem_erase]
      refine ⟨fun h => hi (h ▸ hv'i₀), ?_⟩
      rw [mem_supp]
      intro hvi
      apply hi
      have : i ∉ supp v := by simp [mem_supp, hvi]
      simp [hv', hvi, huzero i this]
    have hAv' : ∀ i, (A *ᵥ v') i = (A *ᵥ v) i - s * (A *ᵥ u) i := by
      intro i
      simp [hv', Matrix.mulVec_sub, Matrix.mulVec_smul]
    by_cases hv'0 : v' = 0
    · have hi := hcon i₀ (hvpos i₀ hi₀D)
      have := congrFun hv'0 i₀
      have h2 := hAv' i₀
      rw [hv'0] at h2
      simp only [Matrix.mulVec_zero, Pi.zero_apply] at h2
      have := hAu i₀ hi₀D
      nlinarith
    · have hcard' : (supp v').card ≤ n := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi₀D] at this
        omega
      obtain ⟨i, hi1, hi2⟩ := ih v' hcard' hv'nn hv'0
        (fun c hc hcne => hS c (hc.trans (hsub.trans (Finset.erase_subset _ _))) hcne)
      have hiD : i ∈ supp v := by
        have : i ∈ supp v' := mem_supp.mpr hi1.ne'
        exact Finset.mem_of_mem_erase (hsub this)
      have h3 := hcon i (hvpos i hiD)
      have h4 := hAu i hiD
      rw [hAv'] at hi2
      nlinarith

/-- Strict semimonotonicity from S-ness of all principal blocks inside the support. -/
lemma ssm (A : Matrix ι ι ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
    (hS : ∀ c, c ⊆ supp v → c.Nonempty → SOn A c) : ∃ i, 0 < v i ∧ 0 < (A *ᵥ v) i :=
  ssm_aux A _ v le_rfl hv hv0 hS

end CSSeg



namespace CSSeg

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def At (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ := A0 + t • vecMulVec d w

lemma At_mulVec (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (t : ℝ) (v : ι → ℝ) (i : ι) :
    (At A0 d w t *ᵥ v) i = (A0 *ᵥ v) i + t * (d i * (w ⬝ᵥ v)) := by
  simp [At, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, mul_comm]

lemma At_vecMul (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (t : ℝ) (z : ι → ℝ) (j : ι) :
    (z ᵥ* At A0 d w t) j = (z ᵥ* A0) j + t * ((z ⬝ᵥ d) * w j) := by
  simp [At, Matrix.vecMul_add, Matrix.vecMul_smul, vecMul_vecMulVec]

lemma At_mulVec_sub (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (s t : ℝ) (v : ι → ℝ) (i : ι) :
    (At A0 d w s *ᵥ v) i = (At A0 d w t *ᵥ v) i + (s - t) * (d i * (w ⬝ᵥ v)) := by
  rw [At_mulVec, At_mulVec]; ring

lemma At_vecMul_sub (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (s t : ℝ) (z : ι → ℝ) (j : ι) :
    (z ᵥ* At A0 d w s) j = (z ᵥ* At A0 d w t) j + (s - t) * ((z ⬝ᵥ d) * w j) := by
  rw [At_vecMul, At_vecMul]; ring

lemma isOpen_S (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) :
    IsOpen {t : ℝ | IsSMatrix (At A0 d w t)} := by
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨u, hu, hAu⟩
  have : ∀ᶠ s in nhds t, ∀ i, 0 < (At A0 d w s *ᵥ u) i := by
    rw [Filter.eventually_all]
    intro i
    simp_rw [At_mulVec]
    have hc : Continuous fun s : ℝ => (A0 *ᵥ u) i + s * (d i * (w ⬝ᵥ u)) := by fun_prop
    have h := hAu i
    rw [At_mulVec] at h
    exact (continuous_const.continuousAt).eventually_lt hc.continuousAt h
  filter_upwards [this] with s hs
  exact ⟨u, hu, hs⟩

/-- Ville certificate for a non-S matrix. -/
lemma cert_of_not_S (A : Matrix ι ι ℝ) (h : ¬ IsSMatrix A) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ ∀ j, (z ᵥ* A) j ≤ 0 := by
  rcases ville_alternative (-Aᵀ) with ⟨y, hy, hyA⟩ | ⟨z, hz, hz0, hzA⟩
  · exfalso; apply h
    refine ⟨y, hy, fun i => ?_⟩
    have := hyA i
    rw [Matrix.vecMul_neg, Matrix.vecMul_transpose] at this
    simpa using this
  · refine ⟨z, hz, hz0, fun j => ?_⟩
    have := hzA j
    rw [Matrix.neg_mulVec, Matrix.mulVec_transpose] at this
    simpa using this

lemma S_iff_SOn_univ (A : Matrix ι ι ℝ) : IsSMatrix A ↔ SOn A Finset.univ := by
  constructor
  · rintro ⟨u, hu, hAu⟩; exact ⟨u, fun i _ => hu i, fun i hi => absurd (Finset.mem_univ i) hi,
      fun i _ => hAu i⟩
  · rintro ⟨u, hu, _, hAu⟩; exact ⟨u, fun i => hu i (Finset.mem_univ i),
      fun i => hAu i (Finset.mem_univ i)⟩

/-- A Ville certificate of a matrix all of whose proper principal blocks are S is positive. -/
lemma cert_pos (A : Matrix ι ι ℝ)
    (hprop : ∀ c : Finset ι, c.Nonempty → c ≠ Finset.univ → SOn A c)
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hz0 : z ≠ 0) (hzA : ∀ j, (z ᵥ* A) j ≤ 0) :
    ∀ i, 0 < z i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  have hzi₀ : z i₀ = 0 := le_antisymm hi₀ (hz i₀)
  have hcne : (supp z).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hz0; funext i; by_contra h
    have : i ∈ supp z := mem_supp.mpr h
    simp_all
  have hcu : supp z ≠ Finset.univ := by
    intro h
    have : i₀ ∈ supp z := h ▸ Finset.mem_univ i₀
    exact (mem_supp.mp this) hzi₀
  obtain ⟨u, hupos, huzero, hAu⟩ := hprop _ hcne hcu
  have h1 : (z ᵥ* A) ⬝ᵥ u ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j ∈ supp z
    · exact mul_nonpos_of_nonpos_of_nonneg (hzA j) (hupos j hj).le
    · rw [huzero j hj, mul_zero]
  have h2 : 0 < z ⬝ᵥ (A *ᵥ u) := by
    obtain ⟨i, hi⟩ := hcne
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : j ∈ supp z
      · exact mul_nonneg (hz j) (hAu j hj).le
      · have : z j = 0 := by simpa [mem_supp] using hj
        simp [this]
    · refine ⟨i, Finset.mem_univ _, mul_pos ?_ (hAu i hi)⟩
      exact lt_of_le_of_ne (hz i) (Ne.symm (mem_supp.mp hi))
  rw [Matrix.dotProduct_mulVec] at h2
  linarith

end CSSeg



namespace CSSeg

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma dot_At_sub (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (s t : ℝ) (y u : ι → ℝ) :
    y ⬝ᵥ (At A0 d w s *ᵥ u) = y ⬝ᵥ (At A0 d w t *ᵥ u) + (s - t) * ((y ⬝ᵥ d) * (w ⬝ᵥ u)) := by
  have : At A0 d w s *ᵥ u = At A0 d w t *ᵥ u + ((s - t) * (w ⬝ᵥ u)) • d := by
    ext i; rw [At_mulVec_sub A0 d w s t]; simp; ring
  rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

lemma one_sided [Nonempty ι] (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (τ σ : ℝ) (hσ : σ * σ = 1)
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (hzA : ∀ j, (z ᵥ* At A0 d w τ) j ≤ 0)
    (hacc : ∀ ε > 0, ∃ s, 0 < σ * (s - τ) ∧ σ * (s - τ) < ε ∧ IsSMatrix (At A0 d w s)) :
    ∃ v : ι → ℝ, (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧ (∀ i, 0 ≤ (At A0 d w τ *ᵥ v) i) ∧
      0 ≤ σ * (z ⬝ᵥ d) * (w ⬝ᵥ v) := by
  set δ := z ⬝ᵥ d with hδ
  set r : Matrix Unit ι ℝ := Matrix.of fun _ j => σ * δ * w j with hr
  rcases ville_alternative (Matrix.fromRows (At A0 d w τ) r) with ⟨y, hy, hyM⟩ | ⟨v, hv, hv0, hMv⟩
  swap
  · refine ⟨v, hv, hv0, fun i => ?_, ?_⟩
    · have := hMv (Sum.inl i)
      rwa [Matrix.fromRows_mulVec, Sum.elim_inl] at this
    · have := hMv (Sum.inr ())
      rw [Matrix.fromRows_mulVec, Sum.elim_inr] at this
      simp only [mulVec, dotProduct, hr, Matrix.of_apply] at this
      have e : ∑ x, σ * δ * w x * v x = σ * δ * ∑ x, w x * v x := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
      rw [e] at this
      simpa [dotProduct] using this
  exfalso
  set y₁ : ι → ℝ := fun i => y (Sum.inl i) with hy₁
  set y₀ : ℝ := y (Sum.inr ()) with hy₀
  set g : ι → ℝ := fun j => (y₁ ᵥ* At A0 d w τ) j + y₀ * (σ * δ * w j) with hg_def
  have hg : ∀ j, g j < 0 := by
    intro j
    have := hyM j
    rw [Matrix.vecMul_fromRows, Pi.add_apply] at this
    have e : ((y ∘ Sum.inr) ᵥ* r) j = y₀ * (σ * δ * w j) := by
      simp [vecMul, dotProduct, hr, hy₀]
    rw [e] at this
    exact this
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => -(g j)) with hm
  have hmpos : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]; intro j _; linarith [hg j]
  have hgm : ∀ j, g j ≤ -m := by
    intro j
    have : m ≤ -(g j) := Finset.inf'_le _ (Finset.mem_univ j)
    linarith
  set W : ℝ := ∑ j, |w j| with hW
  set Y : ℝ := |y₁ ⬝ᵥ d| with hY
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hY0 : 0 ≤ Y := abs_nonneg _
  set K : ℝ := Y * W + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨s, hs1, hs2, u, hu, hAu⟩ := hacc (m / K) (div_pos hmpos hKpos)
  set U : ℝ := ∑ j, u j with hU
  have hUpos : 0 < U := Finset.sum_pos (fun j _ => hu j) Finset.univ_nonempty
  -- F1
  have F1 : ∑ j, g j * u j ≤ -m * U := by
    rw [hU, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_right (hgm j) (hu j).le
  -- F2
  have F2 : ∑ j, g j * u j = y₁ ⬝ᵥ (At A0 d w τ *ᵥ u) + y₀ * (σ * δ * (w ⬝ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec]
    simp only [hg_def, add_mul, Finset.sum_add_distrib, dotProduct]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have F3 : 0 ≤ y₁ ⬝ᵥ (At A0 d w s *ᵥ u) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hy (Sum.inl i)).le (hAu i).le
  have F4 : y₁ ⬝ᵥ (At A0 d w s *ᵥ u) =
      y₁ ⬝ᵥ (At A0 d w τ *ᵥ u) + (s - τ) * ((y₁ ⬝ᵥ d) * (w ⬝ᵥ u)) := dot_At_sub A0 d w s τ y₁ u
  have F5 : 0 ≤ z ⬝ᵥ (At A0 d w s *ᵥ u) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hz i) (hAu i).le
  have F6 : z ⬝ᵥ (At A0 d w s *ᵥ u) =
      z ⬝ᵥ (At A0 d w τ *ᵥ u) + (s - τ) * (δ * (w ⬝ᵥ u)) := dot_At_sub A0 d w s τ z u
  have F7 : z ⬝ᵥ (At A0 d w τ *ᵥ u) ≤ 0 := by
    rw [Matrix.dotProduct_mulVec]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hzA j) (hu j).le
  have F8 : 0 ≤ σ * δ * (w ⬝ᵥ u) := by
    have h1 : 0 ≤ (s - τ) * (δ * (w ⬝ᵥ u)) := by linarith
    have h2 : (s - τ) * (δ * (w ⬝ᵥ u)) = (σ * (s - τ)) * (σ * δ * (w ⬝ᵥ u)) := by
      have : (σ * (s - τ)) * (σ * δ * (w ⬝ᵥ u)) = (σ * σ) * ((s - τ) * (δ * (w ⬝ᵥ u))) := by ring
      rw [this, hσ, one_mul]
    rw [h2] at h1
    by_contra hneg
    push Not at hneg
    nlinarith
  have F9 : |w ⬝ᵥ u| ≤ W * U := by
    calc |w ⬝ᵥ u| ≤ ∑ j, |w j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |w j| * u j := by
          apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_of_pos (hu j)]
      _ ≤ ∑ j, |w j| * U := by
          apply Finset.sum_le_sum; intro j _
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact Finset.single_le_sum (fun i _ => (hu i).le) (Finset.mem_univ j)
      _ = W * U := by rw [hW, Finset.sum_mul]
  have hσabs : |s - τ| = σ * (s - τ) := by
    have : |σ| = 1 := by
      have h := abs_mul_abs_self σ
      rw [hσ] at h
      nlinarith [abs_nonneg σ]
    rw [← abs_of_pos hs1, abs_mul, this, one_mul]
  have F10 : -((s - τ) * ((y₁ ⬝ᵥ d) * (w ⬝ᵥ u))) ≥ -(σ * (s - τ) * Y * (W * U)) := by
    have e : |(s - τ) * ((y₁ ⬝ᵥ d) * (w ⬝ᵥ u))| = σ * (s - τ) * (Y * |w ⬝ᵥ u|) := by
      rw [abs_mul, abs_mul, hσabs]
    have : |(s - τ) * ((y₁ ⬝ᵥ d) * (w ⬝ᵥ u))| ≤ σ * (s - τ) * Y * (W * U) := by
      rw [e, mul_assoc (σ * (s - τ)) Y]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F9 hY0) hs1.le
    linarith [le_abs_self ((s - τ) * ((y₁ ⬝ᵥ d) * (w ⬝ᵥ u)))]
  have F11 : y₀ * (σ * δ * (w ⬝ᵥ u)) ≥ 0 := mul_nonneg (hy (Sum.inr ())).le F8
  -- combine: m * U ≤ σ(s-τ) * Y * W * U
  have key : m * U ≤ σ * (s - τ) * Y * (W * U) := by linarith
  have key2 : m ≤ σ * (s - τ) * Y * W := by
    have : m * U ≤ (σ * (s - τ) * Y * W) * U := by linarith
    exact le_of_mul_le_mul_right this hUpos
  have key3 : σ * (s - τ) * (Y * W) < m := by
    have h1 : σ * (s - τ) * (Y * W) ≤ m / K * (Y * W) :=
      mul_le_mul_of_nonneg_right hs2.le (by positivity)
    have h2 : m / K * (Y * W) < m / K * K := by
      apply mul_lt_mul_of_pos_left _ (div_pos hmpos hKpos); rw [hK]; linarith
    rw [div_mul_cancel₀ _ hKpos.ne'] at h2
    linarith
  nlinarith

end CSSeg



namespace CSSeg

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mulVec_eq_zero_of (A : Matrix ι ι ℝ) (z : ι → ℝ) (hzpos : ∀ i, 0 < z i)
    (hzA : ∀ j, (z ᵥ* A) j ≤ 0) (v : ι → ℝ) (hv : ∀ j, 0 ≤ v j) (hAv : ∀ i, 0 ≤ (A *ᵥ v) i) :
    ∀ i, (A *ᵥ v) i = 0 := by
  have h1 : z ⬝ᵥ (A *ᵥ v) ≤ 0 := by
    rw [Matrix.dotProduct_mulVec]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hzA j) (hv j)
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ z i * (A *ᵥ v) i := fun i _ => mul_nonneg (hzpos i).le (hAv i)
  have h3 : z ⬝ᵥ (A *ᵥ v) = 0 := le_antisymm h1 (Finset.sum_nonneg h2)
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).mp h3 i (Finset.mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (hzpos i).ne'
  · exact h

lemma vecMul_eq_zero_of (A : Matrix ι ι ℝ) (z : ι → ℝ) (hzA : ∀ j, (z ᵥ* A) j ≤ 0)
    (v : ι → ℝ) (hvpos : ∀ j, 0 < v j) (hAv : ∀ i, (A *ᵥ v) i = 0) :
    ∀ j, (z ᵥ* A) j = 0 := by
  have h1 : (z ᵥ* A) ⬝ᵥ v = 0 := by
    rw [← Matrix.dotProduct_mulVec]; simp [dotProduct, hAv]
  have h2 : ∀ j ∈ Finset.univ, 0 ≤ -((z ᵥ* A) j * v j) := fun j _ => by
    have := mul_nonpos_of_nonpos_of_nonneg (hzA j) (hvpos j).le; linarith
  have h3 : ∑ j, -((z ᵥ* A) j * v j) = 0 := by
    rw [Finset.sum_neg_distrib]; simp only [dotProduct] at h1; rw [h1]; simp
  intro j
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).mp h3 j (Finset.mem_univ j)
  rcases mul_eq_zero.mp (neg_eq_zero.mp this) with h | h
  · exact h
  · exact absurd h (hvpos j).ne'

theorem core (A0 : Matrix ι ι ℝ) (d w : ι → ℝ)
    (hprop : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ c : Finset ι, c.Nonempty → c ≠ Finset.univ →
      SOn (At A0 d w t) c)
    (h0 : IsSMatrix (At A0 d w 0)) (h1 : IsSMatrix (At A0 d w 1)) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsSMatrix (At A0 d w t) := by
  intro t₀ ht0 ht1
  by_contra hbad
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hbad ⟨fun _ => 1, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have kill : ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) → v ≠ 0 → (∀ i, (At A0 d w 0 *ᵥ v) i = 0) → False := by
    intro v hv hv0 hAv
    obtain ⟨i, _, hi2⟩ := ssm (At A0 d w 0) v hv hv0 (fun c _ hc => by
      by_cases hcu : c = Finset.univ
      · rw [hcu]; exact (S_iff_SOn_univ _).mp h0
      · exact hprop 0 le_rfl zero_le_one c hc hcu)
    rw [hAv i] at hi2; exact lt_irrefl _ hi2
  have ssm_t : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ v : ι → ℝ, (∀ j, 0 ≤ v j) → v ≠ 0 → (∃ j, v j = 0) →
      ∃ i, 0 < v i ∧ 0 < (At A0 d w t *ᵥ v) i := by
    rintro t h0t h1t v hv hv0 ⟨j, hj⟩
    apply ssm _ v hv hv0
    intro c hc hcne
    apply hprop t h0t h1t c hcne
    intro hcu
    have := hc (hcu ▸ Finset.mem_univ j)
    exact (mem_supp.mp this) hj
  set T := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ¬ IsSMatrix (At A0 d w t)} with hT
  have hTclosed : IsClosed T := by
    have : T = Set.Icc 0 1 ∩ {t | IsSMatrix (At A0 d w t)}ᶜ := by
      ext t; simp [hT, and_assoc]
    rw [this]; exact isClosed_Icc.inter (isOpen_S A0 d w).isClosed_compl
  have hTne : T.Nonempty := ⟨t₀, ht0, ht1, hbad⟩
  have hTbdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
  set τ := sInf T with hτdef
  have hτT : τ ∈ T := hTclosed.csInf_mem hTne hTbdd
  obtain ⟨hτ0, hτ1, hτbad⟩ := hτT
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hτbad; rw [← h]; exact h0
  have hleft : ∀ s, 0 ≤ s → s < τ → IsSMatrix (At A0 d w s) := by
    intro s hs0 hsτ
    by_contra hs
    have : τ ≤ s := csInf_le hTbdd ⟨hs0, by linarith, hs⟩
    linarith
  obtain ⟨z, hz, hz0, hzA⟩ := cert_of_not_S _ hτbad
  have hzpos := cert_pos _ (hprop τ hτ0 hτ1) z hz hz0 hzA
  obtain ⟨v, hv, hv0, hAv, hsign⟩ := one_sided A0 d w τ (-1) (by norm_num) z hz hzA (by
    intro ε hε
    have hm := lt_min hε hτpos
    refine ⟨τ - min ε τ / 2, by linarith, by linarith [min_le_left ε τ], ?_⟩
    apply hleft
    · linarith [min_le_right ε τ]
    · linarith)
  have hAv0 := mulVec_eq_zero_of _ z hzpos hzA v hv hAv
  have hvpos : ∀ j, 0 < v j := by
    by_contra h
    push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨i, _, hi2⟩ := ssm_t τ hτ0 hτ1 v hv hv0 ⟨j, le_antisymm hj (hv j)⟩
    rw [hAv0 i] at hi2; exact lt_irrefl _ hi2
  have hzA0 := vecMul_eq_zero_of _ z hzA v hvpos hAv0
  set δ := z ⬝ᵥ d with hδdef
  set c := w ⬝ᵥ v with hcdef
  have hδ : δ ≠ 0 := by
    intro hδ0
    obtain ⟨u, hu, hAu⟩ := h1
    have e : ∀ j, (z ᵥ* At A0 d w 1) j = 0 := by
      intro j; rw [At_vecMul_sub A0 d w 1 τ, hzA0 j, ← hδdef, hδ0]; ring
    have e2 : z ⬝ᵥ (At A0 d w 1 *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec]; simp [dotProduct, e]
    have : 0 < z ⬝ᵥ (At A0 d w 1 *ᵥ u) :=
      Finset.sum_pos (fun i _ => mul_pos (hzpos i) (hAu i)) Finset.univ_nonempty
    linarith
  have hc : c ≠ 0 := by
    intro hc0
    apply kill v hv hv0
    intro i; rw [At_mulVec_sub A0 d w 0 τ, hAv0 i, ← hcdef, hc0]; ring
  have hδc : δ * c < 0 := by
    have : δ * c ≤ 0 := by linarith
    exact lt_of_le_of_ne this (mul_ne_zero hδ hc)
  set G := {s : ℝ | τ ≤ s ∧ s ≤ 1 ∧ IsSMatrix (At A0 d w s)} with hG
  have hGne : G.Nonempty := ⟨1, hτ1, le_rfl, h1⟩
  have hGbdd : BddBelow G := ⟨τ, fun s hs => hs.1⟩
  set τ' := sInf G with hτ'def
  have hττ' : τ ≤ τ' := le_csInf hGne (fun s hs => hs.1)
  have hτ'1 : τ' ≤ 1 := csInf_le hGbdd ⟨hτ1, le_rfl, h1⟩
  have hτ'bad : ¬ IsSMatrix (At A0 d w τ') := by
    intro hS
    rcases hττ'.lt_or_eq with hlt | heq
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_S A0 d w) τ' hS
      have hm := lt_min hε (sub_pos.mpr hlt)
      have hsG : τ' - min ε (τ' - τ) / 2 ∈ G := by
        refine ⟨by linarith [min_le_right ε (τ' - τ)], by linarith, hball ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left ε (τ' - τ)]
      have := csInf_le hGbdd hsG
      linarith
    · exact hτbad (heq ▸ hS)
  have hacc' : ∀ ε > 0, ∃ s, 0 < 1 * (s - τ') ∧ 1 * (s - τ') < ε ∧ IsSMatrix (At A0 d w s) := by
    intro ε hε
    obtain ⟨s, hsG, hs⟩ := exists_lt_of_csInf_lt hGne (show τ' < τ' + ε by linarith)
    have hle : τ' ≤ s := csInf_le hGbdd hsG
    have hne' : s ≠ τ' := fun h => hτ'bad (h ▸ hsG.2.2)
    have := lt_of_le_of_ne hle (Ne.symm hne')
    exact ⟨s, by linarith, by linarith, hsG.2.2⟩
  rcases hττ'.lt_or_eq with hlt | heq
  · obtain ⟨z', hz', hz'0, hz'A⟩ := cert_of_not_S _ hτ'bad
    have hz'pos := cert_pos _ (hprop τ' (by linarith) hτ'1) z' hz' hz'0 hz'A
    obtain ⟨v', hv', hv'0, hAv', -⟩ := one_sided A0 d w τ' 1 (by norm_num) z' hz' hz'A hacc'
    have hAv'0 := mulVec_eq_zero_of _ z' hz'pos hz'A v' hv' hAv'
    have e1 : z ⬝ᵥ (At A0 d w τ' *ᵥ v') = 0 := by simp [dotProduct, hAv'0]
    have e3 : z ⬝ᵥ (At A0 d w τ *ᵥ v') = 0 := by
      rw [Matrix.dotProduct_mulVec]; simp [dotProduct, hzA0]
    have e2 := dot_At_sub A0 d w τ' τ z v'
    rw [e1, e3, ← hδdef] at e2
    have hc' : w ⬝ᵥ v' = 0 := by
      have h' : (τ' - τ) * (δ * (w ⬝ᵥ v')) = 0 := by linarith
      rcases mul_eq_zero.mp h' with h | h
      · exact absurd h (sub_pos.mpr hlt).ne'
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hδ
        · exact h
    apply kill v' hv' hv'0
    intro i; rw [At_mulVec_sub A0 d w 0 τ', hAv'0 i, hc']; ring
  · obtain ⟨v', hv', hv'0, hAv', hsign'⟩ :=
      one_sided A0 d w τ 1 (by norm_num) z hz hzA (by rw [heq]; exact hacc')
    have hAv'0 := mulVec_eq_zero_of _ z hzpos hzA v' hv' hAv'
    set c' := w ⬝ᵥ v' with hc'def
    by_cases hc'0 : c' = 0
    · apply kill v' hv' hv'0
      intro i; rw [At_mulVec_sub A0 d w 0 τ, hAv'0 i, ← hc'def, hc'0]; ring
    · have hδc' : 0 < δ * c' :=
        lt_of_le_of_ne (by linarith) (Ne.symm (mul_ne_zero hδ hc'0))
      have hcc' : c * c' < 0 := by
        have : (δ * c) * (δ * c') < 0 := mul_neg_of_neg_of_pos hδc hδc'
        have hδ2 : 0 < δ * δ := mul_self_pos.mpr hδ
        nlinarith
      set x : ι → ℝ := |c'| • v + |c| • v' with hx
      have hxj : ∀ j, x j = |c'| * v j + |c| * v' j := fun j => by simp [hx]
      have hxnn : ∀ j, 0 ≤ x j := fun j => by
        rw [hxj]; exact add_nonneg (mul_nonneg (abs_nonneg _) (hv j)) (mul_nonneg (abs_nonneg _) (hv' j))
      have hx0 : x ≠ 0 := by
        intro h
        obtain ⟨j⟩ := hne
        have h' := congrFun h j
        rw [hxj] at h'
        have : 0 < |c'| * v j := mul_pos (abs_pos.mpr hc'0) (hvpos j)
        have : 0 ≤ |c| * v' j := mul_nonneg (abs_nonneg _) (hv' j)
        simp at h'; linarith
      have hwx : w ⬝ᵥ x = 0 := by
        rw [hx, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          ← hcdef, ← hc'def]
        rcases lt_or_gt_of_ne hc with h | h
        · have : 0 < c' := by nlinarith
          rw [abs_of_neg h, abs_of_pos this]; ring
        · have : c' < 0 := by nlinarith
          rw [abs_of_pos h, abs_of_neg this]; ring
      have hAx : ∀ i, (At A0 d w τ *ᵥ x) i = 0 := by
        intro i
        simp [hx, Matrix.mulVec_add, Matrix.mulVec_smul, hAv0 i, hAv'0 i]
      apply kill x hxnn hx0
      intro i; rw [At_mulVec_sub A0 d w 0 τ, hAx i, hwx]; ring

end CSSeg



namespace CSSeg

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sum_subtype_of_zero (b : Finset ι) (f : ι → ℝ) (hf : ∀ j, j ∉ b → f j = 0) :
    ∑ j : b, f j.val = ∑ j, f j := by
  rw [Finset.sum_coe_sort b f]
  exact Finset.sum_subset (Finset.subset_univ b) (fun j _ hj => hf j hj)

lemma S_sub_iff (M : Matrix ι ι ℝ) (b : Finset ι) :
    IsSMatrix (M.submatrix (Subtype.val : b → ι) Subtype.val) ↔ SOn M b := by
  constructor
  · rintro ⟨u', hu', hMu'⟩
    set u : ι → ℝ := fun i => if h : i ∈ b then u' ⟨i, h⟩ else 0 with hu
    have hsum : ∀ i, (M *ᵥ u) i = ∑ j : b, M i j.val * u' j := by
      intro i
      simp only [mulVec, dotProduct]
      rw [← sum_subtype_of_zero b (fun j => M i j * u j) (fun j hj => by simp [hu, hj])]
      apply Finset.sum_congr rfl; intro j _; simp [hu, j.2]
    refine ⟨u, fun i hi => by simp [hu, hi, hu'], fun i hi => by simp [hu, hi], fun i hi => ?_⟩
    rw [hsum]
    have := hMu' ⟨i, hi⟩
    simpa [mulVec, dotProduct] using this
  · rintro ⟨u, hupos, huzero, hMu⟩
    refine ⟨fun j => u j.val, fun j => hupos j.val j.2, fun i => ?_⟩
    have := hMu i.val i.2
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [sum_subtype_of_zero b (fun j => M i.val j * u j) (fun j hj => by simp [huzero j hj])]
    simpa [mulVec, dotProduct] using this

lemma SOn_sub_of (M : Matrix ι ι ℝ) (b : Finset ι) (c : Finset b)
    (h : SOn M (c.map (Function.Embedding.subtype (· ∈ b)))) :
    SOn (M.submatrix (Subtype.val : b → ι) Subtype.val) c := by
  obtain ⟨u, hupos, huzero, hMu⟩ := h
  have hmem : ∀ x : b, x.val ∈ c.map (Function.Embedding.subtype (· ∈ b)) ↔ x ∈ c := by
    intro x
    exact Finset.mem_map' (Function.Embedding.subtype (· ∈ b))
  have hzero_b : ∀ j, j ∉ b → u j = 0 := by
    intro j hj
    apply huzero
    intro hm
    rw [Finset.mem_map] at hm
    obtain ⟨x, _, hx⟩ := hm
    exact hj (hx ▸ x.2)
  refine ⟨fun j => u j.val, fun i hi => hupos _ ((hmem i).mpr hi),
    fun i hi => huzero _ (fun h => hi ((hmem i).mp h)), fun i hi => ?_⟩
  have := hMu i.val ((hmem i).mpr hi)
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [sum_subtype_of_zero b (fun j => M i.val j * u j) (fun j hj => by simp [hzero_b j hj])]
  simpa [mulVec, dotProduct] using this

lemma At_submatrix (A0 : Matrix ι ι ℝ) (d w : ι → ℝ) (t : ℝ) (b : Finset ι) :
    (At A0 d w t).submatrix (Subtype.val : b → ι) Subtype.val =
      At (A0.submatrix (Subtype.val : b → ι) Subtype.val) (fun i => d i.val) (fun i => w i.val) t := by
  ext i j; simp [At, vecMulVec]

theorem segment_all (A0 : Matrix ι ι ℝ) (d w : ι → ℝ)
    (h0 : ∀ b : Finset ι, b.Nonempty → SOn A0 b)
    (h1 : ∀ b : Finset ι, b.Nonempty → SOn (A0 + vecMulVec d w) b) :
    ∀ b : Finset ι, b.Nonempty → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → SOn (At A0 d w t) b := by
  intro b
  induction b using Finset.strongInduction with
  | H b ih =>
    intro hb t ht0 ht1
    rw [← S_sub_iff, At_submatrix]
    apply core
    · intro s hs0 hs1 c hc hcu
      rw [← At_submatrix]
      apply SOn_sub_of
      have hsub : c.map (Function.Embedding.subtype (· ∈ b)) ⊂ b := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro x hx
          rw [Finset.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact y.2
        · intro heq
          apply hcu
          ext x
          simp only [Finset.mem_univ, iff_true]
          have : x.val ∈ c.map (Function.Embedding.subtype (· ∈ b)) := by rw [heq]; exact x.2
          exact (Finset.mem_map' (Function.Embedding.subtype (· ∈ b))).mp this
      exact ih _ hsub (hc.map) s hs0 hs1
    · rw [← At_submatrix, S_sub_iff]
      have : At A0 d w 0 = A0 := by simp [At]
      rw [this]; exact h0 b hb
    · rw [← At_submatrix, S_sub_iff]
      have : At A0 d w 1 = A0 + vecMulVec d w := by simp [At]
      rw [this]; exact h1 b hb
    · exact ht0
    · exact ht1

end CSSeg

open CSSeg in
theorem solution {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) (d w : Fin J → ℝ)
    (hA0 : IsCompletelyS A) (hA1 : IsCompletelyS (A + vecMulVec d w)) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsCompletelyS (A + t • vecMulVec d w) := by
  intro b hb
  rw [S_sub_iff]
  exact segment_all A d w (fun b hb => (S_sub_iff _ _).mp (hA0 b hb))
    (fun b hb => (S_sub_iff _ _).mp (hA1 b hb)) b hb t ht0 ht1
