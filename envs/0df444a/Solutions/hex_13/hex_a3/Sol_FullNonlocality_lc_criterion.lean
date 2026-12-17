-- Prove2me | solution 1 for FullNonlocality.lc_criterion
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:16:02.869014+00:00
-- url     : https://prove2.me/submissions/5eeb72f9-ca08-4972-91b7-08d64f9126f8

import Mathlib
import Definitions.hex_4b.hex_86.Def_FullNonlocality_LocalContent

set_option autoImplicit false

open BellDetEff.TwoParty

open FullNonlocality
namespace LCAux

variable {n n' mA mB : ℕ}

lemma det_nonneg (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (a : Fin mA) (b : Fin mB)
    (x : Fin n) (y : Fin n') : 0 ≤ deterministic α β a b x y := by
  unfold deterministic; split_ifs <;> norm_num

lemma det_self (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (x : Fin n) (y : Fin n') :
    deterministic α β (α x) (β y) x y = 1 := by
  simp [deterministic]

lemma det_sum (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (x : Fin n) (y : Fin n') :
    ∑ a, ∑ b, deterministic α β a b x y = 1 := by
  rw [Finset.sum_eq_single (α x)]
  · rw [Finset.sum_eq_single (β y)]
    · exact det_self α β x y
    · intro b _ hb
      simp [deterministic, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [deterministic, Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The point-mass weights on the strategy `(α, β)`. -/
noncomputable def pointW (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ :=
  fun α' β' => if α' = α ∧ β' = β then 1 else 0

lemma pointW_weights (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    IsStrategyWeights (pointW α β) := by
  refine ⟨fun α' β' => by unfold pointW; split_ifs <;> norm_num, ?_⟩
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp [pointW]
    · intro b _ hb; simp [pointW, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [pointW, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma localMix_pointW (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    localMix (pointW α β) = deterministic α β := by
  funext a b x y
  unfold localMix
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp [pointW]
    · intro b' _ hb; simp [pointW, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha
    apply Finset.sum_eq_zero
    intro b' _
    simp [pointW, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isLocal_det (α : Fin n → Fin mA) (β : Fin n' → Fin mB) :
    IsLocal (deterministic α β : Fin mA → Fin mB → Fin n → Fin n' → ℝ) :=
  ⟨pointW α β, pointW_weights α β, (localMix_pointW α β).symm⟩

lemma term_le_localMix (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
    (hw : IsStrategyWeights w) (α : Fin n → Fin mA) (β : Fin n' → Fin mB)
    (a : Fin mA) (b : Fin mB) (x : Fin n) (y : Fin n') :
    w α β * deterministic α β a b x y ≤ localMix w a b x y := by
  unfold localMix
  have hnn : ∀ α' β', 0 ≤ w α' β' * deterministic α' β' a b x y :=
    fun α' β' => mul_nonneg (hw.1 α' β') (det_nonneg α' β' a b x y)
  calc w α β * deterministic α β a b x y
      ≤ ∑ β', w α β' * deterministic α β' a b x y :=
        Finset.single_le_sum (f := fun β' => w α β' * deterministic α β' a b x y)
          (fun β' _ => hnn α β') (Finset.mem_univ β)
    _ ≤ ∑ α', ∑ β', w α' β' * deterministic α' β' a b x y :=
        Finset.single_le_sum (f := fun α' => ∑ β', w α' β' * deterministic α' β' a b x y)
          (fun α' _ => Finset.sum_nonneg (fun β' _ => hnn α' β')) (Finset.mem_univ α)

lemma localMix_nonneg (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
    (hw : IsStrategyWeights w) (a : Fin mA) (b : Fin mB) (x : Fin n) (y : Fin n') :
    0 ≤ localMix w a b x y := by
  unfold localMix
  exact Finset.sum_nonneg (fun α' _ => Finset.sum_nonneg (fun β' _ =>
    mul_nonneg (hw.1 α' β') (det_nonneg α' β' a b x y)))

/-- Part (i). -/
lemma part1 (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (q : ℝ)
    (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
    (pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hw : IsStrategyWeights w) (hNL : IsBehaviour pNL)
    (hdec : ∀ a b x y, p a b x y = q * localMix w a b x y + (1 - q) * pNL a b x y)
    (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (hpos : 0 < q * w α β)
    (a : Fin mA) (b : Fin mB) (x : Fin n) (y : Fin n') (hp : p a b x y = 0) :
    deterministic α β a b x y = 0 := by
  have hD := det_nonneg α β a b x y
  have ht := term_le_localMix w hw α β a b x y
  have hNLnn := hNL.1 a b x y
  have hdec' := hdec a b x y
  rw [hp] at hdec'
  have h1 : 0 ≤ (1 - q) * pNL a b x y := mul_nonneg (by linarith) hNLnn
  have h2 : q * localMix w a b x y ≤ 0 := by linarith
  have h3 : (q * w α β) * deterministic α β a b x y ≤ 0 := by
    have := mul_le_mul_of_nonneg_left ht hq0
    nlinarith
  have h4 : deterministic α β a b x y ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hpos hcon
    linarith
  linarith

/-- Part (iii). -/
lemma part3 (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) (hp : IsBehaviour p)
    (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hle : ∀ x y, q ≤ p (α x) (β y) x y) : q ≤ localContent p := by
  have hbdd : BddAbove (LocalWeights p) := ⟨1, fun r hr => hr.2.1⟩
  apply le_csSup hbdd
  set r : Fin mA → Fin mB → Fin n → Fin n' → ℝ :=
    fun a b x y => p a b x y - q * deterministic α β a b x y with hr
  have hrnn : ∀ a b x y, 0 ≤ r a b x y := by
    intro a b x y
    simp only [hr]
    by_cases h : α x = a ∧ β y = b
    · obtain ⟨rfl, rfl⟩ := h
      rw [det_self]; linarith [hle x y]
    · have : deterministic α β a b x y = 0 := by simp [deterministic, h]
      rw [this]; linarith [hp.1 a b x y]
  have hrsum : ∀ x y, ∑ a, ∑ b, r a b x y = 1 - q := by
    intro x y
    simp only [hr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp.2 x y, det_sum]
    ring
  by_cases hq : q < 1
  · refine ⟨hq0.le, hq1, deterministic α β, fun a b x y => r a b x y / (1 - q),
      isLocal_det α β, ⟨?_, ?_⟩, ?_⟩
    · intro a b x y; exact div_nonneg (hrnn a b x y) (by linarith)
    · intro x y
      have hsd : ∑ a, ∑ b, r a b x y / (1 - q) = (∑ a, ∑ b, r a b x y) / (1 - q) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_div]
      rw [hsd, hrsum x y, div_self (by linarith)]
    · intro a b x y
      have hne : (1 - q) ≠ 0 := by linarith
      simp only [hr]
      field_simp
      ring
  · have hq1' : q = 1 := le_antisymm hq1 (not_lt.mp hq)
    refine ⟨hq0.le, hq1, deterministic α β, p, isLocal_det α β, hp, ?_⟩
    intro a b x y
    have hzero : r a b x y = 0 := by
      have hs := hrsum x y
      rw [hq1', sub_self] at hs
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => Finset.sum_nonneg (fun b _ => hrnn a b x y))).mp hs a (Finset.mem_univ a)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hrnn a b x y)).mp h1 b
        (Finset.mem_univ b)
    simp only [hr] at hzero
    rw [hq1'] at hzero ⊢
    linarith

end LCAux

/-- Local-content criterion (arXiv:2604.26605v1, Sec. II A, Eq. (5), p. 2; App. B, Eqs. (B2)-(B3),
p. 11). For a distribution `p` of a finite Bell scenario:
(i) Eq. (5): if `p = q · ∑_{α,β} w(α, β) D_{α,β} + (1 − q) · pNL` and the strategy `D_{α,β}` has
weight `q · w(α, β) > 0`, then `D_{α,β}` vanishes wherever `p` vanishes;
(ii) a behaviour `p` is fully nonlocal (`LC(p) = 0`) iff every local deterministic strategy
`D_{α,β}` hits a zero of `p`, i.e. `p(α_x, β_y|x, y) = 0` for some `(x, y)`;
(iii) Eqs. (B2)-(B3): if `p(α_x, β_y|x, y) ≥ q > 0` for all `x, y`, then `LC(p) ≥ q`. -/
theorem solution {n n' mA mB : ℕ} (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) :
    (∀ (q : ℝ) (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ)
        (pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ),
        0 ≤ q → q ≤ 1 → IsStrategyWeights w → IsBehaviour pNL →
        (∀ a b x y, p a b x y = q * localMix w a b x y + (1 - q) * pNL a b x y) →
        ∀ α β, 0 < q * w α β →
          ∀ a b x y, p a b x y = 0 → deterministic α β a b x y = 0) ∧
    (IsBehaviour p →
        (localContent p = 0 ↔
          ∀ (α : Fin n → Fin mA) (β : Fin n' → Fin mB), ∃ x y, p (α x) (β y) x y = 0)) ∧
    (IsBehaviour p → ∀ (α : Fin n → Fin mA) (β : Fin n' → Fin mB) (q : ℝ), 0 < q → q ≤ 1 →
        (∀ x y, q ≤ p (α x) (β y) x y) → q ≤ localContent p) := by 
  refine ⟨?_, ?_, ?_⟩
  · intro q w pNL hq0 hq1 hw hNL hdec α β hpos a b x y hp
    exact LCAux.part1 p q w pNL hq0 hq1 hw hNL hdec α β hpos a b x y hp
  · intro hp
    constructor
    · intro hLC α β
      by_contra hcon
      push Not at hcon
      have hpos : ∀ x y, 0 < p (α x) (β y) x y :=
        fun x y => lt_of_le_of_ne (hp.1 _ _ _ _) (Ne.symm (hcon x y))
      obtain ⟨c, hc0, hc1, hcle⟩ :
          ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x y, c ≤ p (α x) (β y) x y := by
        let S : Finset ℝ := insert 1
          (Finset.univ.image (fun xy : Fin n × Fin n' => p (α xy.1) (β xy.2) xy.1 xy.2))
        have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        refine ⟨S.min' hS, ?_, Finset.min'_le S 1 (Finset.mem_insert_self _ _), ?_⟩
        · have hmem := Finset.min'_mem S hS
          rcases Finset.mem_insert.mp hmem with h | h
          · rw [h]; norm_num
          · obtain ⟨xy, _, hxy⟩ := Finset.mem_image.mp h
            rw [← hxy]; exact hpos xy.1 xy.2
        · intro x y
          apply Finset.min'_le
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩
      have := LCAux.part3 p hp α β c hc0 hc1 hcle
      linarith
    · intro hall
      apply le_antisymm
      · apply Real.sSup_nonpos
        intro q hq
        obtain ⟨hq0, hq1, pL, pNL, ⟨w, hw, hpL⟩, hNL, hdec⟩ := hq
        by_contra hcon
        push Not at hcon
        obtain ⟨α, β, hwpos⟩ : ∃ α β, 0 < w α β := by
          by_contra hnone
          push Not at hnone
          have h0 : ∑ α, ∑ β, w α β = 0 := Finset.sum_eq_zero (fun α _ =>
            Finset.sum_eq_zero (fun β _ => le_antisymm (hnone α β) (hw.1 α β)))
          rw [hw.2] at h0; norm_num at h0
        obtain ⟨x, y, hxy⟩ := hall α β
        have hdec' : ∀ a b x y, p a b x y = q * localMix w a b x y + (1 - q) * pNL a b x y := by
          intro a b x y; rw [hdec a b x y, hpL]
        have h := LCAux.part1 p q w pNL hq0 hq1 hw hNL hdec' α β (mul_pos hcon hwpos) _ _ x y hxy
        rw [LCAux.det_self] at h
        norm_num at h
      · apply Real.sSup_nonneg
        intro q hq
        exact hq.1
  · intro hp α β q hq0 hq1 hle
    exact LCAux.part3 p hp α β q hq0 hq1 hle
