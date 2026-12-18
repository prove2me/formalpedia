-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_no_homtervals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:04:28.00548+00:00
-- url     : https://prove2.me/submissions/0eb38183-6b86-4a64-ba24-e1a794e2ff73

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
import Theorems.hex_26.hex_74.Thm_NatInvMeasMWU_claim_5_3_2_unif_abs_cont_y

set_option autoImplicit false

open Real Set Filter Topology
open scoped ENNReal
namespace MisiF
open NatInvMeasMWU

/-- The logistic factor `S(y) = 1/(e^{-ay}+1)`. -/
noncomputable def S (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)

theorem Fconj_eq' (a b y : ℝ) : Fconj a b y = y + b - S a y := rfl

theorem S_pos (a y : ℝ) : 0 < S a y := by unfold S; positivity

theorem S_lt_one (a y : ℝ) : S a y < 1 := by
  unfold S
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-a * y)]

theorem hasDerivAt_S (a y : ℝ) : HasDerivAt (S a) (a * S a y * (1 - S a y)) y := by
  have hE : HasDerivAt (fun y => Real.exp (-a * y) + 1) (Real.exp (-a * y) * (-a)) y := by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa using this.add_const 1
  have hne : Real.exp (-a * y) + 1 ≠ 0 := by positivity
  have h := hE.inv hne
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · simp [S]
  · simp only [S]
    field_simp
    ring

/-- `F' = 1 - a u` with `u = S(1-S)`. -/
noncomputable def D1 (a y : ℝ) : ℝ := 1 - a * (S a y * (1 - S a y))
/-- `F'' = -a² u (1-2S)`. -/
noncomputable def D2 (a y : ℝ) : ℝ := -a ^ 2 * (S a y * (1 - S a y)) * (1 - 2 * S a y)
/-- `F''' = -a³ u (1-6u)`. -/
noncomputable def D3 (a y : ℝ) : ℝ :=
  -a ^ 3 * (S a y * (1 - S a y)) * (1 - 6 * (S a y * (1 - S a y)))

theorem hasDerivAt_F (a b y : ℝ) : HasDerivAt (Fconj a b) (D1 a y) y := by
  have h : HasDerivAt (fun z => z + b - S a z) (1 - a * S a y * (1 - S a y)) y :=
    ((hasDerivAt_id' y).add_const b).sub (hasDerivAt_S a y)
  exact h.congr_deriv (by simp only [D1]; ring)

theorem hasDerivAt_D1 (a y : ℝ) : HasDerivAt (D1 a) (D2 a y) y := by
  have hS := hasDerivAt_S a y
  have h : HasDerivAt (fun z => 1 - a * (S a z * (1 - S a z)))
      (0 - a * (a * S a y * (1 - S a y) * (1 - S a y) + S a y * (0 - a * S a y * (1 - S a y)))) y :=
    (hasDerivAt_const y (1 : ℝ)).sub ((hS.mul ((hasDerivAt_const y (1 : ℝ)).sub hS)).const_mul a)
  exact h.congr_deriv (by simp only [D2]; ring)

theorem hasDerivAt_D2 (a y : ℝ) : HasDerivAt (D2 a) (D3 a y) y := by
  have hS := hasDerivAt_S a y
  have h : HasDerivAt (fun z => -a ^ 2 * (S a z * (1 - S a z)) * (1 - 2 * S a z))
      (-a ^ 2 * (a * S a y * (1 - S a y) * (1 - S a y) + S a y * (0 - a * S a y * (1 - S a y)))
          * (1 - 2 * S a y) + -a ^ 2 * (S a y * (1 - S a y)) * (0 - 2 * (a * S a y * (1 - S a y)))) y :=
    ((hS.mul ((hasDerivAt_const y (1 : ℝ)).sub hS)).const_mul (-a ^ 2)).mul
      ((hasDerivAt_const y (1 : ℝ)).sub (hS.const_mul 2))
  exact h.congr_deriv (by simp only [D3]; ring)

/-! ### Derivatives of the iterates -/

noncomputable def d1 (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => D1 a ((Fconj a b)^[n] x) * d1 a b n x

noncomputable def d2 (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => D2 a ((Fconj a b)^[n] x) * d1 a b n x ^ 2 + D1 a ((Fconj a b)^[n] x) * d2 a b n x

noncomputable def d3 (a b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => D3 a ((Fconj a b)^[n] x) * d1 a b n x ^ 3
      + 3 * D2 a ((Fconj a b)^[n] x) * d1 a b n x * d2 a b n x
      + D1 a ((Fconj a b)^[n] x) * d3 a b n x

theorem hasDerivAt_iter (a b : ℝ) :
    ∀ (n : ℕ) (x : ℝ), HasDerivAt (Fconj a b)^[n] (d1 a b n x) x
  | 0, x => by simpa [d1] using hasDerivAt_id x
  | n + 1, x => by
    rw [Function.iterate_succ']
    exact (hasDerivAt_F a b _).comp x (hasDerivAt_iter a b n x)

theorem hasDerivAt_d1 (a b : ℝ) : ∀ (n : ℕ) (x : ℝ), HasDerivAt (d1 a b n) (d2 a b n x) x
  | 0, x => by
    have h : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    exact h
  | n + 1, x => by
    have h : HasDerivAt (fun z => D1 a ((Fconj a b)^[n] z) * d1 a b n z)
        (D2 a ((Fconj a b)^[n] x) * d1 a b n x * d1 a b n x
          + D1 a ((Fconj a b)^[n] x) * d2 a b n x) x :=
      ((hasDerivAt_D1 a _).comp x (hasDerivAt_iter a b n x)).mul (hasDerivAt_d1 a b n x)
    exact h.congr_deriv (by simp only [d2]; ring)

theorem hasDerivAt_d2 (a b : ℝ) : ∀ (n : ℕ) (x : ℝ), HasDerivAt (d2 a b n) (d3 a b n x) x
  | 0, x => by
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    exact h
  | n + 1, x => by
    have h : HasDerivAt (fun z => D2 a ((Fconj a b)^[n] z) * d1 a b n z ^ 2
          + D1 a ((Fconj a b)^[n] z) * d2 a b n z)
        (D3 a ((Fconj a b)^[n] x) * d1 a b n x * d1 a b n x ^ 2
          + D2 a ((Fconj a b)^[n] x) * (↑2 * d1 a b n x ^ (2 - 1) * d2 a b n x)
          + (D2 a ((Fconj a b)^[n] x) * d1 a b n x * d2 a b n x
          + D1 a ((Fconj a b)^[n] x) * d3 a b n x)) x :=
      (((hasDerivAt_D2 a _).comp x (hasDerivAt_iter a b n x)).mul
        ((hasDerivAt_d1 a b n x).pow 2)).add
      (((hasDerivAt_D1 a _).comp x (hasDerivAt_iter a b n x)).mul (hasDerivAt_d2 a b n x))
    exact h.congr_deriv (by simp only [d3]; push_cast; ring)

/-! ### Schwarzian derivative -/

noncomputable def SchF (a y : ℝ) : ℝ := D3 a y / D1 a y - 3 / 2 * (D2 a y / D1 a y) ^ 2

noncomputable def SchN (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  d3 a b n x / d1 a b n x - 3 / 2 * (d2 a b n x / d1 a b n x) ^ 2

theorem SchN_succ (a b : ℝ) (n : ℕ) (x : ℝ) (h1 : d1 a b n x ≠ 0)
    (h2 : D1 a ((Fconj a b)^[n] x) ≠ 0) :
    SchN a b (n + 1) x = SchF a ((Fconj a b)^[n] x) * d1 a b n x ^ 2 + SchN a b n x := by
  simp only [SchN, SchF, d1, d2, d3]
  field_simp
  ring

theorem SchF_neg (a y : ℝ) (ha : 4 < a) (h : D1 a y ≠ 0) : SchF a y < 0 := by
  have hu0 : 0 < S a y * (1 - S a y) := mul_pos (S_pos a y) (by linarith [S_lt_one a y])
  have hu1 : S a y * (1 - S a y) ≤ 1 / 4 := by nlinarith [sq_nonneg (S a y - 1 / 2)]
  have key : SchF a y = -a ^ 3 * (S a y * (1 - S a y)) *
      (1 + (S a y * (1 - S a y)) * (a / 2 - 6)) / D1 a y ^ 2 := by
    simp only [SchF, D2, D3]
    field_simp
    have h2S : (1 - 2 * S a y) ^ 2 = 1 - 4 * (S a y * (1 - S a y)) := by ring
    simp only [D1] at h ⊢
    ring_nf
  rw [key]
  have hD : 0 < D1 a y ^ 2 := by positivity
  have hbr : 0 < 1 + (S a y * (1 - S a y)) * (a / 2 - 6) := by
    rcases le_or_gt (a / 2 - 6) 0 with h6 | h6
    · nlinarith
    · nlinarith
  apply div_neg_of_neg_of_pos _ hD
  have : 0 < a ^ 3 := by positivity
  nlinarith [mul_pos (mul_pos this hu0) hbr]

theorem d1_succ_ne (a b : ℝ) (n : ℕ) (x : ℝ) (h : d1 a b (n + 1) x ≠ 0) :
    d1 a b n x ≠ 0 ∧ D1 a ((Fconj a b)^[n] x) ≠ 0 := by
  simp only [d1] at h
  exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩

theorem SchN_nonpos (a b : ℝ) (ha : 4 < a) :
    ∀ (n : ℕ) (x : ℝ), d1 a b n x ≠ 0 → SchN a b n x ≤ 0
  | 0, x, _ => by simp [SchN, d1, d2, d3]
  | n + 1, x, h => by
    obtain ⟨h1, h2⟩ := d1_succ_ne a b n x h
    rw [SchN_succ a b n x h1 h2]
    have := SchF_neg a _ ha h2
    have := SchN_nonpos a b ha n x h1
    nlinarith [sq_nonneg (d1 a b n x)]

theorem SchN_neg (a b : ℝ) (ha : 4 < a) (n : ℕ) (x : ℝ) (h : d1 a b (n + 1) x ≠ 0) :
    SchN a b (n + 1) x < 0 := by
  obtain ⟨h1, h2⟩ := d1_succ_ne a b n x h
  rw [SchN_succ a b n x h1 h2]
  have := SchF_neg a _ ha h2
  have := SchN_nonpos a b ha n x h1
  have : 0 < d1 a b n x ^ 2 := by positivity
  nlinarith

end MisiF

namespace NHAux
open NatInvMeasMWU MeasureTheory
open scoped ENNReal

theorem F_cont (a b : ℝ) : Continuous (Fconj a b) :=
  continuous_iff_continuousAt.2 fun y => (MisiF.hasDerivAt_F a b y).continuousAt

theorem mem_L {L : Set ℝ} {x c : ℝ} (hx : x ∈ L) (hc : c ∈ L) : min x c ∈ L ∧ max x c ∈ L := by
  constructor
  · rcases min_choice x c with h | h <;> rw [h] <;> assumption
  · rcases max_choice x c with h | h <;> rw [h] <;> assumption

theorem mono_dich {f : ℝ → ℝ} (hf : Continuous f) {L : Set ℝ} (hL : OrdConnected L)
    (hi : InjOn f L) : StrictMonoOn f L ∨ StrictAntiOn f L := by
  by_cases hs : L.Subsingleton
  · left; intro x hx y hy hxy; exact absurd (hs hx hy) hxy.ne
  obtain ⟨c0, hc0, d0, hd0, hcd0⟩ := not_subsingleton_iff.1 hs
  obtain ⟨c, hc, d, hd, hlt⟩ : ∃ c ∈ L, ∃ d ∈ L, c < d := by
    rcases lt_or_gt_of_ne hcd0 with h | h
    · exact ⟨c0, hc0, d0, hd0, h⟩
    · exact ⟨d0, hd0, c0, hc0, h⟩
  have key : ∀ x ∈ L, ∀ y ∈ L, x < y →
      (StrictMonoOn f (Icc (min x c) (max y d)) ∨ StrictAntiOn f (Icc (min x c) (max y d))) :=
    fun x hx y hy hxy => hf.continuousOn.strictMonoOn_of_injOn_Icc'
      ((min_le_left _ _).trans (hxy.le.trans (le_max_left _ _)))
      (hi.mono (hL.out (mem_L hx hc).1 (mem_L hy hd).2))
  have memx : ∀ x y, x < y → x ∈ Icc (min x c) (max y d) ∧ y ∈ Icc (min x c) (max y d) ∧
      c ∈ Icc (min x c) (max y d) ∧ d ∈ Icc (min x c) (max y d) := by
    intro x y hxy
    refine ⟨⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩,
      ⟨(min_le_left _ _).trans hxy.le, le_max_left _ _⟩,
      ⟨min_le_right _ _, hlt.le.trans (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans hlt.le, le_max_right _ _⟩⟩
  rcases lt_trichotomy (f c) (f d) with h | h | h
  · left
    intro x hx y hy hxy
    obtain ⟨m1, m2, m3, m4⟩ := memx x y hxy
    rcases key x hx y hy hxy with hm | ha
    · exact hm m1 m2 hxy
    · exact absurd (ha m3 m4 hlt) (not_lt.2 h.le)
  · exact absurd (hi hc hd h) hlt.ne
  · right
    intro x hx y hy hxy
    obtain ⟨m1, m2, m3, m4⟩ := memx x y hxy
    rcases key x hx y hy hxy with hm | ha
    · exact absurd (hm m3 m4 hlt) (not_lt.2 h.le)
    · exact ha m1 m2 hxy

theorem union_core {f : ℝ → ℝ} (hf : Continuous f) {I1 I2 : Set ℝ} (h1 : OrdConnected I1)
    (h2 : OrdConnected I2) (i1 : InjOn f I1) (i2 : InjOn f I2) {c d : ℝ} (hcd : c < d)
    (hc1 : c ∈ I1) (hc2 : c ∈ I2) (hd1 : d ∈ I1) (hd2 : d ∈ I2) {x y : ℝ} (hx : x ∈ I1)
    (hy : y ∈ I2) (hxy : x < y) (hfe : f x = f y) : False := by
  by_cases hcx : c ≤ x
  · have : x ∈ I2 := h2.out hc2 hy ⟨hcx, hxy.le⟩
    exact hxy.ne (i2 this hy hfe)
  by_cases hyd : y ≤ d
  · have : y ∈ I1 := h1.out hx hd1 ⟨hxy.le, hyd⟩
    exact hxy.ne (i1 hx this hfe)
  push Not at hcx hyd
  have s1 := hf.continuousOn.strictMonoOn_of_injOn_Icc' (show x ≤ d by linarith)
    (i1.mono (h1.out hx hd1))
  have s2 := hf.continuousOn.strictMonoOn_of_injOn_Icc' (show c ≤ y by linarith)
    (i2.mono (h2.out hc2 hy))
  have mx : x ∈ Icc x d := ⟨le_rfl, by linarith⟩
  have mc : c ∈ Icc x d := ⟨hcx.le, hcd.le⟩
  have md : d ∈ Icc x d := ⟨by linarith, le_rfl⟩
  have nc : c ∈ Icc c y := ⟨le_rfl, by linarith⟩
  have nd : d ∈ Icc c y := ⟨hcd.le, hyd.le⟩
  have ny : y ∈ Icc c y := ⟨by linarith, le_rfl⟩
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
  · have := s1 mx mc hcx; have := s1 mc md hcd; have := s2 nd ny hyd; linarith
  · have := s1 mc md hcd; have := s2 nc nd hcd; linarith
  · have := s1 mc md hcd; have := s2 nc nd hcd; linarith
  · have := s1 mx mc hcx; have := s1 mc md hcd; have := s2 nd ny hyd; linarith

theorem union_inj {f : ℝ → ℝ} (hf : Continuous f) {I1 I2 : Set ℝ} (h1 : OrdConnected I1)
    (h2 : OrdConnected I2) (i1 : InjOn f I1) (i2 : InjOn f I2) {c d : ℝ} (hcd : c < d)
    (hc1 : c ∈ I1) (hc2 : c ∈ I2) (hd1 : d ∈ I1) (hd2 : d ∈ I2) : InjOn f (I1 ∪ I2) := by
  rintro x (hx | hx) y (hy | hy) hfe
  · exact i1 hx hy hfe
  · rcases lt_trichotomy x y with h | h | h
    · exact (union_core hf h1 h2 i1 i2 hcd hc1 hc2 hd1 hd2 hx hy h hfe).elim
    · exact h
    · exact (union_core hf h2 h1 i2 i1 hcd hc2 hc1 hd2 hd1 hy hx h hfe.symm).elim
  · rcases lt_trichotomy x y with h | h | h
    · exact (union_core hf h2 h1 i2 i1 hcd hc2 hc1 hd2 hd1 hx hy h hfe).elim
    · exact h
    · exact (union_core hf h1 h2 i1 i2 hcd hc1 hc2 hd1 hd2 hy hx h hfe.symm).elim
  · exact i2 hx hy hfe

/-- an iterate of `F` cannot be the identity on an interval (negative Schwarzian) -/
theorem not_id (a b : ℝ) (ha : 4 < a) (q : ℕ) (hq : 1 ≤ q) (c d : ℝ) (hcd : c < d)
    (hid : ∀ x ∈ Ioo c d, (Fconj a b)^[q] x = x) : False := by
  have hx : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
  have hU : ∀ y ∈ Ioo c d, Ioo c d ∈ 𝓝 y := fun y hy => isOpen_Ioo.mem_nhds hy
  have hd1 : ∀ y ∈ Ioo c d, MisiF.d1 a b q y = 1 := by
    intro y hy
    have h' : HasDerivAt (fun z : ℝ => z) (MisiF.d1 a b q y) y :=
      (MisiF.hasDerivAt_iter a b q y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU y hy) fun z hz => (hid z hz).symm)
    exact h'.unique (hasDerivAt_id' y)
  have hd2 : ∀ y ∈ Ioo c d, MisiF.d2 a b q y = 0 := by
    intro y hy
    have h' : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (MisiF.d2 a b q y) y :=
      (MisiF.hasDerivAt_d1 a b q y).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU y hy) fun z hz => (hd1 z hz).symm)
    exact h'.unique (hasDerivAt_const y 1)
  have hd3 : MisiF.d3 a b q ((c + d) / 2) = 0 := by
    have h' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (MisiF.d3 a b q ((c + d) / 2)) ((c + d) / 2) :=
      (MisiF.hasDerivAt_d2 a b q _).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU _ hx) fun z hz => (hd2 z hz).symm)
    exact h'.unique (hasDerivAt_const _ 0)
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hneg := MisiF.SchN_neg a b ha r ((c + d) / 2) (by rw [hd1 _ hx]; norm_num)
  simp only [MisiF.SchN, hd1 _ hx, hd2 _ hx, hd3] at hneg
  norm_num at hneg

/-- drift: a monotone self-map of an interval which moves a point contradicts uniform
absolute continuity -/
theorem drift (F : ℝ → ℝ) (lo hi : ℝ) (L : Set ℝ) (hLK : L ⊆ Icc lo hi) (hL : OrdConnected L)
    (q : ℕ) (hHm : MonotoneOn (F^[q]) L) (hHmap : MapsTo (F^[q]) L L) (x : ℝ) (hx : x ∈ L)
    (hne : F^[q] x ≠ x)
    (UAC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set ℝ, MeasurableSet S →
      volume S < η → ∀ n : ℕ, volume (Icc lo hi ∩ F^[n] ⁻¹' S) ≤ ε) : False := by
  set H := F^[q] with hHdef
  set r : ℕ → ℝ := fun j => H^[j] x with hrdef
  have hr : ∀ j, r j ∈ L := fun j => hHmap.iterate j hx
  have hmonoj : ∀ j, MonotoneOn (H^[j]) L := by
    intro j
    induction j with
    | zero => exact monotoneOn_id
    | succ j ih => rw [Function.iterate_succ]; exact ih.comp hHm hHmap
  have hrs : ∀ j, r (j + 1) = H^[j] (H x) := fun j => Function.iterate_succ_apply H j x
  have hHxL : H x ∈ L := hHmap hx
  have hmaps : ∀ j, MapsTo (H^[j]) (uIcc x (H x)) (uIcc (r j) (r (j + 1))) := by
    intro j y hy
    have hyL : y ∈ L := hL.uIcc_subset hx hHxL hy
    rw [hrs]
    rcases le_total x (H x) with h | h
    · rw [uIcc_of_le h] at hy
      exact mem_uIcc.2 (Or.inl ⟨hmonoj j hx hyL hy.1, hmonoj j hyL hHxL hy.2⟩)
    · rw [uIcc_of_ge h] at hy
      exact mem_uIcc.2 (Or.inr ⟨hmonoj j hHxL hyL hy.1, hmonoj j hyL hx hy.2⟩)
  have hconv : ∃ l, Tendsto r atTop (𝓝 l) := by
    rcases le_total x (H x) with h | h
    · have hmono : Monotone r := monotone_nat_of_le_succ fun j => by
        rw [hrs]; exact hmonoj j hx hHxL h
      exact ⟨_, tendsto_atTop_ciSup hmono ⟨hi, fun _ ⟨j, hj⟩ => hj ▸ (hLK (hr j)).2⟩⟩
    · have hanti : Antitone r := antitone_nat_of_succ_le fun j => by
        rw [hrs]; exact hmonoj j hHxL hx h
      exact ⟨_, tendsto_atTop_ciInf hanti ⟨lo, fun _ ⟨j, hj⟩ => hj ▸ (hLK (hr j)).1⟩⟩
  obtain ⟨l, hl⟩ := hconv
  have h2 : Tendsto (fun j => r (j + 1) - r j) atTop (𝓝 0) := by
    have := (hl.comp (tendsto_add_atTop_nat 1)).sub hl
    rw [sub_self] at this
    exact this
  have hdiff : Tendsto (fun j => |r (j + 1) - r j|) atTop (𝓝 0) := by
    have := h2.abs
    rw [abs_zero] at this
    exact this
  have hδ : 0 < |H x - x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨η, hη, hηS⟩ := UAC (ENNReal.ofReal (|H x - x| / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨r0, -, hr0pos, hr0⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
  have hr0p : 0 < r0 := ENNReal.ofReal_pos.1 hr0pos
  obtain ⟨j, hj⟩ := (hdiff.eventually (gt_mem_nhds hr0p)).exists
  have hS : volume (uIcc (r j) (r (j + 1))) < η := by
    rw [Real.volume_interval]
    calc ENNReal.ofReal |r (j + 1) - r j| < ENNReal.ofReal r0 :=
          (ENNReal.ofReal_lt_ofReal_iff hr0p).2 hj
      _ < η := hr0
  have h3 := hηS _ measurableSet_uIcc hS (q * j)
  have hsub : uIcc x (H x) ⊆ Icc lo hi ∩ F^[q * j] ⁻¹' (uIcc (r j) (r (j + 1))) :=
    fun y hy => ⟨hLK (hL.uIcc_subset hx hHxL hy), by
      rw [Set.mem_preimage, Function.iterate_mul]; exact hmaps j hy⟩
  have h4 := (measure_mono hsub).trans h3
  rw [Real.volume_interval, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
  linarith

end NHAux

open NHAux NatInvMeasMWU MeasureTheory in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ u v : ℝ, Fconj a b (yr a) ≤ u → u < v → v ≤ Fconj a b (yl a) →
      ∃ n : ℕ, ¬ InjOn ((Fconj a b)^[n]) (Icc u v) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hK⟩ := claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  have UAC := claim_5_3_2_unif_abs_cont_y a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  intro u v hu huv hv
  by_contra hcon
  push Not at hcon
  set F := Fconj a b with hFdef
  set p0 := F (yr a)
  set p5 := F (yl a)
  have hc : Continuous F := F_cont a b
  set J : ℕ → Set ℝ := fun n => F^[n] '' Icc u v with hJdef
  have hJK : ∀ n, J n ⊆ Icc p0 p5 := by
    rintro n _ ⟨x, hx, rfl⟩
    exact hK.iterate n ⟨hu.trans hx.1, hx.2.trans hv⟩
  have hJc : ∀ n, OrdConnected (J n) := fun n =>
    isPreconnected_iff_ordConnected.1 (isPreconnected_Icc.image _ (hc.iterate n).continuousOn)
  have hJmeas : ∀ n, MeasurableSet (J n) := fun n =>
    (isCompact_Icc.image (hc.iterate n)).isClosed.measurableSet
  have hJinj : ∀ n k, InjOn F^[k] (J n) := by
    rintro n k _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hxy
    rw [hcon (k + n) hx hy hxy]
  have hJimg : ∀ n k, F^[k] '' J n = J (k + n) := by
    intro n k
    simp only [hJdef, ← image_comp, ← Function.iterate_add]
  -- images have length bounded below
  obtain ⟨η, hη, hηS⟩ := UAC (ENNReal.ofReal ((v - u) / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  have hlen : ∀ n, η ≤ volume (J n) := by
    intro n
    by_contra hlt
    push Not at hlt
    have h1 := hηS _ (hJmeas n) hlt n
    have h2 : Icc u v ⊆ Icc p0 p5 ∩ F^[n] ⁻¹' J n :=
      fun x hx => ⟨⟨hu.trans hx.1, hx.2.trans hv⟩, mem_image_of_mem _ hx⟩
    have := (measure_mono h2).trans h1
    rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
    linarith
  -- pigeonhole: two images overlap in positive measure
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hη.ne' (measure_Icc_lt_top (μ := volume) (a := p0) (b := p5)).ne
  have hov : ∃ i ∈ Finset.range N, ∃ j ∈ Finset.range N, i ≠ j ∧
      ¬ AEDisjoint volume (J i) (J j) := by
    by_contra hno
    push Not at hno
    have hU := measure_biUnion_finset₀ (μ := volume) (s := Finset.range N) (f := J)
      (fun i hi j hj hij => hno i hi j hj hij) (fun i _ => (hJmeas i).nullMeasurableSet)
    have hle : volume (⋃ i ∈ Finset.range N, J i) ≤ volume (Icc p0 p5) :=
      measure_mono (iUnion₂_subset fun i _ => hJK i)
    have hge : (N : ℝ≥0∞) * η ≤ ∑ i ∈ Finset.range N, volume (J i) := by
      calc (N : ℝ≥0∞) * η = ∑ _i ∈ Finset.range N, η := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => hlen i
    rw [hU] at hle
    exact absurd (hN.trans_le (hge.trans hle)) (lt_irrefl _)
  obtain ⟨i, -, j, -, hij, hnd⟩ := hov
  have hnp : ∃ n p, 0 < p ∧ volume (J n ∩ J (p + n)) ≠ 0 := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j - i, by omega, by rw [show j - i + i = j by omega]; exact hnd⟩
    · refine ⟨j, i - j, by omega, ?_⟩
      rw [show i - j + j = i by omega, inter_comm]
      exact hnd
  obtain ⟨n, p, hp, hpos⟩ := hnp
  set M := J n with hMdef
  set G := F^[p] with hGdef
  have hGc : Continuous G := hc.iterate p
  have hGM : G '' M = J (p + n) := hJimg n p
  obtain ⟨c, hc', d, hd', hcd⟩ : ∃ c ∈ M ∩ G '' M, ∃ d ∈ M ∩ G '' M, c < d := by
    have hnt : (M ∩ G '' M).Nontrivial := by
      rw [← not_subsingleton_iff]
      intro hs
      apply hpos
      rw [← hGM]
      exact hs.measure_zero _
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  have hGk : ∀ k, G^[k] '' M = J (p * k + n) := by
    intro k
    rw [hGdef, ← Function.iterate_mul, hMdef, hJimg]
  have hGinj : ∀ k, InjOn G (G^[k] '' M) := fun k => by rw [hGk]; exact hJinj _ p
  have hGkinj : ∀ k, InjOn G^[k] M := fun k => by
    rw [hGdef, ← Function.iterate_mul]; exact hJinj n (p * k)
  have hGkc : ∀ k, OrdConnected (G^[k] '' M) := fun k => by rw [hGk]; exact hJc _
  have hGkK : ∀ k, G^[k] '' M ⊆ Icc p0 p5 := fun k => by rw [hGk]; exact hJK _
  -- finite unions of the chain
  set Lr : ℕ → Set ℝ := fun k => ⋃ i ∈ Finset.range (k + 1), G^[i] '' M with hLrdef
  have hLr0 : Lr 0 = M := by simp [hLrdef]
  have hLrs : ∀ k, Lr (k + 1) = G^[k + 1] '' M ∪ Lr k := by
    intro k
    simp only [hLrdef]
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
  have hLrmono : Monotone Lr := by
    intro i j hij x hx
    simp only [hLrdef, mem_iUnion] at hx ⊢
    obtain ⟨i', hi', hx⟩ := hx
    exact ⟨i', by simp only [Finset.mem_range] at hi' ⊢; omega, hx⟩
  have hP : ∀ k, OrdConnected (Lr k) ∧ InjOn G (Lr k) ∧ G^[k] '' M ⊆ Lr k := by
    intro k
    induction k with
    | zero =>
      rw [hLr0]
      refine ⟨hJc n, by simpa using hGinj 0, by simp⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [hLrs]
      have mem1 : ∀ z ∈ M ∩ G '' M, G^[k] z ∈ G^[k + 1] '' M := by
        rintro z ⟨-, m0, hm0, rfl⟩
        exact ⟨m0, hm0, Function.iterate_succ_apply G k m0⟩
      have mem2 : ∀ z ∈ M ∩ G '' M, G^[k] z ∈ Lr k := fun z hz => h3 ⟨z, hz.1, rfl⟩
      have hne : G^[k] c ≠ G^[k] d := fun h => hcd.ne (hGkinj k hc'.1 hd'.1 h)
      refine ⟨?_, ?_, subset_union_left⟩
      · exact isPreconnected_iff_ordConnected.1
          ((isPreconnected_iff_ordConnected.2 (hGkc (k + 1))).union _ (mem1 c hc') (mem2 c hc')
            (isPreconnected_iff_ordConnected.2 h1))
      · rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact union_inj hGc (hGkc (k + 1)) h1 (hGinj (k + 1)) h2 hlt (mem1 c hc')
            (mem2 c hc') (mem1 d hd') (mem2 d hd')
        · exact union_inj hGc (hGkc (k + 1)) h1 (hGinj (k + 1)) h2 hlt (mem1 d hd')
            (mem2 d hd') (mem1 c hc') (mem2 c hc')
  set L := ⋃ k, Lr k with hLdef
  have hML : ∀ k, M ⊆ Lr k := fun k => by rw [← hLr0]; exact hLrmono (Nat.zero_le k)
  have hLc : OrdConnected L := isPreconnected_iff_ordConnected.1 (isPreconnected_iUnion
    ⟨c, mem_iInter.2 fun k => hML k hc'.1⟩
    fun k => isPreconnected_iff_ordConnected.2 (hP k).1)
  have hLinj : InjOn G L := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact (hP (max i j)).2.1 (hLrmono (le_max_left _ _) hi) (hLrmono (le_max_right _ _) hj) hxy
  have hLmaps : MapsTo G L L := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    simp only [hLrdef, mem_iUnion] at hk
    obtain ⟨i, -, y, hy, rfl⟩ := hk
    refine mem_iUnion.2 ⟨i + 1, (hP (i + 1)).2.2 ⟨y, hy, ?_⟩⟩
    rw [Function.iterate_succ_apply']
  have hLK : L ⊆ Icc p0 p5 := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    simp only [hLrdef, mem_iUnion] at hk
    obtain ⟨i, -, hx'⟩ := hk
    exact hGkK i hx'
  have hcL : c ∈ L := mem_iUnion.2 ⟨0, hML 0 hc'.1⟩
  have hdL : d ∈ L := mem_iUnion.2 ⟨0, hML 0 hd'.1⟩
  have hHG : ∀ x, F^[p * 2] x = G (G x) := fun x => by
    rw [Function.iterate_mul]; rfl
  have hHmono : MonotoneOn (F^[p * 2]) L := by
    rcases mono_dich hGc hLc hLinj with hm | hm
    · intro x hx y hy hxy
      rw [hHG, hHG]
      exact hm.monotoneOn (hLmaps hx) (hLmaps hy) (hm.monotoneOn hx hy hxy)
    · intro x hx y hy hxy
      rw [hHG, hHG]
      exact hm.antitoneOn (hLmaps hy) (hLmaps hx) (hm.antitoneOn hx hy hxy)
  have hHmaps : MapsTo (F^[p * 2]) L L := fun x hx => by rw [hHG]; exact hLmaps (hLmaps hx)
  by_cases hfix : ∀ x ∈ L, F^[p * 2] x = x
  · exact not_id a b (by linarith) (p * 2) (by omega) c d hcd
      (fun x hx => hfix x (hLc.out hcL hdL (Ioo_subset_Icc_self hx)))
  · push Not at hfix
    obtain ⟨x, hx, hne⟩ := hfix
    exact drift F p0 p5 L hLK hLc (p * 2) hHmono hHmaps x hx hne UAC
