-- Prove2me | solution 1 for TailRiskTheory.Generator.dir2_of_dom
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-13T08:11:02.889266+00:00
-- url     : https://prove2.me/submissions/cdcc3f52-29ad-4430-9fa1-5683acf93ee7

import Mathlib
import Definitions.hex_4d.hex_f3.Def_TailRiskTheory_Generator_Model

/-!
# Direct proof of `TailRiskTheory.Generator.dir2_of_dom`

The `Linf` closure lemmas (`Linf_add`, `mem_Linf_const`, `distFn` calculus) are inlined
verbatim from the banked sorry-free development
`actuarial_work/tailrisk/attempt_1i/infra/Infra.lean` (Mathlib `0df444a`). The finite-sum
closure `linf_sum` and the `dir1` assembly are new: given the dominance coupling `hdom`,
the aggregate `T = ∑ Zs i` lies in `TailAggSet` by definition, `rho S = rhoStar R` by the
$p$-tail pair equation, and `rhoStar R ≤ rhoStar T` by monotonicity of `rhoStar` along
`R ≤ᵐ T`.

Argument order: platform `IsPTailOf P p X Z := distFn Z = tailDistFn X` (base first);
`IsPTailPair` equation: `rho X = rhoStar Z` for `IsPTailOf P p X Z`.
-/


/-!
# Infrastructure for the three-conjunct transfer (Theorem 1(i), items 1–3)

Shared elementary theory: closure of `Linf P` under shifts and positive scalings, algebra of
`distFn` / `essInfRV` / `tailDistFn` under those operations, and the mixture measure
`mixMeasure p e Q = p • dirac e + (1 - p) • Q` with its cdf computation.

Everything here is sorry-free and compiled against local mathlib rev 0df444a.
-/

namespace TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory Set Filter Topology ENNReal
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (p : ℝ)

/-! ## Closure properties of `Linf P` -/

section LinfBasics

theorem mem_Linf_const (c : ℝ) : (fun _ : Ω => c) ∈ Linf P := by
  refine ⟨measurable_const, ⟨|c|, ?_⟩⟩
  filter_upwards with ω
  simp

theorem Linf_add {X Y : Ω → ℝ} (hX : X ∈ Linf P) (hY : Y ∈ Linf P) :
    (fun ω => X ω + Y ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  obtain ⟨hYm, D, hD⟩ := hY
  refine ⟨hXm.add hYm, ⟨C + D, ?_⟩⟩
  filter_upwards [hC, hD] with ω h1 h2
  calc |X ω + Y ω| ≤ |X ω| + |Y ω| := abs_add_le _ _
    _ ≤ C + D := by linarith

theorem Linf_sub_const {X : Ω → ℝ} (hX : X ∈ Linf P) (m : ℝ) :
    (fun ω => X ω - m) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  refine ⟨hXm.sub measurable_const, ⟨C + |m|, ?_⟩⟩
  filter_upwards [hC] with ω hω
  calc |X ω - m| = |X ω + -m| := by rw [sub_eq_add_neg]
    _ ≤ |X ω| + |-m| := abs_add_le _ _
    _ = |X ω| + |m| := by rw [abs_neg]
    _ ≤ C + |m| := by linarith

theorem Linf_const_mul {X : Ω → ℝ} (hX : X ∈ Linf P) (lam : ℝ) :
    (fun ω => lam * X ω) ∈ Linf P := by
  obtain ⟨hXm, C, hC⟩ := hX
  refine ⟨hXm.const_mul lam, ⟨|lam| * C, ?_⟩⟩
  filter_upwards [hC] with ω hω
  calc |lam * X ω| = |lam| * |X ω| := abs_mul _ _
    _ ≤ |lam| * C := mul_le_mul_of_nonneg_left hω (abs_nonneg _)

end LinfBasics

/-! ## Basic facts about `distFn` -/

section DistFn

theorem distFn_mono {X : Ω → ℝ} {x y : ℝ} (h : x ≤ y) : distFn P X x ≤ distFn P X y :=
  measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun ω hω => le_trans hω h))

theorem distFn_nonneg (X : Ω → ℝ) (x : ℝ) : 0 ≤ distFn P X x := measureReal_nonneg

theorem distFn_le_one (X : Ω → ℝ) (x : ℝ) : distFn P X x ≤ 1 := measureReal_le_one

/-- If `|X| ≤ C` a.e. then `F_X` is already positive at `C`. -/
theorem distFn_pos_of_ae_abs_le {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) : 0 < distFn P X C := by
  set s : Set Ω := {ω | |X ω| ≤ C} with hs
  have hsm : MeasurableSet s := hXm.abs measurableSet_Iic
  have hnull : P sᶜ = 0 := by
    rw [show sᶜ = {ω | ¬ |X ω| ≤ C} from rfl, ← ae_iff]
    exact hC
  have hone : P s = 1 := by
    have h := measure_union (μ := P) (s₁ := s) (s₂ := sᶜ) disjoint_compl_right hsm.compl
    rw [Set.union_compl_self, hnull, add_zero] at h
    rw [← h, measure_univ]
  have hsub : s ⊆ {ω | X ω ≤ C} := by
    intro ω hω
    simp only [hs, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq]
    exact (abs_le.mp hω).2
  have hle : distFn P X C ≥ P.real s := measureReal_mono hsub
  have h1 : P.real s = 1 := by
    rw [measureReal_def, hone]
    norm_num
  rw [h1] at hle
  linarith

/-- If `X ≤ C` a.e. then `F_X (C) = 1`. -/
theorem distFn_eq_one_of_ae_le {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, X ω ≤ C) : distFn P X C = 1 := by
  have hae := ae_iff.mp hC
  have hnull : P.real {ω | C < X ω} = 0 := by
    refine measureReal_mono_null (s₂ := {ω | ¬ X ω ≤ C}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    · rw [measureReal_eq_zero_iff]
      exact hae
  have hset : {ω | X ω ≤ C}ᶜ = {ω | C < X ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hcomp : P.real {ω | X ω ≤ C}ᶜ = 0 := by rw [hset]; exact hnull
  have hsplit := probReal_add_probReal_compl (μ := P) (s := {ω | X ω ≤ C})
    (hXm measurableSet_Iic)
  show P.real {ω | X ω ≤ C} = 1
  linarith

/-- If `|X| ≤ C` a.e. then `F_X` vanishes strictly below `-C`. -/
theorem distFn_eq_zero_of_lt_neg {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (hx : x < -C) : distFn P X x = 0 := by
  unfold distFn
  refine measureReal_mono_null (s₁ := {ω | X ω ≤ x}) (s₂ := {ω | C < |X ω|}) ?_ ?_
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h2 : X ω < -C := lt_of_le_of_lt hω hx
    have h5 : -X ω ≤ |X ω| := neg_le_abs (X ω)
    linarith
  · have h : P {ω | ¬ |X ω| ≤ C} = 0 := ae_iff.mp hC
    rw [measureReal_eq_zero_iff]
    rwa [show {ω | C < |X ω|} = {ω | ¬ |X ω| ≤ C} from by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro hh <;> linarith]

/-- For an essentially bounded `X` the set `{x : 0 < F_X x}` is bounded below. -/
theorem bddBelow_distFn_pos {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    BddBelow {x : ℝ | 0 < distFn P X x} := by
  refine ⟨-C, ?_⟩
  intro x hx
  by_contra hlt
  rw [not_le] at hlt
  have hx' : 0 < distFn P X x := hx
  have hz := distFn_eq_zero_of_lt_neg hC hlt
  rw [hz] at hx'
  exact lt_irrefl 0 hx'

/-- Any point where the distribution function is positive lies to the right of `essInfRV`. -/
theorem essInfRV_le_of_pos {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (h : 0 < distFn P X x) : essInfRV P X ≤ x :=
  csInf_le (bddBelow_distFn_pos hC) h

/-- Below `essInfRV` the distribution function vanishes. -/
theorem distFn_eq_zero_of_lt_essInfRV {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {x : ℝ}
    (h : x < essInfRV P X) : distFn P X x = 0 := by
  by_contra hne
  have hpos : 0 < distFn P X x := lt_of_le_of_ne (distFn_nonneg X x) (Ne.symm hne)
  exact absurd (essInfRV_le_of_pos hC hpos) (not_le.mpr h)

/-- `essInfRV` is an almost-sure lower bound. -/
theorem ae_essInfRV_le {X : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) :
    ∀ᵐ ω ∂P, essInfRV P X ≤ X ω := by
  have key : ∀ x : ℝ, x < essInfRV P X → distFn P X x = 0 := fun x hx =>
    distFn_eq_zero_of_lt_essInfRV hC hx
  rw [ae_iff]
  have hsub : {ω | ¬ essInfRV P X ≤ X ω}
      ⊆ ⋃ n : ℕ, {ω | X ω ≤ essInfRV P X - 1 / ((n : ℝ) + 1)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    have hε : 0 < essInfRV P X - X ω := by linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
    exact Set.mem_iUnion.mpr ⟨N, by
      simp only [Set.mem_ofPred_eq]
      linarith⟩
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro n
  have hlt : essInfRV P X - 1 / ((n : ℝ) + 1) < essInfRV P X := by
    have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hz : distFn P X (essInfRV P X - 1 / ((n : ℝ) + 1)) = 0 := key _ hlt
  unfold distFn at hz
  rw [measureReal_eq_zero_iff] at hz
  exact hz

/-- If `c ≤ Y` a.e. then `F_Y` vanishes strictly below `c`. -/
theorem distFn_eq_zero_of_ae_ge {Y : Ω → ℝ} {c : ℝ} (h : ∀ᵐ ω ∂P, c ≤ Y ω) (x : ℝ) (hx : x < c) :
    distFn P Y x = 0 := by
  have hnull : P {ω | Y ω < c} = 0 :=
    measure_mono_null (t := {ω | ¬ c ≤ Y ω}) (by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith) (ae_iff.mp h)
  unfold distFn
  refine measureReal_mono_null (s₂ := {ω | Y ω < c}) ?_ ?_
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  · rw [measureReal_eq_zero_iff]
    exact hnull

/-- Under an a.e. order the distribution functions are reversed pointwise. -/
theorem distFn_anti_ae {X Y : Ω → ℝ} (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) (x : ℝ) :
    distFn P Y x ≤ distFn P X x := by
  have hnull : P.real {ω | Y ω ≤ x ∧ ¬ X ω ≤ x} = 0 := by
    refine measureReal_mono_null (s₂ := {ω | ¬ X ω ≤ Y ω}) ?_ ?_
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith [hω.1, hω.2]
    · rw [measureReal_eq_zero_iff]
      exact ae_iff.mp hXY
  calc distFn P Y x
      = P.real {ω | Y ω ≤ x} := rfl
    _ ≤ P.real ({ω | X ω ≤ x} ∪ {ω | Y ω ≤ x ∧ ¬ X ω ≤ x}) :=
        measureReal_mono (by
          intro ω hω
          simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
          by_cases h : X ω ≤ x
          · exact Or.inl h
          · exact Or.inr ⟨hω, h⟩) (by finiteness)
    _ ≤ P.real {ω | X ω ≤ x} + P.real {ω | Y ω ≤ x ∧ ¬ X ω ≤ x} := measureReal_union_le _ _
    _ = P.real {ω | X ω ≤ x} := by rw [hnull]; simp

/-- Shift identity for distribution functions. -/
theorem distFn_sub_const (X : Ω → ℝ) (m x : ℝ) :
    distFn P (fun ω => X ω - m) x = distFn P X (x + m) := by
  unfold distFn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- Positive-scaling identity for distribution functions. -/
theorem distFn_const_mul {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    distFn P (fun ω => lam * X ω) x = distFn P X (x / lam) := by
  unfold distFn
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [le_div_iff₀ hlam, mul_comm]

end DistFn

/-! ## `tailDistFn` algebra -/

section TailDist

theorem tailDistFn_sub_const (X : Ω → ℝ) (m x : ℝ) :
    tailDistFn P p (fun ω => X ω - m) x = tailDistFn P p X (x + m) := by
  unfold tailDistFn
  rw [distFn_sub_const]

theorem tailDistFn_const_mul {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    tailDistFn P p (fun ω => lam * X ω) x = tailDistFn P p X (x / lam) := by
  unfold tailDistFn
  rw [distFn_const_mul hlam]

theorem tailDistFn_bounds (hp0 : 0 < p) (hp1 : p < 1) (X : Ω → ℝ) (x : ℝ) :
    0 ≤ tailDistFn P p X x ∧ tailDistFn P p X x ≤ 1 := by
  have hF0 : 0 ≤ distFn P X x := distFn_nonneg X x
  have hF1 : distFn P X x ≤ 1 := distFn_le_one X x
  constructor
  · unfold tailDistFn
    exact div_nonneg (le_max_right _ _) (by linarith)
  · unfold tailDistFn
    have hnum : max (distFn P X x - p) 0 ≤ 1 - p := by
      apply max_le
      · linarith
      · linarith
    exact (div_le_one (by linarith : (0:ℝ) < 1 - p)).mpr hnum

end TailDist

/-! ## `essInfRV` machinery -/

section EssInfRV

/-- Just above `essInfRV` the distribution function is positive. -/
theorem zero_lt_distFn_add_essInfRV {X : Ω → ℝ} (hXm : Measurable X) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, |X ω| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    0 < distFn P X (essInfRV P X + ε) := by
  by_contra hnot
  have hz : distFn P X (essInfRV P X + ε) = 0 :=
    le_antisymm (le_of_not_gt hnot) (distFn_nonneg X _)
  have hsub : {x : ℝ | 0 < distFn P X x} ⊆ Set.Ioi (essInfRV P X + ε) := by
    intro x hx
    have hx0 : 0 < distFn P X x := hx
    by_contra hxb
    have hle : distFn P X x ≤ distFn P X (essInfRV P X + ε) :=
      distFn_mono (le_of_not_gt hxb)
    have : distFn P X x ≤ 0 := by linarith
    linarith
  have hbdd : BddBelow {x : ℝ | 0 < distFn P X x} := bddBelow_distFn_pos hC
  have hne : ({x : ℝ | 0 < distFn P X x} : Set ℝ).Nonempty :=
    ⟨C, distFn_pos_of_ae_abs_le hXm hC⟩
  have hge : essInfRV P X + ε ≤ essInfRV P X :=
    le_csInf hne (fun x hx => le_of_lt (hsub hx))
  linarith

/-- An almost-sure lower bound together with positivity of the cdf arbitrarily close above it
characterises `essInfRV`. -/
theorem essInfRV_unique {Y : Ω → ℝ} {C : ℝ} (hC : ∀ᵐ ω ∂P, |Y ω| ≤ C) {c : ℝ}
    (h1 : ∀ᵐ ω ∂P, c ≤ Y ω) (h2 : ∀ ε : ℝ, 0 < ε → 0 < distFn P Y (c + ε)) :
    c = essInfRV P Y := by
  have hSne : ({x : ℝ | 0 < distFn P Y x} : Set ℝ).Nonempty := ⟨c + 1, h2 1 zero_lt_one⟩
  have hlower : c ≤ essInfRV P Y := by
    refine le_csInf hSne ?_
    intro s hs
    have hs0 : 0 < distFn P Y s := hs
    by_contra hsc
    have hs' : s < c := lt_of_not_ge hsc
    have hz := distFn_eq_zero_of_ae_ge h1 s hs'
    rw [hz] at hs0
    exact lt_irrefl 0 hs0
  have hupper : essInfRV P Y ≤ c := by
    by_contra hcon
    have hc : c < essInfRV P Y := lt_of_not_ge hcon
    have hε : 0 < (essInfRV P Y - c) / 2 := by linarith
    have hle : essInfRV P Y ≤ c + (essInfRV P Y - c) / 2 :=
      csInf_le (bddBelow_distFn_pos hC) (h2 _ hε)
    linarith
  exact le_antisymm hlower hupper

/-- Monotonicity of `essInfRV` along the a.e. order. -/
theorem essInfRV_anti_ae {X Y : Ω → ℝ} (hXY : ∀ᵐ ω ∂P, X ω ≤ Y ω) (hX : X ∈ Linf P)
    (hY : Y ∈ Linf P) : essInfRV P X ≤ essInfRV P Y := by
  obtain ⟨hXm, CX, hXC⟩ := hX
  obtain ⟨hYm, CY, hYC⟩ := hY
  have hsub : {x : ℝ | 0 < distFn P Y x} ⊆ {x : ℝ | 0 < distFn P X x} := by
    intro x hx
    exact lt_of_lt_of_le hx (distFn_anti_ae hXY x)
  exact csInf_le_csInf (bddBelow_distFn_pos hXC) ⟨CY, distFn_pos_of_ae_abs_le hYm hYC⟩ hsub

/-- `essInfRV` commutes with translation. -/
theorem essInfRV_sub_const {X : Ω → ℝ} (hX : X ∈ Linf P) (m : ℝ) :
    essInfRV P (fun ω => X ω - m) = essInfRV P X - m := by
  obtain ⟨hXm, C, hXC⟩ := hX
  refine (essInfRV_unique (P := P) (C := C + |m|) (Y := fun ω => X ω - m) (c := essInfRV P X - m) ?_ ?_ ?_).symm
  · filter_upwards [hXC] with ω hω
    calc |X ω - m| = |X ω + -m| := by rw [sub_eq_add_neg]
      _ ≤ |X ω| + |-m| := abs_add_le _ _
      _ = |X ω| + |m| := by rw [abs_neg]
      _ ≤ C + |m| := by linarith
  · filter_upwards [ae_essInfRV_le hXC] with ω hω
    linarith
  · intro ε hε
    rw [distFn_sub_const]
    have harg : essInfRV P X - m + ε + m = essInfRV P X + ε := by ring
    rw [harg]
    exact zero_lt_distFn_add_essInfRV hXm hXC hε

/-- `essInfRV` commutes with positive scaling. -/
theorem essInfRV_const_mul {X : Ω → ℝ} (hX : X ∈ Linf P) {lam : ℝ} (hlam : 0 < lam) :
    essInfRV P (fun ω => lam * X ω) = lam * essInfRV P X := by
  obtain ⟨hXm, C, hXC⟩ := hX
  refine (essInfRV_unique (P := P) (C := lam * C) (Y := fun ω => lam * X ω) (c := lam * essInfRV P X) ?_ ?_ ?_).symm
  · filter_upwards [hXC] with ω hω
    calc |lam * X ω| = |lam| * |X ω| := abs_mul _ _
      _ = lam * |X ω| := by rw [abs_of_pos hlam]
      _ ≤ lam * C := mul_le_mul_of_nonneg_left hω hlam.le
  · filter_upwards [ae_essInfRV_le hXC] with ω hω
    exact mul_le_mul_of_nonneg_left hω hlam.le
  · intro ε hε
    rw [distFn_const_mul hlam]
    have harg : (lam * essInfRV P X + ε) / lam = essInfRV P X + ε / lam := by
      field_simp
    rw [harg]
    exact zero_lt_distFn_add_essInfRV hXm hXC (div_pos hε hlam)

end EssInfRV

/-! ## The mixture measure and its cdf -/

section MixMeasure

/-- The mixture measure `p • dirac e + (1 - p) • Q`, real weights written via `ENNReal.ofReal`. -/
noncomputable def mixMeasure (p : ℝ) (e : ℝ) (Q : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac e + ENNReal.ofReal (1 - p) • Q

private lemma dirac_univ_real (e : ℝ) : (Measure.dirac e).real (Set.univ : Set ℝ) = 1 := by
  rw [measureReal_def, Measure.dirac_apply' e MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ e)]
  simp

private lemma dirac_Iic_real (e x : ℝ) :
    (Measure.dirac e).real (Set.Iic x) = if e ≤ x then 1 else 0 := by
  by_cases h : e ≤ x
  · have hmem : e ∈ Set.Iic x := h
    rw [if_pos h, measureReal_def, Measure.dirac_apply' e measurableSet_Iic,
      Set.indicator_of_mem hmem]
    simp
  · have hnot : e ∉ Set.Iic x := h
    rw [if_neg h, measureReal_def, Measure.dirac_apply' e measurableSet_Iic,
      Set.indicator_of_notMem hnot]
    simp

theorem mixMeasure_isProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : ℝ) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (mixMeasure p e Q) := by
  rw [isProbabilityMeasure_iff_real]
  have hfin1 : (ENNReal.ofReal p • Measure.dirac e) (Set.univ : Set ℝ) ≠ ∞ := by
    have hd : Measure.dirac e (Set.univ : Set ℝ) = 1 := by
      rw [Measure.dirac_apply' e MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ e)]
      rfl
    have hsm : ENNReal.ofReal p • (1 : ℝ≥0∞) = ENNReal.ofReal p := by simp
    rw [Measure.smul_apply, hd, hsm]
    exact ENNReal.ofReal_ne_top
  have hfin2 : (ENNReal.ofReal (1 - p) • Q) (Set.univ : Set ℝ) ≠ ∞ := by
    have hsm : ENNReal.ofReal (1 - p) • (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by simp
    rw [Measure.smul_apply, measure_univ, hsm]
    exact ENNReal.ofReal_ne_top
  calc (mixMeasure p e Q).real Set.univ
      = ((ENNReal.ofReal p • Measure.dirac e) Set.univ +
          (ENNReal.ofReal (1 - p) • Q) Set.univ).toReal := by
        rw [mixMeasure, measureReal_def, Measure.add_apply]
    _ = ((ENNReal.ofReal p • Measure.dirac e) Set.univ).toReal +
        ((ENNReal.ofReal (1 - p) • Q) Set.univ).toReal :=
        ENNReal.toReal_add hfin1 hfin2
    _ = (ENNReal.ofReal p • Measure.dirac e).real Set.univ +
        (ENNReal.ofReal (1 - p) • Q).real Set.univ := by
        simp only [measureReal_def]
    _ = (ENNReal.ofReal p).toReal * (Measure.dirac e).real Set.univ +
        (ENNReal.ofReal (1 - p)).toReal * Q.real Set.univ := by
        rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
    _ = p * 1 + (1 - p) * 1 := by
        rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
          dirac_univ_real, probReal_univ]
    _ = 1 := by ring

theorem cdf_mixMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (e : ℝ) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (x : ℝ) :
    cdf (mixMeasure p e Q) x =
      p * (if e ≤ x then 1 else 0) + (1 - p) * Q.real (Set.Iic x) := by
  haveI : IsProbabilityMeasure (mixMeasure p e Q) := mixMeasure_isProb hp0 hp1 e Q
  rw [ProbabilityTheory.cdf_eq_real]
  have hfin1 : (ENNReal.ofReal p • Measure.dirac e) (Set.Iic x) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_)
    have hd : Measure.dirac e (Set.univ : Set ℝ) = 1 := by
      rw [Measure.dirac_apply' e MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ e)]
      rfl
    have hsm : ENNReal.ofReal p • (1 : ℝ≥0∞) = ENNReal.ofReal p := by simp
    rw [Measure.smul_apply, hd, hsm]
    exact ENNReal.ofReal_lt_top
  have hfin2 : (ENNReal.ofReal (1 - p) • Q) (Set.Iic x) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_)
    have hsm : ENNReal.ofReal (1 - p) • (1 : ℝ≥0∞) = ENNReal.ofReal (1 - p) := by simp
    rw [Measure.smul_apply, measure_univ, hsm]
    exact ENNReal.ofReal_lt_top
  calc (mixMeasure p e Q).real (Set.Iic x)
      = ((ENNReal.ofReal p • Measure.dirac e) (Set.Iic x) +
          (ENNReal.ofReal (1 - p) • Q) (Set.Iic x)).toReal := by
        rw [mixMeasure, measureReal_def, Measure.add_apply]
    _ = (ENNReal.ofReal p • Measure.dirac e).real (Set.Iic x) +
        (ENNReal.ofReal (1 - p) • Q).real (Set.Iic x) :=
        ENNReal.toReal_add hfin1 hfin2
    _ = (ENNReal.ofReal p).toReal * (Measure.dirac e).real (Set.Iic x) +
        (ENNReal.ofReal (1 - p)).toReal * Q.real (Set.Iic x) := by
        rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
    _ = p * (if e ≤ x then 1 else 0) + (1 - p) * Q.real (Set.Iic x) := by
        rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
          dirac_Iic_real]

end MixMeasure

/-! ## Finite sums in `Linf P` and the direction-1 domination reduction (new) -/

section DirDom

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finite sums of bounded risks are bounded (induction on the finset). -/
theorem linf_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (Zs : ι → Ω → ℝ)
    (hZs : ∀ i ∈ s, Zs i ∈ Linf P) : (fun ω => ∑ i ∈ s, Zs i ω) ∈ Linf P := by
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact mem_Linf_const 0
  | insert a s has ih =>
      have ha : Zs a ∈ Linf P := hZs a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, Zs i ∈ Linf P :=
        fun i hi => hZs i (Finset.mem_insert_of_mem hi)
      have hsum := ih hs
      have heq : (fun ω => ∑ i ∈ insert a s, Zs i ω) =
          (fun ω => Zs a ω + ∑ i ∈ s, Zs i ω) := by
        funext ω
        rw [Finset.sum_insert has]
      rw [heq]
      exact Linf_add ha hsum

/-- Sums over `Fin n` of bounded risks are bounded. -/
theorem linf_sum_fin {n : ℕ} (Zs : Fin n → Ω → ℝ) (hZs : ∀ i, Zs i ∈ Linf P) :
    (fun ω => ∑ i, Zs i ω) ∈ Linf P :=
  linf_sum Finset.univ Zs (fun i _ => hZs i)

/-- **Direction 2 domination, conditional on the dominance coupling.** Given a `p`-tail
pair with monotone `rho` and, for every tail aggregate `T`, law-matched risks `Ys i`
together with a $p$-tail preimage `W` of `T` dominated a.s. by `∑ Ys i`, the aggregate
`S = ∑ Ys i` satisfies `rhoStar T ≤ rho S`. -/
theorem dir2_of_dom_proof (p : ℝ) (rho rhoStar : (Ω → ℝ) → ℝ)
    (hpair : IsPTailPair P p rho rhoStar)
    (hmono : TailRiskSharing.VaRTail.IsMonotone P (Linf P) rho)
    {n : ℕ} (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P)
    (hdom : ∀ T ∈ TailAggSet P p Xs, ∃ (Ys : Fin n → Ω → ℝ) (W : Ω → ℝ),
      (∀ i, Ys i ∈ Linf P ∧ ∀ x : ℝ,
        TailRiskSharing.VaRConv.distFn P (Ys i) x = TailRiskSharing.VaRConv.distFn P (Xs i) x) ∧
      W ∈ Linf P ∧ IsPTailOf P p W T ∧ (∀ᵐ ω ∂P, W ω ≤ ∑ i, Ys i ω)) :
    ∀ T ∈ TailAggSet P p Xs, ∃ S ∈ AggSet P Xs, rhoStar T ≤ rho S := by
  intro T hT
  obtain ⟨Ys, W, hYs, hWmem, hWT, hWle⟩ := hdom T hT
  -- `T ∈ Linf P` from its tail-aggregation representation
  obtain ⟨Zs, hZs, hTeq⟩ := hT
  have hTmem : T ∈ Linf P := by
    rw [hTeq]
    exact linf_sum_fin Zs (fun i => (hZs i).1)
  refine ⟨fun ω => ∑ i, Ys i ω, ⟨Ys, hYs, rfl⟩, ?_⟩
  have hSmem : (fun ω => ∑ i, Ys i ω) ∈ Linf P :=
    linf_sum_fin Ys (fun i => (hYs i).1)
  have heq : rho W = rhoStar T := hpair.2 W hWmem T hTmem hWT
  have hmono' : rho W ≤ rho (fun ω => ∑ i, Ys i ω) :=
    hmono W hWmem _ hSmem hWle
  linarith [heq ▸ hmono']

end DirDom

end TailRiskTheory.Generator

open MeasureTheory ProbabilityTheory
open TailRiskTheory.Generator
open TailRiskSharing.VaRConv (distFn IsAtomless)
open TailRiskSharing.VaRTail (IsMonotone IsTranslationInvariant IsMonetary IsLawInvariant)
open TailRiskSharing.TailConv (Linf)

/-- **Direction 2 domination, conditional on the dominance coupling.** -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (rho rhoStar : (Ω → ℝ) → ℝ) (hpair : IsPTailPair P p rho rhoStar)
    (hmono : IsMonotone P (Linf P) rho)
    (n : ℕ) (Xs : Fin n → Ω → ℝ) (hXs : ∀ i, Xs i ∈ Linf P)
    (hdom : ∀ T ∈ TailAggSet P p Xs, ∃ (Ys : Fin n → Ω → ℝ) (W : Ω → ℝ),
      (∀ i, Ys i ∈ Linf P ∧ ∀ x : ℝ,
        TailRiskSharing.VaRConv.distFn P (Ys i) x = TailRiskSharing.VaRConv.distFn P (Xs i) x) ∧
      W ∈ Linf P ∧ IsPTailOf P p W T ∧ (∀ᵐ ω ∂P, W ω ≤ ∑ i, Ys i ω)) :
    ∀ T ∈ TailAggSet P p Xs, ∃ S ∈ AggSet P Xs, rhoStar T ≤ rho S :=
  @TailRiskTheory.Generator.dir2_of_dom_proof Ω _ P _ p rho rhoStar hpair hmono n Xs hXs hdom

#print axioms solution
