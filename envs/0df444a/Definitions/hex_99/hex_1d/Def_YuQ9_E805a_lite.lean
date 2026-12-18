-- Prove2me | Definitions.hex_99.hex_1d.Def_YuQ9_E805a_lite
-- name    : YuQ9_E805a_lite
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T02:16:58.417886+00:00
-- url     : https://prove2.me/theorems/991d2abc-119e-53b0-bdd2-daab55b38e26
-- title:
--   YuQ9.E805a-lite: the YuQ9.Bridge layer, trimmed of the Direct-Lift theorems
-- statement:
--   The bridge layer of upstream browse/YuQ9/Bridge/Defs.lean, trimmed for the E-chain gate. It is upstream lines 42-509 with the five Direct-Lift theorems (upstream lines 191-241) and the three helper theorems expect_eq_yuhalf, isBounded_of_isBoolean and abs_noiseOp_le_one (upstream lines 38-40 and 102-110) removed, because those eight declarations are supplied by the already published card YuQ9_E805b; the paired absolute-value notation is rewritten as bare (abs ...). The card declares 35 names in the namespace YuQ9.Bridge, all disjoint from the eight names of YuQ9_E805b. Its import header is Definitions.Def_YuQ9_SpecLite, Definitions.Def_YuQ9_SpecSanityLite, Definitions.Def_YuHalf_Spec, Definitions.Def_QStab_Fourier_Basic and Definitions.Def_YuQ9_E805b; the two Proved theorem modules reach the same closure transitively. The measured closure is eight cards, 260 identifiers, with one duplicate that is a benign diamond (QStab.IsDictator, because Def_QStab_Fourier_Basic imports Def_QStab_Basic_Defs) and no genuine duplicate declaration.

import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_f2.hex_e9.Def_YuQ9_SpecSanityLite
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_af.hex_54.Def_YuQ9_E805b
import Theorems.hex_9e.hex_b7.Thm_YuHalf_yuHalfFullBounded
import Theorems.hex_a7.hex_dc.Thm_YuHalf_yuHalfFullBoundedEq
namespace YuQ9.Bridge

open YuQ9.Spec
open YuQ9.SpecSanity

/-! ## Monotonicity on the Boolean Cube -/

/-- `f` is monotone on the Boolean cube `{-1, 1}^N` (with `false < true`, corresponding to `-1 < +1`). -/
def IsMonotone {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  Monotone f

/-! ## Zero-Overhead Bridges `YuQ9.Spec` ↔ `YuHalf.Spec` -/

theorem isBalanced_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ YuHalf.Spec.IsBalanced f := Iff.rfl

theorem isBoolean_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ YuHalf.Spec.IsBoolean f := Iff.rfl

theorem isBounded_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ YuHalf.Spec.IsBounded f := Iff.rfl

theorem isDictator_iff_yuhalf {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ YuHalf.Spec.IsDictator f := Iff.rfl

theorem noiseKernel_eq_yuhalf {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = YuHalf.Spec.noiseKernel ρ x y := rfl

theorem noiseOp_eq_yuhalf {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = YuHalf.Spec.noiseOp ρ f := rfl

/-! ## Zero-Overhead Bridges `YuQ9.Spec` ↔ `QStab.Spec` / `QStab` -/

theorem expect_eq_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.Spec.expect f := rfl

theorem isBalanced_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.Spec.IsBalanced f := Iff.rfl

theorem isBounded_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.Spec.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab_spec {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.Spec.IsDictator f := Iff.rfl

theorem noiseKernel_eq_qstab_spec {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) :
    noiseKernel ρ x y = QStab.Spec.noiseKernel ρ x y := rfl

theorem noiseOp_eq_qstab_spec {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    noiseOp ρ f = QStab.Spec.noiseOp ρ f := rfl

theorem expect_eq_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect f = QStab.E f :=
  QStab.spec_expect_eq f

theorem isBalanced_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBalanced f ↔ QStab.E f = 0 :=
  QStab.spec_isBalanced_iff f

theorem isBoolean_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBoolean f ↔ QStab.IsBoolean f := Iff.rfl

theorem isBounded_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsBounded f ↔ QStab.IsBounded f := Iff.rfl

theorem isDictator_iff_qstab {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    IsDictator f ↔ QStab.IsDictator f :=
  QStab.spec_isDictator_iff f

theorem noiseOp_eq_qstab {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ f x = QStab.T ρ f x := rfl

/-! ## Basic Properties of `expect` and `noiseOp` -/

theorem expect_const {N : ℕ} (c : ℝ) : expect (fun _ : Fin N → Bool => c) = c := by
  rw [expect_eq_qstab, QStab.E_const]

theorem expect_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x + g x) = expect f + expect g := by
  rw [expect_eq_qstab, expect_eq_qstab, expect_eq_qstab, QStab.E_add]

theorem expect_smul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => c * f x) = c * expect f := by
  rw [expect_eq_qstab, expect_eq_qstab, QStab.E_smul]

theorem expect_sub {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    expect (fun x => f x - g x) = expect f - expect g := by
  have h : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := by funext x; ring
  rw [h, expect_add, expect_smul]
  ring

theorem expect_neg {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expect (fun x => -f x) = -expect f := by
  have h : (fun x => -f x) = fun x => (-1 : ℝ) * f x := by funext x; ring
  rw [h, expect_smul]; ring

theorem expect_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect f ≤ expect g := by
  rw [expect_eq_qstab, expect_eq_qstab]
  exact QStab.E_mono h

theorem expect_lt_of_le_of_lt {N : ℕ} {f g : (Fin N → Bool) → ℝ} (h : ∀ x, f x ≤ g x)
    (x₀ : Fin N → Bool) (h₀ : f x₀ < g x₀) : expect f < expect g := by
  rw [expect_eq_qstab, expect_eq_qstab]
  exact QStab.E_lt_of_le_of_lt h x₀ h₀

/-- `(T_{-ρ} f)(x) = (T_ρ f)(-x)`. -/
theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) :=
  QStab.T_neg ρ f x

/-- Sign-reflection invariance: `E[Ψ(T_{-ρ} f)] = E[Ψ(T_ρ f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_neg_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp (-ρ) f x)) = expect (fun x => Ψ (noiseOp ρ f x)) := by
  rw [expect_eq_qstab, expect_eq_qstab]
  simp_rw [noiseOp_neg_rho]
  exact QStab.E_comp_not (fun x => Ψ (noiseOp ρ f x))

/-- Sign-reflection invariance with `(abs ρ)`: `E[Ψ(T_ρ f)] = E[Ψ(T_{(abs ρ)} f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_rho {N : ℕ} (Ψ : ℝ → ℝ) (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (noiseOp (abs ρ) f x)) := by
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, expect_noiseOp_neg_rho]

/-- Any dictator attains `E[Ψ(T_ρ f)] = Ψ((abs ρ))` for every even potential `Ψ` and every `ρ : ℝ`. -/
theorem expect_noiseOp_dictator {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hf : IsDictator f) (ρ : ℝ) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ (abs ρ) := by
  have hfQ : QStab.IsDictator f := (isDictator_iff_qstab f).mp hf
  have hΨabs : Ψ (abs ρ) = Ψ ρ := by
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, heven]
  rw [hΨabs, expect_eq_qstab]
  obtain ⟨i, hi | hi⟩ := hfQ
  · have hfeq : f = fun y => QStab.sgn (y i) := funext hi
    rw [hfeq]
    have hpt : ∀ x, Ψ (noiseOp ρ (fun y => QStab.sgn (y i)) x) = Ψ ρ := by
      intro x
      rw [noiseOp_eq_qstab, QStab.T_sgn]
      cases x i <;> simp [QStab.sgn, heven]
    simp_rw [hpt]
    exact QStab.E_const (Ψ ρ)
  · have hfeq : f = fun y => (-1 : ℝ) * QStab.sgn (y i) := by
      funext y; rw [hi y]; ring
    rw [hfeq]
    have hpt : ∀ x, Ψ (noiseOp ρ (fun y => (-1 : ℝ) * QStab.sgn (y i)) x) = Ψ ρ := by
      intro x
      rw [noiseOp_eq_qstab, QStab.T_smul, QStab.T_sgn]
      cases x i <;> simp [QStab.sgn, heven]
    simp_rw [hpt]
    exact QStab.E_const (Ψ ρ)

/-! ## Strict Interior Bounds and Strict `L^2` Contraction for Balanced Boolean Non-Dictators -/

/-- Any balanced Boolean function takes both `+1` and `-1`. -/
theorem exists_pos_neg_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) :
    (∃ y₁, f y₁ = 1) ∧ (∃ y₂, f y₂ = -1) := by
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcard : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = -1 := fun y => (hB y).resolve_left (hno y)
    have hsum : ∑ y, f y = -(2 : ℝ) ^ N := by
      simp_rw [hall, Finset.sum_neg_distrib, hcard]
    rw [IsBalanced] at hbal
    linarith
  · by_contra hno
    push Not at hno
    have hall : ∀ y, f y = 1 := fun y => (hB y).resolve_right (hno y)
    have hsum : ∑ y, f y = (2 : ℝ) ^ N := by
      simp_rw [hall, hcard]
    rw [IsBalanced] at hbal
    linarith

/-- For any balanced Boolean `f` and `(abs ρ) < 1`, `(abs ((T_ρ f)(x))) < 1` strictly at every `x`. -/
theorem abs_noiseOp_lt_one_of_balanced_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ : (abs ρ) < 1) (x : Fin N → Bool) :
    (abs (noiseOp ρ f x)) < 1 := by
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := exists_pos_neg_of_balanced_boolean hbal hB
  have hρ' := abs_lt.mp hρ
  have hK : ∀ y : Fin N → Bool, 0 < noiseKernel ρ x y := by
    intro y
    unfold noiseKernel
    apply Finset.prod_pos
    intro i _
    split_ifs <;> linarith
  have hsumK : ∑ y, noiseKernel ρ x y = 1 := sum_noiseKernel ρ x
  have hbd : IsBounded f := isBounded_of_isBoolean hB
  rw [abs_lt]
  constructor
  · have hpos : 0 < 1 + noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_add_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₁, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).1
        have : noiseKernel ρ x y + noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 + f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₁]; linarith [hK y₁]
    linarith
  · have hpos : 0 < 1 - noiseOp ρ f x := by
      rw [← hsumK, noiseOp, ← Finset.sum_sub_distrib]
      refine Finset.sum_pos' (fun y _ => ?_) ⟨y₂, Finset.mem_univ _, ?_⟩
      · have hfy := (abs_le.mp (hbd y)).2
        have : noiseKernel ρ x y - noiseKernel ρ x y * f y = noiseKernel ρ x y * (1 - f y) := by ring
        rw [this]
        exact mul_nonneg (hK y).le (by linarith)
      · rw [hy₂]; linarith [hK y₂]
    linarith

/-- Level-1 Fourier weight `W_1(f) < 1` strictly for every balanced Boolean non-dictator `f`. -/
theorem W1_lt_one_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f) :
    QStab.W1 f < 1 := by
  have hparseval : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc f ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]
    exact hbal
  have hW1_eq : QStab.W1 f = ∑ S ∈ (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N))),
      QStab.fc f S ^ 2 := by
    unfold QStab.W1
    symm
    refine Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hW1_le : QStab.W1 f ≤ 1 := by
    rw [hW1_eq, ← hparseval]
    exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
  refine lt_of_le_of_ne hW1_le ?_
  intro hW1_one
  -- All Fourier coefficients with `|S| ≠ 1` must vanish.
  have hzero_nondeg1 : ∀ S : Finset (Fin N), S.card ≠ 1 → QStab.fc f S = 0 := by
    set singletons : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
    have hrest : ∑ S ∈ Finset.univ \ singletons, QStab.fc f S ^ 2 = 0 := by
      have hsplit := Finset.sum_sdiff (s₁ := singletons) (s₂ := Finset.univ)
        (f := fun S => QStab.fc f S ^ 2) (Finset.subset_univ _)
      rw [← hW1_eq, hW1_one, hparseval] at hsplit
      linarith
    intro S hScard
    have hSnot : S ∉ singletons := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact hScard (Finset.card_singleton i)
    have hsq0 : QStab.fc f S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => sq_nonneg _)).mp hrest S
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, hSnot⟩)
    exact sq_eq_zero_iff.mp hsq0
  -- Hence `f(x) = ∑ i, a_i * sgn (x i)`.
  have hlin : ∀ x : Fin N → Bool, f x = ∑ i : Fin N, QStab.fc f {i} * QStab.sgn (x i) := by
    intro x
    rw [QStab.fourier_expansion f x]
    set singletons : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
    have hsub : ∑ S : Finset (Fin N), QStab.fc f S * QStab.chi S x =
        ∑ S ∈ singletons, QStab.fc f S * QStab.chi S x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      have hcard : S.card ≠ 1 := by
        intro hc
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
        exact hSnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      rw [hzero_nondeg1 S hcard, zero_mul]
    rw [hsub, Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QStab.chi_singleton]
  -- Evaluate at `x* i = decide (0 ≤ fc f {i})` to get `∑ |a_i| = 1`.
  let xstar : Fin N → Bool := fun i => decide (0 ≤ QStab.fc f {i})
  have hfxstar : f xstar = ∑ i : Fin N, (abs (QStab.fc f {i})) := by
    rw [hlin xstar]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [xstar, QStab.sgn]
    by_cases hi : 0 ≤ QStab.fc f {i}
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  have hsum_abs_nn : 0 ≤ ∑ i : Fin N, (abs (QStab.fc f {i})) :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsum_abs_one : ∑ i : Fin N, (abs (QStab.fc f {i})) = 1 := by
    rcases hB xstar with h1 | h1
    · linarith
    · linarith
  -- Compare `∑ |a_i| = 1` with `∑ |a_i|^2 = 1`: `∑ |a_i| (1 - |a_i|) = 0`.
  have hsum_sq_one : ∑ i : Fin N, (abs (QStab.fc f {i})) ^ 2 = 1 := by
    unfold QStab.W1 at hW1_one
    simpa only [sq_abs] using hW1_one
  have hterm_nn : ∀ i : Fin N, 0 ≤ (abs (QStab.fc f {i})) * (1 - (abs (QStab.fc f {i}))) := by
    intro i
    have hle1 : (abs (QStab.fc f {i})) ≤ 1 := by
      rw [← hsum_abs_one]
      exact Finset.single_le_sum (f := fun j : Fin N => (abs (QStab.fc f {j})))
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hle1)
  have hprod_sum0 : ∑ i : Fin N, (abs (QStab.fc f {i})) * (1 - (abs (QStab.fc f {i}))) = 0 := by
    have hrew : ∀ i : Fin N, (abs (QStab.fc f {i})) * (1 - (abs (QStab.fc f {i}))) =
        (abs (QStab.fc f {i})) - (abs (QStab.fc f {i})) ^ 2 := fun i => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, hsum_abs_one, hsum_sq_one, sub_self]
  have hzero_or_one : ∀ i : Fin N, (abs (QStab.fc f {i})) = 0 ∨ (abs (QStab.fc f {i})) = 1 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nn j)).mp hprod_sum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  -- Some `i₀` must have `|a_{i₀}| = 1`, and all other `j ≠ i₀` must have `a_j = 0`.
  have hex : ∃ i₀ : Fin N, (abs (QStab.fc f {i₀})) = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ i : Fin N, (abs (QStab.fc f {i})) = 0 := fun i => (hzero_or_one i).resolve_right (hall i)
    simp [hall0] at hsum_abs_one
  obtain ⟨i₀, hi₀⟩ := hex
  have hother0 : ∀ j : Fin N, j ≠ i₀ → QStab.fc f {j} = 0 := by
    intro j hj
    have hsum_er : ∑ k ∈ Finset.univ.erase i₀, (abs (QStab.fc f {k})) = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun k : Fin N => (abs (QStab.fc f {k}))) (Finset.mem_univ i₀)
      linarith
    have habs0 : (abs (QStab.fc f {j})) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg _)).mp hsum_er j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact abs_eq_zero.mp habs0
  have hfdict : QStab.IsDictator f := by
    refine ⟨i₀, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hi₀ with h1 | hm1
    · left
      intro x
      rw [hlin x, Finset.sum_eq_single i₀]
      · rw [h1, one_mul]
      · intro j _ hji; rw [hother0 j hji, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    · right
      intro x
      rw [hlin x, Finset.sum_eq_single i₀]
      · rw [hm1]; ring
      · intro j _ hji; rw [hother0 j hji, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  exact hnd ((isDictator_iff_qstab f).mpr hfdict)

/-- Strict `L^2` contraction: for every balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`E[(T_ρ f)^2] < ρ^2`. -/
theorem expect_noiseOp_sq_lt_sq_of_not_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    expect (fun x => noiseOp ρ f x ^ 2) < ρ ^ 2 := by
  have hparseval_T : expect (fun x => noiseOp ρ f x ^ 2) =
      ∑ S : Finset (Fin N), (ρ ^ S.card) ^ 2 * QStab.fc f S ^ 2 := by
    rw [expect_eq_qstab]
    have hsq : (fun x => noiseOp ρ f x ^ 2) = fun x => QStab.T ρ f x * QStab.T ρ f x := by
      funext x; rw [noiseOp_eq_qstab, sq]
    rw [hsq, QStab.plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T]; ring
  have hparseval_f : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc f ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]
    exact hbal
  have hW1_lt : QStab.W1 f < 1 := W1_lt_one_of_not_dictator hbal hB hnd
  -- There exists some `S₀` with `S₀.card ≥ 2` and `fc f S₀ ≠ 0`.
  set singletons : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
  have hW1_eq : QStab.W1 f = ∑ S ∈ singletons, QStab.fc f S ^ 2 := by
    unfold QStab.W1
    symm
    refine Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hex_high : ∃ S₀ : Finset (Fin N), 2 ≤ S₀.card ∧ QStab.fc f S₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S : Finset (Fin N), QStab.fc f S ^ 2 = ∑ S ∈ singletons, QStab.fc f S ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro S _ hSnot
      rcases Nat.lt_or_ge S.card 2 with hlt | hge
      · interval_cases hc : S.card
        · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hSnot
      · rw [hall S hge]; norm_num
    rw [hparseval_f, ← hW1_eq] at hsum_eq
    linarith
  obtain ⟨S₀, hS₀_card, hS₀_ne⟩ := hex_high
  rw [hparseval_T]
  calc ∑ S : Finset (Fin N), (ρ ^ S.card) ^ 2 * QStab.fc f S ^ 2
      < ∑ S : Finset (Fin N), ρ ^ 2 * QStab.fc f S ^ 2 := by
        refine Finset.sum_lt_sum (fun S _ => ?_) ⟨S₀, Finset.mem_univ _, ?_⟩
        · rcases Nat.eq_zero_or_pos S.card with hc | hc
          · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
          · have hpow : ρ ^ S.card ≤ ρ := by
              calc ρ ^ S.card ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1.le hc
                _ = ρ := pow_one ρ
            have hpow2 : (ρ ^ S.card) ^ 2 ≤ ρ ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg hρ0.le _) hpow 2
            exact mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
        · have hpow : ρ ^ S₀.card < ρ := by
            calc ρ ^ S₀.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0.le hρ1.le hS₀_card
              _ < ρ ^ 1 := pow_lt_pow_right_of_lt_one₀ hρ0 hρ1 (by norm_num)
              _ = ρ := pow_one ρ
          have hpow2 : (ρ ^ S₀.card) ^ 2 < ρ ^ 2 := by
            have hnn : 0 ≤ ρ ^ S₀.card := pow_nonneg hρ0.le _
            nlinarith
          exact mul_lt_mul_of_pos_right hpow2 (sq_pos_of_ne_zero hS₀_ne)
    _ = ρ ^ 2 * ∑ S : Finset (Fin N), QStab.fc f S ^ 2 := by rw [← Finset.mul_sum]
    _ = ρ ^ 2 := by rw [hparseval_f, mul_one]

/-- In particular, for any balanced Boolean non-dictator `f` and `0 < ρ < 1`,
`(abs (T_ρ f))` cannot equal `ρ` everywhere. -/
theorem exists_abs_noiseOp_ne_rho {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ x : Fin N → Bool, (abs (noiseOp ρ f x)) ≠ ρ := by
  by_contra hall
  push Not at hall
  have hsq : expect (fun x => noiseOp ρ f x ^ 2) = ρ ^ 2 := by
    have hpt : ∀ x, noiseOp ρ f x ^ 2 = ρ ^ 2 := fun x => by
      rw [← sq_abs, hall x]
    simp_rw [hpt]
    exact expect_const (ρ ^ 2)
  linarith [expect_noiseOp_sq_lt_sq_of_not_dictator hbal hB hnd hρ0 hρ1]

end YuQ9.Bridge


