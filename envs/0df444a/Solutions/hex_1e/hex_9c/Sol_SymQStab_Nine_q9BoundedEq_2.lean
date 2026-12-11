-- Prove2me | solution 2 for SymQStab.Nine.q9BoundedEq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:16:58.519153+00:00
-- url     : https://prove2.me/submissions/a634792d-acf5-4511-a1c5-597af708d6cb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_13.hex_0d.Thm_SymQStab_Nine_dictatorValue
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge
import Theorems.hex_d1.hex_03.Thm_SymQStab_Nine_absRhoSymmetry
import Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict
import Theorems.hex_5c.hex_18.Thm_SymQStab_Nine_q9Bounded

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma expect_F9_abs_rho {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp |ρ| f x)) := by
  have hsq := SymQStab.Nine.absRhoSymmetry N f ρ
  have bridge : ∀ (r : ℝ),
      expect (fun x => F9 (noiseOp r f x)) = 256 * expect (fun x => Sq 9 (noiseOp r f x)) - 1 := by
    intro r
    unfold expect
    have hsum : ∑ x, F9 (noiseOp r f x) = ∑ x, (256 * Sq 9 (noiseOp r f x) - 1) :=
      Finset.sum_congr rfl fun x _ => (SymQStab.Nine.f9Bridge _).symm
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast
    field_simp
  rw [bridge ρ, bridge |ρ|, hsq]

private lemma noiseOp_inv {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ⁻¹ (noiseOp ρ f) x = f x := by
  unfold noiseOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum : ∀ z : Fin N → Bool,
      (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (if x = z then f z else 0) := by
    intro z
    have hmul : (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * (noiseKernel ρ y z * f z)) =
        (∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z) * f z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    have hker : ∑ y : Fin N → Bool, noiseKernel ρ⁻¹ x y * noiseKernel ρ y z =
        if x = z then 1 else 0 := by
      unfold noiseKernel
      have hprod : ∀ y : Fin N → Bool,
          (∏ i, if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
          (∏ i, if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) =
          ∏ i, (if x i = y i then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
               (if y i = z i then (1 + ρ) / 2 else (1 - ρ) / 2) := fun y =>
        Finset.prod_mul_distrib.symm
      simp_rw [hprod]
      have hps := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
        (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
        (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
      rw [hps]
      have hcoord : ∀ i : Fin N,
          (∑ b : Bool, (if x i = b then (1 + ρ⁻¹) / 2 else (1 - ρ⁻¹) / 2) *
                       (if b = z i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
          (if x i = z i then 1 else 0) := by
        intro i
        rw [Fintype.sum_bool]
        cases hx : x i <;> cases hz : z i <;> simp [hx, hz] <;> field_simp <;> ring
      simp_rw [hcoord]
      by_cases hxz : x = z
      · subst hxz; simp
      · rw [if_neg hxz]
        have hne : ∃ i, x i ≠ z i := by
          by_contra h; push_neg at h; exact hxz (funext h)
        obtain ⟨i, hi⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hker]
    split_ifs <;> simp
  simp_rw [hsum]
  simp

private lemma noiseOp_injective {N : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) :
    Function.Injective (noiseOp ρ : ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ)) := by
  intro f g hfg
  ext x
  have h1 := congr_fun hfg
  calc f x = noiseOp ρ⁻¹ (noiseOp ρ f) x := (noiseOp_inv hρ f x).symm
    _ = noiseOp ρ⁻¹ (noiseOp ρ g) x := by rw [hfg]
    _ = g x := noiseOp_inv hρ g x

private lemma pow_two_mul_convex_ineq (k : ℕ) {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ (2 * k) ≤ a * u ^ (2 * k) + b * v ^ (2 * k) := by
  have hconv := (convexOn_pow (2 * k)).2 (Set.mem_Ici.mpr (abs_nonneg u))
    (Set.mem_Ici.mpr (abs_nonneg v)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have h1 : (a * u + b * v) ^ (2 * k) = |a * u + b * v| ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  have h2 : |a * u + b * v| ^ (2 * k) ≤ (a * |u| + b * |v|) ^ (2 * k) := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ (2 * k)
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hu : |u| ^ (2 * k) = u ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  have hv : |v| ^ (2 * k) = v ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
  rw [h1]
  refine h2.trans (hconv.trans ?_)
  rw [hu, hv]

private lemma sq_strict_convex_ineq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (huv : u ≠ v) :
    (a * u + b * v) ^ 2 < a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a - a ^ 2) * u ^ 2 + (b - b ^ 2) * v ^ 2 - 2 * a * b * (u * v) := by ring
      _ = a * b * (u - v) ^ 2 := by rw [ha', hb']; ring
  have hpos : 0 < a * b * (u - v) ^ 2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
  linarith

private lemma F9_strict_convex_ineq {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (huv : u ≠ v) :
    F9 (a * u + b * v) < a * F9 u + b * F9 v := by
  have h2 := sq_strict_convex_ineq ha hb hab huv
  have h4 := pow_two_mul_convex_ineq 2 (u := u) (v := v) ha.le hb.le hab
  have h6 := pow_two_mul_convex_ineq 3 (u := u) (v := v) ha.le hb.le hab
  have h8 := pow_two_mul_convex_ineq 4 (u := u) (v := v) ha.le hb.le hab
  norm_num at h4 h6 h8
  unfold F9
  linarith

private lemma F9_convex_ineq {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    F9 (a * u + b * v) ≤ a * F9 u + b * F9 v := by
  have h2 := pow_two_mul_convex_ineq 1 (u := u) (v := v) ha hb hab
  have h4 := pow_two_mul_convex_ineq 2 (u := u) (v := v) ha hb hab
  have h6 := pow_two_mul_convex_ineq 3 (u := u) (v := v) ha hb hab
  have h8 := pow_two_mul_convex_ineq 4 (u := u) (v := v) ha hb hab
  norm_num at h2 h4 h6 h8
  unfold F9
  linarith

private lemma sum_pm_one_ne_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hodd : Odd s.card) {f : α → ℝ} (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    1 ≤ |∑ x ∈ s, f x| := by
  let s₁ := s.filter (fun x => f x = 1)
  let s₂ := s.filter (fun x => f x = -1)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s₁, s₂, Finset.mem_filter] at hx1 hx2
    linarith
  have hunion : s₁ ∪ s₂ = s := by
    ext x
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hf x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : s₁.card + s₂.card = s.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum : ∑ x ∈ s, f x = (s₁.card : ℝ) - (s₂.card : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ x ∈ s₁, f x = (s₁.card : ℝ) := by
      calc ∑ x ∈ s₁, f x = ∑ _x ∈ s₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = (s₁.card : ℝ) := by simp
    have hs2 : ∑ x ∈ s₂, f x = -(s₂.card : ℝ) := by
      calc ∑ x ∈ s₂, f x = ∑ _x ∈ s₂, (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = -(s₂.card : ℝ) := by simp
    rw [hs1, hs2]; ring
  have hne : s₁.card ≠ s₂.card := by
    intro heq
    rw [heq, ← two_mul] at hcard
    rcases hodd with ⟨m, hm⟩
    omega
  rw [hsum]
  have hcast : ((s₁.card : ℤ) - (s₂.card : ℤ)) ≠ 0 := by omega
  have habs_int : (1 : ℤ) ≤ |(s₁.card : ℤ) - (s₂.card : ℤ)| := Int.one_le_abs hcast
  exact_mod_cast habs_int

theorem solution :
    Q9AtNineBoundedEq := by
  intro N f ρ hbal hbdd hρ_pos hρ_lt
  constructor
  · intro heq
    by_contra hndict
    by_cases hbool : IsBoolean f
    · have hlt : expect (fun x => F9 (noiseOp ρ f x)) < F9 |ρ| := by
        rw [expect_F9_abs_rho]
        exact SymQStab.Nine.booleanStrict N f |ρ| hbal hbool hndict hρ_pos hρ_lt
      linarith
    · by_cases hN0 : N = 0
      · subst hN0
        have hf0 : ∀ x, f x = 0 := by
          intro x
          have hsub : ∀ y : Fin 0 → Bool, y = x := fun y => Subsingleton.elim y x
          have hsum : ∑ y : Fin 0 → Bool, f y = f x := by
            rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
            intro y _ hyx; exact absurd (hsub y) hyx
          have := hbal
          unfold IsBalanced at this
          linarith
        have hop0 : ∀ x, noiseOp ρ f x = 0 := fun x => by
          unfold noiseOp; simp [hf0]
        unfold expect at heq
        have hF0 : F9 0 = 0 := by unfold F9; norm_num
        simp only [hop0, hF0, Finset.sum_const_zero, zero_div] at heq
        have hFpos : 0 < F9 |ρ| := by
          unfold F9
          have h1 : 0 < 36 * |ρ| ^ 2 := by positivity
          have h2 : 0 ≤ 126 * |ρ| ^ 4 + 84 * |ρ| ^ 6 + 9 * |ρ| ^ 8 := by positivity
          linarith
        linarith
      · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
        have hex1 : ∃ x₁, |f x₁| < 1 := by
          by_contra hno
          push_neg at hno
          apply hbool
          intro x
          exact (abs_eq (by norm_num)).mp (le_antisymm (hbdd x) (hno x))
        obtain ⟨x₁, hx₁⟩ := hex1
        have hex₂ : ∃ x₂, x₂ ≠ x₁ ∧ |f x₂| < 1 := by
          by_contra hno
          push_neg at hno
          let s := Finset.univ.erase x₁
          have hs_odd : Odd s.card := by
            have hsc : s.card = 2 ^ N - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ,
                  Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [hsc]
            have hpow_even : Even (2 ^ N) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN_pos
              rw [pow_succ']
              exact ⟨2 ^ m, by ring⟩
            rcases hpow_even with ⟨m, hm⟩
            have hm_pos : 1 ≤ m := by
              have : 2 ≤ 2 ^ N := Nat.le_self_pow hN0 2
              omega
            refine ⟨m - 1, ?_⟩
            omega
          have hs_pm : ∀ x ∈ s, f x = 1 ∨ f x = -1 := by
            intro x hx
            have hne : x ≠ x₁ := (Finset.mem_erase.mp hx).1
            have h1 : |f x| = 1 := le_antisymm (hbdd x) (hno x hne)
            exact (abs_eq (by norm_num)).mp h1
          have hsum_ge : 1 ≤ |∑ x ∈ s, f x| := sum_pm_one_ne_zero hs_odd hs_pm
          have hsum_eq : ∑ x ∈ s, f x = -f x₁ := by
            have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₁)
            have hbal' : ∑ x, f x = 0 := hbal
            linarith
          rw [hsum_eq, abs_neg] at hsum_ge
          linarith
        obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex₂
        let t_p := min (1 - f x₁) (1 + f x₂)
        let t_m := min (1 + f x₁) (1 - f x₂)
        have htp_pos : 0 < t_p := lt_min (by linarith [(abs_lt.mp hx₁).2]) (by linarith [(abs_lt.mp hx₂).1])
        have htm_pos : 0 < t_m := lt_min (by linarith [(abs_lt.mp hx₁).1]) (by linarith [(abs_lt.mp hx₂).2])
        let d : (Fin N → Bool) → ℝ := fun x => if x = x₁ then 1 else if x = x₂ then -1 else 0
        let g_p : (Fin N → Bool) → ℝ := fun x => f x + t_p * d x
        let g_m : (Fin N → Bool) → ℝ := fun x => f x - t_m * d x
        have hd_sum : ∑ x, d x = 0 := by
          have h1 : ∑ x, d x = d x₁ + ∑ x ∈ Finset.univ.erase x₁, d x :=
            (Finset.add_sum_erase Finset.univ d (Finset.mem_univ x₁)).symm
          have h2 : ∑ x ∈ Finset.univ.erase x₁, d x = d x₂ := by
            rw [Finset.sum_eq_single_of_mem x₂ (Finset.mem_erase.mpr ⟨hx₂_ne, Finset.mem_univ x₂⟩)]
            intro x hx hxx₂
            have hxx₁ : x ≠ x₁ := (Finset.mem_erase.mp hx).1
            simp [d, hxx₁, hxx₂]
          have hd1 : d x₁ = 1 := by simp [d]
          have hd2 : d x₂ = -1 := by simp [d, hx₂_ne]
          linarith
        have hgp_bal : IsBalanced g_p := by
          unfold IsBalanced
          simp only [g_p, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero]
          exact hbal
        have hgm_bal : IsBalanced g_m := by
          unfold IsBalanced
          simp only [g_m, Finset.sum_sub_distrib, ← Finset.mul_sum, hd_sum, mul_zero, sub_zero]
          exact hbal
        have hgp_bdd : IsBounded g_p := by
          intro x
          by_cases h1 : x = x₁
          · subst h1
            have htp1 : t_p ≤ 1 - f x := min_le_left _ _
            have htp2 : 0 ≤ t_p := htp_pos.le
            have hx1b : |f x| ≤ 1 := hbdd x
            rw [abs_le] at hx1b ⊢
            simp only [g_p, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2
              have htp1 : t_p ≤ 1 + f x := min_le_right _ _
              have htp2 : 0 ≤ t_p := htp_pos.le
              have hx2b : |f x| ≤ 1 := hbdd x
              rw [abs_le] at hx2b ⊢
              simp only [g_p, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_p, d, h1, h2, ↓reduceIte, mul_zero, add_zero]
              exact hbdd x
        have hgm_bdd : IsBounded g_m := by
          intro x
          by_cases h1 : x = x₁
          · subst h1
            have htm1 : t_m ≤ 1 + f x := min_le_left _ _
            have htm2 : 0 ≤ t_m := htm_pos.le
            have hx1b : |f x| ≤ 1 := hbdd x
            rw [abs_le] at hx1b ⊢
            simp only [g_m, d, ↓reduceIte, mul_one]
            exact ⟨by linarith, by linarith⟩
          · by_cases h2 : x = x₂
            · subst h2
              have htm1 : t_m ≤ 1 - f x := min_le_right _ _
              have htm2 : 0 ≤ t_m := htm_pos.le
              have hx2b : |f x| ≤ 1 := hbdd x
              rw [abs_le] at hx2b ⊢
              simp only [g_m, d, h1, ↓reduceIte, mul_neg, mul_one]
              exact ⟨by linarith, by linarith⟩
            · simp only [g_m, d, h1, h2, ↓reduceIte, mul_zero, sub_zero]
              exact hbdd x
        let α := t_m / (t_p + t_m)
        let β := t_p / (t_p + t_m)
        have hsum_pos : 0 < t_p + t_m := add_pos htp_pos htm_pos
        have hα : 0 < α := div_pos htm_pos hsum_pos
        have hβ : 0 < β := div_pos htp_pos hsum_pos
        have hαβ : α + β = 1 := by
          dsimp [α, β]
          have hne : t_p + t_m ≠ 0 := hsum_pos.ne'
          field_simp; ring
        have hg_comb : f = fun x => α * g_p x + β * g_m x := by
          ext x
          dsimp [α, β, g_p, g_m]
          have hne : t_p + t_m ≠ 0 := hsum_pos.ne'
          field_simp; ring
        have hgp_ne_gm : g_p ≠ g_m := by
          intro h
          have hx1_eq := congr_fun h x₁
          simp only [g_p, g_m, d, ↓reduceIte, mul_one] at hx1_eq
          linarith
        have hρ_ne : ρ ≠ 0 := abs_pos.mp hρ_pos
        have hnop_ne : noiseOp ρ g_p ≠ noiseOp ρ g_m :=
          fun h => hgp_ne_gm (noiseOp_injective hρ_ne h)
        have hx0 : ∃ x₀, noiseOp ρ g_p x₀ ≠ noiseOp ρ g_m x₀ := by
          by_contra h; push_neg at h; exact hnop_ne (funext h)
        obtain ⟨x₀, hx₀⟩ := hx0
        have hop : ∀ x, noiseOp ρ f x = α * noiseOp ρ g_p x + β * noiseOp ρ g_m x := by
          intro x
          conv_lhs => rw [hg_comb]
          unfold noiseOp
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
        have hsum_lt : ∑ x, F9 (noiseOp ρ f x) <
            ∑ x, (α * F9 (noiseOp ρ g_p x) + β * F9 (noiseOp ρ g_m x)) := by
          refine Finset.sum_lt_sum ?_ ⟨x₀, Finset.mem_univ x₀, ?_⟩
          · intro x _
            rw [hop x]
            exact F9_convex_ineq hα.le hβ.le hαβ
          · rw [hop x₀]
            exact F9_strict_convex_ineq hα hβ hαβ hx₀
        have hexp_lt : expect (fun x => F9 (noiseOp ρ f x)) <
            α * expect (fun x => F9 (noiseOp ρ g_p x)) +
            β * expect (fun x => F9 (noiseOp ρ g_m x)) := by
          unfold expect
          have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
          rw [div_lt_iff₀ h2N]
          have hsum_eq : ∑ x, (α * F9 (noiseOp ρ g_p x) + β * F9 (noiseOp ρ g_m x)) =
              (α * ((∑ x, F9 (noiseOp ρ g_p x)) / 2 ^ N) +
               β * ((∑ x, F9 (noiseOp ρ g_m x)) / 2 ^ N)) * 2 ^ N := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            field_simp
          linarith
        have hgp_le := SymQStab.Nine.q9Bounded N g_p ρ hgp_bal hgp_bdd hρ_lt.le
        have hgm_le := SymQStab.Nine.q9Bounded N g_m ρ hgm_bal hgm_bdd hρ_lt.le
        have hcomb_le : α * expect (fun x => F9 (noiseOp ρ g_p x)) +
            β * expect (fun x => F9 (noiseOp ρ g_m x)) ≤ F9 |ρ| := by
          calc α * expect (fun x => F9 (noiseOp ρ g_p x)) +
               β * expect (fun x => F9 (noiseOp ρ g_m x))
              ≤ α * F9 |ρ| + β * F9 |ρ| :=
                add_le_add (mul_le_mul_of_nonneg_left hgp_le hα.le)
                  (mul_le_mul_of_nonneg_left hgm_le hβ.le)
            _ = F9 |ρ| := by rw [← add_mul, hαβ, one_mul]
        linarith
  · intro hdict
    exact SymQStab.Nine.dictatorValue N f ρ hdict
