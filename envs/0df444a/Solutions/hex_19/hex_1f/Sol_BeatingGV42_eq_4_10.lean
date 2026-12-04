-- Prove2me | solution 1 for BeatingGV42.eq_4_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:10.995273+00:00
-- url     : https://prove2.me/submissions/cc6397e8-b006-44d5-9b23-584d974f6654

import Mathlib
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_f1.hex_64.Def_BeatingGV42_zeta
import Theorems.hex_2d.hex_b5.Thm_AlgebraicCurve_Place_finite_setOf_deg_eq

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.A

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

lemma degree_nonneg' {E : Divisor k F} (hE : 0 ≤ E) : 0 ≤ Divisor.degree E := by
  have : Divisor.degree E = ∑ v ∈ E.support, E v * (v.deg : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single E]
    rw [Finsupp.sum, map_sum]
    simp
  rw [this]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hE v) (by positivity)

lemma le_degree {E : Divisor k F} (hE : 0 ≤ E) (v : Place k F) :
    E v * (v.deg : ℤ) ≤ Divisor.degree E := by
  classical
  have h : (0 : Divisor k F) ≤ E - Finsupp.single v (E v) := by
    intro w
    by_cases hw : w = v
    · subst hw; simp
    · simp [Finsupp.single_eq_of_ne hw]
      exact hE w
  have := degree_nonneg' h
  rw [map_sub, Divisor.degree_single] at this
  omega

lemma one_le_deg [IsCurveOver k F] (v : Place k F) : 1 ≤ v.deg := by
  have := IsCurveOver.finite_residueField (K := k) v
  exact Module.finrank_pos

lemma finite_eff [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F] (r : ℤ) :
    {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r}.Finite := by
  classical
  have hT : {v : Place k F | v.deg ≤ r.toNat}.Finite := by
    have : {v : Place k F | v.deg ≤ r.toNat} =
        ⋃ d ∈ Set.Iic r.toNat, {v : Place k F | v.deg = d} := by
      ext v; simp
    rw [this]
    exact (Set.finite_Iic _).biUnion fun d _ => Place.finite_setOf_deg_eq k F d
  set T := hT.toFinset with hTdef
  have key : {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r} ⊆
      (T.finsupp fun _ => Finset.Icc (0:ℤ) r : Finset (Divisor k F)) := by
    rintro E ⟨hE, hd⟩
    have hv : ∀ v, E v ≠ 0 → (v.deg : ℤ) ≤ r ∧ E v ≤ r := by
      intro v hv
      have h1 : 1 ≤ E v := by
        have : (0:ℤ) ≤ E v := hE v
        omega
      have h2 : (1:ℤ) ≤ v.deg := by exact_mod_cast one_le_deg v
      have h3 := le_degree hE v
      rw [hd] at h3
      constructor
      · nlinarith
      · nlinarith
    rw [Finset.mem_coe, Finset.mem_finsupp_iff]
    constructor
    · intro v hvs
      rw [Finsupp.mem_support_iff] at hvs
      rw [hTdef, Set.Finite.mem_toFinset]
      have := (hv v hvs).1
      simp only [Set.mem_setOf_eq]
      omega
    · intro v _
      rw [Finset.mem_Icc]
      refine ⟨hE v, ?_⟩
      by_cases h : E v = 0
      · rw [h, ← hd]; exact degree_nonneg' hE
      · exact (hv v h).2
  exact (Finset.finite_toSet _).subset key

/-- Effective divisors of degree `r` avoiding the places in `S`. -/
def Av (S : Finset (Place k F)) (r : ℤ) : Set (Divisor k F) :=
  {E | 0 ≤ E ∧ Divisor.degree E = r ∧ ∀ p ∈ S, E p = 0}

lemma finite_Av [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (S : Finset (Place k F)) (r : ℤ) : (Av S r).Finite :=
  (finite_eff r).subset fun _ h => ⟨h.1, h.2.1⟩

lemma Av_neg (S : Finset (Place k F)) {r : ℤ} (hr : r < 0) : Av S r = ∅ := by
  ext E
  simp only [Av, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h1, h2, _⟩
  have := degree_nonneg' h1
  omega

lemma ncard_Av_insert [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    [DecidableEq (Place k F)]
    (S : Finset (Place k F)) (p : Place k F) (hp : p ∉ S) (hdeg : p.deg = 1) (r : ℤ) :
    (Av S r).ncard = (Av (insert p S) r).ncard + (Av S (r - 1)).ncard := by
  classical
  have hdisj : Disjoint (Av (insert p S) r)
      ((fun E => E + Finsupp.single p 1) '' Av S (r - 1)) := by
    rw [Set.disjoint_left]
    rintro E hE ⟨E', hE', rfl⟩
    have h0 := hE.2.2 p (Finset.mem_insert_self _ _)
    have h1 : (0:ℤ) ≤ E' p := hE'.1 p
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h0
    omega
  have hun : Av S r = Av (insert p S) r ∪ (fun E => E + Finsupp.single p 1) '' Av S (r - 1) := by
    ext E
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : E p = 0
      · left
        refine ⟨h1, h2, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact h
        · exact h3 q hq
      · right
        refine ⟨E - Finsupp.single p 1, ⟨?_, ?_, ?_⟩, by simp⟩
        · intro w
          by_cases hw : w = p
          · subst hw
            have : (0:ℤ) ≤ E w := h1 w
            simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.single_eq_same]
            omega
          · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply,
              Finsupp.single_eq_of_ne hw, sub_zero]
            exact h1 w
        · rw [map_sub, Divisor.degree_single, hdeg, h2]; simp
        · intro q hq
          have : q ≠ p := fun e => hp (e ▸ hq)
          rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne this, h3 q hq, sub_zero]
    · rintro (⟨h1, h2, h3⟩ | ⟨E', ⟨h1, h2, h3⟩, rfl⟩)
      · exact ⟨h1, h2, fun q hq => h3 q (Finset.mem_insert_of_mem hq)⟩
      · refine ⟨add_nonneg h1 (Finsupp.single_nonneg.mpr zero_le_one), ?_, ?_⟩
        · rw [map_add, Divisor.degree_single, hdeg, h2]; simp
        · intro q hq
          have : q ≠ p := fun e => hp (e ▸ hq)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, h3 q hq, add_zero]
  conv_lhs => rw [hun]
  rw [Set.ncard_union_eq hdisj (finite_Av _ _) ((finite_Av _ _).image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]

noncomputable def Bs (S : Finset (Place k F)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((Av S (n : ℤ)).ncard : ℤ)

lemma coeff_one_sub_X_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff n f - if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul]; simp

lemma Bs_empty : Bs (∅ : Finset (Place k F)) = zeta k F := by
  ext n
  have : Av (∅ : Finset (Place k F)) (n : ℤ) =
      {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = (n : ℤ)} := by
    ext E; simp [Av]
  simp only [Bs, zeta, PowerSeries.coeff_mk]
  unfold effCount
  rw [this]
  rfl

lemma Bs_eq [Finite k] [IsCurveOver k F] [Algebra.EssFiniteType k F]
    (S : Finset (Place k F)) (hS : ∀ p ∈ S, p.deg = 1) :
    Bs S = zeta k F * (1 - PowerSeries.X) ^ S.card := by
  classical
  induction S using Finset.induction with
  | empty => rw [Bs_empty]; simp
  | insert p S hp ih =>
    have ih' := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hd := hS p (Finset.mem_insert_self _ _)
    have : Bs (insert p S) = (1 - PowerSeries.X) * Bs S := by
      ext n
      rw [coeff_one_sub_X_mul]
      simp only [Bs, PowerSeries.coeff_mk]
      have h := ncard_Av_insert S p hp hd (n : ℤ)
      split_ifs with hn
      · subst hn
        rw [Av_neg S (r := ((0:ℕ):ℤ) - 1) (by simp), Set.ncard_empty] at h
        omega
      · have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [this]
        omega
    rw [this, ih', Finset.card_insert_of_notMem hp, pow_succ]
    ring

end BeatingGV42.Dev.A
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42

theorem chk_eq_4_10 (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F)
    {N : ℕ} (P : Fin N → Place k F) (hP : Function.Injective P) (hdeg : ∀ i, (P i).deg = 1)
    (m : ℕ) (hm : 2 * (genusFF k F : ℤ) - 2 < m) (hmN : m < N)
    (S : Finset (Fin N)) (hS : 1 ≤ S.card) :
    (Nat.card {E : Divisor k F // 0 ≤ E ∧ Divisor.degree E = (m : ℤ) - N + S.card ∧
        ∀ i ∈ S, E (P i) = 0} : ℤ) =
      coeffZ ((m : ℤ) - N + S.card) (zeta k F * (1 - PowerSeries.X) ^ S.card) := by
  classical
  set T : Finset (Place k F) := S.image P with hT
  have hTc : T.card = S.card := Finset.card_image_of_injective _ hP
  have hTd : ∀ p ∈ T, p.deg = 1 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hdeg i
  have hB := BeatingGV42.Dev.A.Bs_eq (k := k) T hTd
  rw [hTc] at hB
  have hset : ∀ r : ℤ, Nat.card {E : Divisor k F // 0 ≤ E ∧ Divisor.degree E = r ∧
      ∀ i ∈ S, E (P i) = 0} = (BeatingGV42.Dev.A.Av T r).ncard := by
    intro r
    have : BeatingGV42.Dev.A.Av T r =
        {E : Divisor k F | 0 ≤ E ∧ Divisor.degree E = r ∧ ∀ i ∈ S, E (P i) = 0} := by
      ext E
      simp [BeatingGV42.Dev.A.Av, hT]
    rw [this]
    rfl
  rw [hset]
  unfold coeffZ
  split_ifs with hr
  · rw [BeatingGV42.Dev.A.Av_neg T hr]; simp
  · rw [← hB, BeatingGV42.Dev.A.Bs, PowerSeries.coeff_mk, Int.toNat_of_nonneg (not_lt.mp hr)]

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_eq_4_10 := @BeatingGV42.chk_eq_4_10
