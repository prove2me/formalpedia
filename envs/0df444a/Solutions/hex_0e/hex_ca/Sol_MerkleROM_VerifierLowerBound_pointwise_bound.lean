-- Prove2me | solution 1 for MerkleROM.VerifierLowerBound.pointwise_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:00:37.774764+00:00
-- url     : https://prove2.me/submissions/e63dfe48-7669-4469-a785-b25e912226fc

import Definitions.hex_18.hex_29.Def_MerkleROM_VerifierLowerBound_protocol
import Definitions.hex_1a.hex_ee.Def_MerkleROM_VerifierLowerBound_product

set_option autoImplicit false

noncomputable section

namespace MRPAux
open MerkleROM.VerifierLowerBound

lemma prob_eq {A : Type} (μ : PMF A) (P : A → Prop) :
    probability μ P = (μ.toOuterMeasure {a | P a}).toReal := by
  classical
  unfold probability
  congr 1
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext a; simp

lemma prob_congr {A : Type} (μ : PMF A) (P Q : A → Prop) (h : ∀ a ∈ μ.support, (P a ↔ Q a)) :
    probability μ P = probability μ Q := by
  rw [prob_eq, prob_eq]
  congr 1
  refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ ?_
  ext a
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h a h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h a h2).2 h1, h2⟩

lemma prob_mono {A : Type} (μ : PMF A) (P Q : A → Prop) (h : ∀ a ∈ μ.support, P a → Q a) :
    probability μ P ≤ probability μ Q := by
  rw [prob_eq, prob_eq]
  have hne : μ.toOuterMeasure {a | Q a} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans
        (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _))))
  refine (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hne ?_) hne).2 ?_
  · exact PMF.toOuterMeasure_mono _ fun a ha => h a ha.2 ha.1
  · exact PMF.toOuterMeasure_mono _ fun a ha => h a ha.2 ha.1

variable {X : Type} {lam : ℕ}

lemma card_bits : (Fintype.card (Bits lam) : ENNReal) = 2 ^ lam := by
  simp [Bits]

lemma mem_support_probe {A : Type} (x : X) (next : Bits lam → Tree X (Bits lam) A)
    (tau : A × Table X (Bits lam)) (h : tau ∈ (freshLeaves (.probe x next)).support) :
    ∃ y o, o ∈ (freshLeaves (next y)).support ∧ tau = (o.1, (x, y) :: o.2) := by
  simp only [freshLeaves, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
  obtain ⟨y, _, o, ho, rfl⟩ := h
  exact ⟨y, o, ho, rfl⟩

/-- A leaf's reply sequence pins it down among the leaves. -/
theorem leaf_unique {A : Type} : ∀ (T : Tree X (Bits lam) A) (tau tau' : A × Table X (Bits lam)),
    tau ∈ (freshLeaves T).support → tau' ∈ (freshLeaves T).support →
    tau.2.map Prod.snd <+: tau'.2.map Prod.snd → tau' = tau
  | .done a, tau, tau', h, h', _ => by
    change tau ∈ (PMF.pure _).support at h
    change tau' ∈ (PMF.pure _).support at h'
    rw [PMF.support_pure, Set.mem_singleton_iff] at h h'
    rw [h, h']
  | .probe x next, tau, tau', h, h', hp => by
    obtain ⟨y, o, ho, rfl⟩ := mem_support_probe x next tau h
    obtain ⟨y', o', ho', rfl⟩ := mem_support_probe x next tau' h'
    simp only [List.map_cons, List.cons_prefix_cons] at hp
    obtain ⟨hy, hp⟩ := hp
    subst hy
    have := leaf_unique (next y) o o' ho ho' hp
    rw [this]

/-- The probability that the reply sequence extends that of a given leaf. -/
theorem leaf_mass {A : Type} : ∀ (T : Tree X (Bits lam) A) (tau : A × Table X (Bits lam)),
    tau ∈ (freshLeaves T).support →
    (freshLeaves T).toOuterMeasure {tau' | tau.2.map Prod.snd <+: tau'.2.map Prod.snd} =
      ((2 ^ lam : ENNReal)⁻¹) ^ tau.2.length
  | .done a, tau, h => by
    change tau ∈ (PMF.pure _).support at h
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    change (PMF.pure _).toOuterMeasure _ = _
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | .probe x next, tau, h => by
    obtain ⟨y0, o, ho, rfl⟩ := mem_support_probe x next tau h
    simp only [freshLeaves]
    rw [PMF.toOuterMeasure_bind_apply, tsum_eq_single y0]
    · rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun out : A × Table X (Bits lam) => (out.1, (x, y0) :: out.2)) ⁻¹'
          {tau' | ((o.1, (x, y0) :: o.2) : A × Table X (Bits lam)).2.map Prod.snd <+:
            tau'.2.map Prod.snd} = {tau' | o.2.map Prod.snd <+: tau'.2.map Prod.snd} := by
        ext out; simp [List.cons_prefix_cons]
      rw [hpre, leaf_mass (next y0) o ho, PMF.uniformOfFintype_apply, card_bits]
      simp [pow_succ, mul_comm]
    · intro y hy
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun out : A × Table X (Bits lam) => (out.1, (x, y) :: out.2)) ⁻¹'
          {tau' | ((o.1, (x, y0) :: o.2) : A × Table X (Bits lam)).2.map Prod.snd <+:
            tau'.2.map Prod.snd} = ∅ := by
        ext out
        simp only [Set.mem_preimage, Set.mem_setOf_eq, List.map_cons, List.cons_prefix_cons,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h.symm hy
      rw [hpre]; simp

lemma telescope (c : ℝ) (f : ℕ → ℝ) : ∀ n, (∀ i ≤ n, f i ≠ 0) →
    ∏ i ∈ Finset.range n, (c * f i / f (i + 1)) = c ^ n * f 0 / f n
  | 0, h => by simp [div_self (h 0 le_rfl)]
  | n + 1, h => by
    rw [Finset.prod_range_succ, telescope c f n fun i hi => h i (by omega)]
    have h1 := h n (by omega)
    have h2 := h (n + 1) le_rfl
    field_simp
    ring

theorem main {lam t : ℕ}
    (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau) :
    (∏ i : Fin tau.2.length, pathRatio D V k tau i) = goodProbability D V k := by
  set v := tau.2.map Prod.snd with hv
  set n := tau.2.length with hn
  have hvn : v.length = n := by simp [hv, hn]
  set PM : ℕ → ℝ := fun i => prefixMass D V k (v.take i) with hPM
  -- full path mass
  have hfull : PM n = (((2 : ℝ) ^ lam)⁻¹) ^ n := by
    simp only [hPM, prefixMass]
    rw [← hvn, List.take_length]
    rw [prob_congr _ _ (fun tau' => v <+: tau'.2.map Prod.snd)]
    · rw [prob_eq, leaf_mass D tau htau]
      simp [hn, hvn]
    · intro tau' ht'
      constructor
      · exact fun h => h.2
      · intro h
        have := leaf_unique D tau tau' htau ht' h
        subst this
        exact ⟨hgood, h⟩
  have hpos : 0 < PM n := by rw [hfull]; positivity
  have hmono : ∀ i ≤ n, PM n ≤ PM i := by
    intro i _
    simp only [hPM, prefixMass]
    refine prob_mono _ _ _ fun tau' _ h => ⟨h.1, ?_⟩
    rw [← hvn, List.take_length] at h
    exact (List.take_prefix i v).trans h.2
  have hne : ∀ i ≤ n, PM i ≠ 0 := fun i hi => (lt_of_lt_of_le hpos (hmono i hi)).ne'
  have h0 : PM 0 = goodProbability D V k := by
    simp only [hPM, prefixMass, goodProbability, List.take_zero]
    exact prob_congr _ _ _ fun tau' _ => ⟨fun h => h.1, fun h => ⟨h, List.nil_prefix⟩⟩
  set c : ℝ := (2 : ℝ) ^ (-(lam : ℤ)) with hc
  have hratio : ∀ i : Fin n, pathRatio D V k tau i = c * PM i.val / PM (i.val + 1) := by
    intro i
    simp only [pathRatio, mu, hPM]
    have hi : i.val < v.length := by rw [hvn]; exact i.isLt
    have e1 : (tau.2[i.val]).2 = v[i.val] := by simp [hv]
    have e2 : v.take i.val ++ [v[i.val]] = v.take (i.val + 1) := by
      rw [← List.concat_eq_append, List.take_concat_get hi]
    rw [e1, e2, div_div_eq_mul_div]
  rw [Finset.prod_congr rfl fun i _ => hratio i]
  rw [Fin.prod_univ_eq_prod_range (fun i => c * PM i / PM (i + 1)) n]
  rw [telescope c PM n hne, hfull, h0, hc]
  have hc' : (2 : ℝ) ^ (-(lam : ℤ)) = ((2 : ℝ) ^ lam)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hc']
  field_simp


theorem ratio_pos {lam t : ℕ}
    (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau) :
    ∀ i, 0 < pathRatio D V k tau i := by
  set v := tau.2.map Prod.snd with hv
  set n := tau.2.length with hn
  have hvn : v.length = n := by simp [hv, hn]
  set PM : ℕ → ℝ := fun i => prefixMass D V k (v.take i) with hPM
  have hfull : PM n = (((2 : ℝ) ^ lam)⁻¹) ^ n := by
    simp only [hPM, prefixMass]
    rw [← hvn, List.take_length]
    rw [prob_congr _ _ (fun tau' => v <+: tau'.2.map Prod.snd)]
    · rw [prob_eq, leaf_mass D tau htau]
      simp [hn, hvn]
    · intro tau' ht'
      constructor
      · exact fun h => h.2
      · intro h
        have := leaf_unique D tau tau' htau ht' h
        subst this
        exact ⟨hgood, h⟩
  have hpos : 0 < PM n := by rw [hfull]; positivity
  have hmono : ∀ i ≤ n, PM n ≤ PM i := by
    intro i _
    simp only [hPM, prefixMass]
    refine prob_mono _ _ _ fun tau' _ h => ⟨h.1, ?_⟩
    rw [← hvn, List.take_length] at h
    exact (List.take_prefix i v).trans h.2
  intro i
  simp only [pathRatio, mu]
  have hi : i.val < v.length := by rw [hvn]; exact i.isLt
  have e1 : (tau.2[i.val]).2 = v[i.val] := by simp [hv]
  have e2 : v.take i.val ++ [v[i.val]] = v.take (i.val + 1) := by
    rw [← List.concat_eq_append, List.take_concat_get hi]
  rw [e1, e2]
  have h1 : 0 < PM i.val := lt_of_lt_of_le hpos (hmono _ i.isLt.le)
  have h2 : 0 < PM (i.val + 1) := lt_of_lt_of_le hpos (hmono _ i.isLt)
  simp only [hPM] at h1 h2
  positivity

lemma key_ineq (r : ℝ) (hr : 0 < r) : r * Real.exp (1 - r) ≤ Real.exp 1 * min 1 r ∧
    r * Real.exp (1 - r) ≤ 1 := by
  have hle1 : r * Real.exp (1 - r) ≤ 1 := by
    have h := Real.add_one_le_exp (r - 1)
    have : r ≤ Real.exp (r - 1) := by linarith
    calc r * Real.exp (1 - r) ≤ Real.exp (r - 1) * Real.exp (1 - r) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  refine ⟨?_, hle1⟩
  rcases le_total r 1 with h | h
  · rw [min_eq_right h]
    calc r * Real.exp (1 - r) ≤ r * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hr.le
      _ = _ := mul_comm _ _
  · rw [min_eq_left h, mul_one]
    exact hle1.trans (by simp)

theorem pointwise {lam t : ℕ}
    (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (ht : 0 < t) (hD : ProductNormalized D) (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau) :
    (1/(t : ℝ)) * (∑ j : Fin t, pathAgreement D V k tau j) ≥
      Real.exp (-(k : ℝ)) * (goodProbability D V k)^(1/(t : ℝ)) *
        Real.exp (-(1/(t : ℝ)) * (∑ i : Fin tau.2.length, (pathRatio D V k tau i-1))) := by
  classical
  set n := tau.2.length with hn
  set r := fun i : Fin n => pathRatio D V k tau i with hr
  have hrpos : ∀ i, 0 < r i := ratio_pos D V k tau htau hgood
  set q := fun i : Fin n => (tau.2[i.val]).1 with hq
  set W := tau.1 with hW
  set A := fun j : Fin t => pathAgreement D V k tau j with hA
  have hAdef : ∀ j, A j = ∏ i : Fin n, if q i ∈ W j then min 1 (r i) else 1 := by
    intro j; simp only [hA, pathAgreement]; rfl
  have hA0 : ∀ j, 0 ≤ A j := by
    intro j; rw [hAdef]
    exact Finset.prod_nonneg fun i _ => by split_ifs <;> simp [(hrpos i).le]
  set S := Finset.univ.filter fun i : Fin n => ∃ j, q i ∈ W j with hS
  -- product over j
  have hprodA : ∏ j, A j = ∏ i : Fin n, if i ∈ S then min 1 (r i) else 1 := by
    simp only [hAdef]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      obtain ⟨j0, hj0⟩ := (Finset.mem_filter.1 hi).2
      rw [Finset.prod_eq_single j0]
      · rw [if_pos hj0]
      · intro j _ hj
        rw [if_neg]
        intro hqj
        exact Finset.disjoint_left.1 (hgood.1 j j0 hj) hqj hj0
      · intro h; exact absurd (Finset.mem_univ j0) h
    · rw [if_neg hi]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [if_neg]
      intro hqj
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hqj⟩)
  -- |S| ≤ t k
  have hnodup := (hD tau htau).1
  have hqinj : Function.Injective q := by
    intro i i' h
    have := hnodup.getElem_inj_iff (i := i.val) (j := i'.val)
      (hi := by simp only [List.length_map]; exact i.isLt) (hj := by simp only [List.length_map]; exact i'.isLt)
    simp only [List.getElem_map] at this
    exact Fin.ext (this.1 h)
  have hScard : S.card ≤ t * k := by
    have hsub : S.image q ⊆ Finset.univ.biUnion W := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩
    calc S.card = (S.image q).card := (Finset.card_image_of_injective _ hqinj).symm
      _ ≤ (Finset.univ.biUnion W).card := Finset.card_le_card hsub
      _ ≤ ∑ j, (W j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin t, k := Finset.sum_le_sum fun j _ => (hgood.2 j).1
      _ = t * k := by simp
  -- the product inequality
  have hgoodp : goodProbability D V k = ∏ i, r i := (main D V k tau htau hgood).symm
  have hprod_le : goodProbability D V k * Real.exp (-(∑ i, (r i - 1))) ≤
      Real.exp ((t * k : ℕ) : ℝ) * ∏ j, A j := by
    have e1 : goodProbability D V k * Real.exp (-(∑ i, (r i - 1))) =
        ∏ i, (r i * Real.exp (1 - r i)) := by
      rw [hgoodp, Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hprodA]
    calc ∏ i, (r i * Real.exp (1 - r i))
        ≤ ∏ i, ((if i ∈ S then Real.exp 1 else 1) * (if i ∈ S then min 1 (r i) else 1)) := by
          refine Finset.prod_le_prod (fun i _ => mul_nonneg (hrpos i).le (Real.exp_pos _).le)
            fun i _ => ?_
          by_cases hi : i ∈ S
          · simp only [if_pos hi]; exact (key_ineq (r i) (hrpos i)).1
          · simp only [if_neg hi, mul_one]; exact (key_ineq (r i) (hrpos i)).2
      _ = Real.exp 1 ^ S.card * ∏ i, (if i ∈ S then min 1 (r i) else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      _ ≤ Real.exp ((t * k : ℕ) : ℝ) * ∏ i, (if i ∈ S then min 1 (r i) else 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => by
            split_ifs <;> simp [(hrpos i).le])
          rw [← Real.exp_nat_mul, mul_one]
          exact Real.exp_le_exp.2 (by exact_mod_cast hScard)
  -- AM-GM
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hamgm : ∏ j, A j ^ (1 / (t : ℝ)) ≤ ∑ j, (1 / (t : ℝ)) * A j :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (t : ℝ)) A
      (fun _ _ => by positivity) (by simp [Finset.card_univ]; field_simp)
      (fun j _ => hA0 j)
  rw [Real.finset_prod_rpow _ _ (fun j _ => hA0 j), ← Finset.mul_sum] at hamgm
  rw [ge_iff_le]
  refine le_trans ?_ hamgm
  have hG0 : 0 ≤ goodProbability D V k := by rw [hgoodp]; exact Finset.prod_nonneg fun i _ => (hrpos i).le
  -- rewrite LHS as (e^{-tk} · good · exp(-Σ))^{1/t}
  have hlhs : Real.exp (-(k : ℝ)) * goodProbability D V k ^ (1 / (t : ℝ)) *
      Real.exp (-(1 / (t : ℝ)) * ∑ i, (r i - 1)) =
      (Real.exp (-((t * k : ℕ) : ℝ)) * (goodProbability D V k * Real.exp (-(∑ i, (r i - 1))))) ^
        (1 / (t : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (mul_nonneg hG0 (Real.exp_pos _).le),
      Real.mul_rpow hG0 (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
    have : -((t * k : ℕ) : ℝ) * (1 / (t : ℝ)) = -(k : ℝ) := by
      push_cast; field_simp
    rw [this]
    have : -(∑ i, (r i - 1)) * (1 / (t : ℝ)) = -(1 / (t : ℝ)) * ∑ i, (r i - 1) := by ring
    rw [this]; ring
  simp only [hr] at hlhs
  rw [hlhs]
  refine Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (mul_nonneg hG0 (Real.exp_pos _).le))
    ?_ (by positivity)
  calc Real.exp (-((t * k : ℕ) : ℝ)) * (goodProbability D V k * Real.exp (-(∑ i, (r i - 1))))
      ≤ Real.exp (-((t * k : ℕ) : ℝ)) * (Real.exp ((t * k : ℕ) : ℝ) * ∏ j, A j) :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
    _ = ∏ j, A j := by rw [← mul_assoc, ← Real.exp_add]; simp

end MRPAux

open MerkleROM.VerifierLowerBound in
theorem solution {X : Type} {lam t : ℕ}
    (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (ht : 0 < t) (hD : ProductNormalized D) (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau) :
    (1/(t : ℝ)) * (∑ j : Fin t, pathAgreement D V k tau j) ≥
      Real.exp (-(k : ℝ)) * (goodProbability D V k)^(1/(t : ℝ)) *
        Real.exp (-(1/(t : ℝ)) * (∑ i : Fin tau.2.length, (pathRatio D V k tau i-1))) :=
  MRPAux.pointwise D V k ht hD tau htau hgood
