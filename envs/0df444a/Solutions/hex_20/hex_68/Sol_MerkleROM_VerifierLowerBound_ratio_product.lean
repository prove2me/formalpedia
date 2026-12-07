-- Prove2me | solution 1 for MerkleROM.VerifierLowerBound.ratio_product
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:58:09.544648+00:00
-- url     : https://prove2.me/submissions/cf04c535-7354-4685-bb7c-f1aa099a6e27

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

end MRPAux

open MerkleROM.VerifierLowerBound in
theorem solution {X : Type} {lam t : ℕ}
    (D : Tree X (Bits lam) (Fin t → Finset X)) (V : SetVerifier X lam) (k : ℕ)
    (hD : ProductNormalized D) (tau : ProductLeaf X lam t)
    (htau : tau ∈ (freshLeaves D).support) (hgood : GoodLeaf V k tau) :
    (∏ i : Fin tau.2.length, pathRatio D V k tau i) = goodProbability D V k :=
  MRPAux.main D V k tau htau hgood
