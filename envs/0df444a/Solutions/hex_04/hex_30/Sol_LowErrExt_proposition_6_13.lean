-- Prove2me | solution 1 for LowErrExt.proposition_6_13
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:33:14.98474+00:00
-- url     : https://prove2.me/submissions/c96049ef-dc2a-4cc0-9323-9b471f0f00b4

import Mathlib
import Definitions.hex_1d.hex_1b.Def_LowErrExt_condOn
import Definitions.hex_18.hex_c9.Def_LowErrExt_IsCoset
import Definitions.hex_6b.hex_e6.Def_LowErrExt_IsSpread

set_option autoImplicit false

namespace LE613
open LowErrExt

section card
variable {G : Type} [AddCommGroup G]

lemma coset_card (S : Set G) (b : G) (H : AddSubgroup G) (h : ∀ x, x ∈ S ↔ x - b ∈ H) :
    Nat.card S = Nat.card H :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1 - b, (h x.1).1 x.2⟩
      invFun := fun y => ⟨y.1 + b, (h _).2 (by simpa using y.2)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }

lemma fiber_coset (V : Set G) (b : G) (KV K : AddSubgroup G) (hV : ∀ x, x ∈ V ↔ x - b ∈ KV)
    (b' : G) (hb' : b' ∈ V) (x : G) :
    x ∈ V ∩ (QuotientAddGroup.mk : G → G ⧸ K) ⁻¹' {QuotientAddGroup.mk b'} ↔ x - b' ∈ KV ⊓ K := by
  have h1 := (hV b').1 hb'
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, AddSubgroup.mem_inf, hV]
  have e1 : x - b' = (x - b) - (b' - b) := by abel
  have e2 : -x + b' = -(x - b') := by abel
  constructor
  · rintro ⟨hx, hq⟩
    refine ⟨by rw [e1]; exact KV.sub_mem hx h1, ?_⟩
    have := QuotientAddGroup.eq.1 hq
    rw [e2] at this
    simpa using K.neg_mem this
  · rintro ⟨hx, hq⟩
    refine ⟨?_, ?_⟩
    · have : x - b = (x - b') + (b' - b) := by abel
      rw [this]; exact KV.add_mem hx h1
    · rw [QuotientAddGroup.eq, e2]; exact K.neg_mem hq

lemma natcard_eq {α : Type} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    Nat.card S = (Finset.univ.filter (· ∈ S)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_decomp [Fintype G] (V : Set G) (b : G) (KV K : AddSubgroup G)
    (hV : ∀ x, x ∈ V ↔ x - b ∈ KV) :
    Nat.card V = Nat.card ((QuotientAddGroup.mk : G → G ⧸ K) '' V) * Nat.card ↥(KV ⊓ K) := by
  classical
  haveI : Fintype (G ⧸ K) := Fintype.ofFinite _
  rw [natcard_eq V, natcard_eq ((QuotientAddGroup.mk : G → G ⧸ K) '' V)]
  have himg : (Finset.univ.filter (· ∈ (QuotientAddGroup.mk : G → G ⧸ K) '' V))
      = (Finset.univ.filter (· ∈ V)).image (QuotientAddGroup.mk : G → G ⧸ K) := by
    ext c; simp
  rw [himg, Finset.card_eq_sum_card_image (QuotientAddGroup.mk : G → G ⧸ K)
    (Finset.univ.filter (· ∈ V))]
  rw [Finset.sum_const_nat (m := Nat.card ↥(KV ⊓ K))]
  intro c hc
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hc
  have hb'V : b' ∈ V := (Finset.mem_filter.1 hb').2
  rw [← coset_card _ b' (KV ⊓ K) (fiber_coset V b KV K hV b' hb'V), natcard_eq]
  congr 1
  ext x; simp

end card

section prob
variable {α β : Type} [Fintype α]

lemma mass_le_one (X : PMF α) (S : Set α) : X.toOuterMeasure S ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe X]
  exact ENNReal.tsum_le_tsum (fun x => Set.indicator_le_self _ _ _)

lemma mass_ne_top (X : PMF α) (S : Set α) : X.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one X S)

lemma exists_of_mass (X : PMF α) (S : Set α) (h : X.toOuterMeasure S ≠ 0) :
    ∃ a ∈ S, a ∈ X.support := by
  rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at h
  obtain ⟨a, ha1, ha2⟩ := h
  exact ⟨a, ha2, ha1⟩

lemma condOn_eq (X : PMF α) (S : Set α) (h : ∃ a ∈ S, a ∈ X.support) :
    condOn X S = X.filter S h := by
  unfold condOn; rw [dif_pos h]

lemma filter_map_apply (X : PMF α) (S : Set α) (h : ∃ a ∈ S, a ∈ X.support) (f : α → β) (c : β) :
    ((X.filter S h).map f) c
      = X.toOuterMeasure (S ∩ f ⁻¹' {c}) / X.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr (fun x => ?_)
  by_cases hx : x ∈ f ⁻¹' {c}
  · by_cases hs : x ∈ S
    · rw [Set.indicator_of_mem hx, PMF.filter_apply, Set.indicator_of_mem (Set.mem_inter hs hx),
        Set.indicator_of_mem hs]
    · rw [Set.indicator_of_mem hx, PMF.filter_apply, Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (fun h' => hs h'.1), zero_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx h'.2), zero_mul]

end prob

section main
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- If `H∞` of a distribution on a finite nonempty type is `< k`, some atom has mass `> 2^{-k}`. -/
lemma atom_of_minEntropy_lt {Q : Type} [Finite Q] [Nonempty Q] (Y : PMF Q) (k : ℝ)
    (h : FuzzyExtractors.Hamming.minEntropy Y < k) : ∃ c, (2 : ℝ) ^ (-k) < (Y c).toReal := by
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite (f := fun a => Y a)
  refine ⟨c, ?_⟩
  unfold FuzzyExtractors.Hamming.minEntropy at h
  rw [← hc] at h
  have hpos : 0 < (Y c).toReal := by
    obtain ⟨a, ha⟩ := Y.support_nonempty
    have hle : Y a ≤ Y c := by rw [hc]; exact le_ciSup (f := fun a => Y a) (OrderTop.bddAbove _) a
    have hYa : 0 < Y a := pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 ha)
    exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hYa hle)) (PMF.apply_ne_top Y c)
  have : -k < Real.logb 2 (Y c).toReal := by linarith
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) hpos).1 this

lemma step (X : PMF G) (r k : ℝ) (hr : 0 < r) (hk : 0 ≤ k) :
    ∀ n : ℕ, ∀ V : Set G, IsCoset V → Nat.card V = n → X.toOuterMeasure V ≠ 0 →
      ∃ V' : Set G, IsCoset V' ∧
        probOf X V * (2 : ℝ) ^ (-(Real.logb 2 n * k / r)) ≤ probOf X V' ∧
        IsSpreadInf r k V' (condOn X V') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V hVc hcard hmass
  have hex := exists_of_mass X V hmass
  have hVne : V.Nonempty := by obtain ⟨a, ha, _⟩ := hex; exact ⟨a, ha⟩
  have hn1 : 1 ≤ n := by
    rw [← hcard]; haveI : Nonempty V := hVne.to_subtype
    exact Nat.card_pos
  have hprob0 : 0 ≤ probOf X V := ENNReal.toReal_nonneg
  have hL0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  by_cases hsp : IsSpreadInf r k V (condOn X V)
  · refine ⟨V, hVc, ?_, hsp⟩
    have : (2 : ℝ) ^ (-(Real.logb 2 n * k / r)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have : 0 ≤ Real.logb 2 n * k / r := by positivity
        linarith)
    nlinarith
  · -- failure of spreadness gives a heavy fibre
    have hsupp : (condOn X V).support ⊆ V := by
      rw [condOn_eq X V hex, PMF.support_filter]; exact Set.inter_subset_left
    unfold IsSpreadInf IsSpreadBy at hsp
    rw [not_and_or] at hsp
    rcases hsp with h | h
    · exact absurd hsupp h
    push Not at h
    obtain ⟨K, hrK, hent⟩ := h
    obtain ⟨c, hc⟩ := atom_of_minEntropy_lt _ k hent
    rw [condOn_eq X V hex, filter_map_apply] at hc
    set V2 : Set G := V ∩ (QuotientAddGroup.mk : G → G ⧸ K) ⁻¹' {c} with hV2
    have hmV : X.toOuterMeasure V ≠ ⊤ := mass_ne_top X V
    have hreal : (X.toOuterMeasure V2 / X.toOuterMeasure V).toReal
        = probOf X V2 / probOf X V := by
      unfold probOf; rw [ENNReal.toReal_div]
    rw [hreal] at hc
    have hpV : 0 < probOf X V := ENNReal.toReal_pos hmass hmV
    have h2k : (0 : ℝ) < 2 ^ (-k) := Real.rpow_pos_of_pos (by norm_num) _
    have hp2 : probOf X V * 2 ^ (-k) < probOf X V2 := by
      rw [lt_div_iff₀ hpV] at hc; linarith
    have hmass2 : X.toOuterMeasure V2 ≠ 0 := by
      intro h0
      have : probOf X V2 = 0 := by unfold probOf; rw [h0]; rfl
      rw [this] at hp2
      nlinarith
    obtain ⟨b', hb'2, _⟩ := exists_of_mass X V2 hmass2
    obtain ⟨b, KV, hV⟩ := hVc
    have hb'V : b' ∈ V := hb'2.1
    have hcb : c = QuotientAddGroup.mk b' := (hb'2.2 : (QuotientAddGroup.mk b' : G ⧸ K) = c).symm
    have hV2c : ∀ x, x ∈ V2 ↔ x - b' ∈ KV ⊓ K := by
      intro x; rw [hV2, hcb]; exact fiber_coset V b KV K hV b' hb'V x
    have hcard2 : Nat.card V2 = Nat.card ↥(KV ⊓ K) := coset_card V2 b' _ hV2c
    have hdec := card_decomp V b KV K hV
    rw [hcard, ← hcard2] at hdec
    set i := Nat.card ((QuotientAddGroup.mk : G → G ⧸ K) '' V) with hi
    set h2 := Nat.card V2 with hh2
    have hh2pos : 0 < h2 := by
      haveI : Nonempty V2 := ⟨⟨b', hb'2⟩⟩
      exact Nat.card_pos
    have hipos : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, zero_mul] at hdec; omega
      · exact h0
    have hri : r ≤ Real.logb 2 i := hrK
    have hi2 : 1 < i := by
      by_contra hle
      have : i = 1 := by omega
      rw [this] at hri
      simp at hri
      linarith
    have hlt : h2 < n := by
      rw [hdec]; nlinarith
    have hlog : Real.logb 2 h2 ≤ Real.logb 2 n - r := by
      have : Real.logb 2 (n : ℝ) = Real.logb 2 i + Real.logb 2 h2 := by
        rw [hdec]; push_cast
        exact Real.logb_mul (by exact_mod_cast hipos.ne') (by exact_mod_cast hh2pos.ne')
      linarith
    obtain ⟨V', hV'c, hV'p, hV's⟩ := ih h2 hlt V2 ⟨b', KV ⊓ K, hV2c⟩ rfl hmass2
    refine ⟨V', hV'c, le_trans ?_ hV'p, hV's⟩
    -- arithmetic
    have hexp : -(Real.logb 2 n * k / r) ≤ -k + -(Real.logb 2 h2 * k / r) := by
      have : Real.logb 2 h2 * k / r ≤ (Real.logb 2 n - r) * k / r := by gcongr
      have e : (Real.logb 2 n - r) * k / r = Real.logb 2 n * k / r - k := by field_simp
      linarith
    have hpow : (2 : ℝ) ^ (-(Real.logb 2 n * k / r))
        ≤ 2 ^ (-k) * 2 ^ (-(Real.logb 2 h2 * k / r)) := by
      rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hq0 : (0 : ℝ) < 2 ^ (-(Real.logb 2 h2 * k / r)) := Real.rpow_pos_of_pos (by norm_num) _
    calc probOf X V * 2 ^ (-(Real.logb 2 n * k / r))
        ≤ probOf X V * (2 ^ (-k) * 2 ^ (-(Real.logb 2 h2 * k / r))) :=
          mul_le_mul_of_nonneg_left hpow hprob0
      _ = (probOf X V * 2 ^ (-k)) * 2 ^ (-(Real.logb 2 h2 * k / r)) := by ring
      _ ≤ probOf X V2 * 2 ^ (-(Real.logb 2 h2 * k / r)) :=
          mul_le_mul_of_nonneg_right hp2.le hq0.le

end main
end LE613

open LowErrExt LE613 in
theorem solution {G : Type} [AddCommGroup G] [Fintype G] (X : PMF G) (r k : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) :
    ∃ V : Set G, IsCoset V ∧ (2 : ℝ) ^ (-(H0 (Set.univ : Set G) * k / r)) ≤ probOf X V ∧
      IsSpreadInf r k V (condOn X V) := by
  have huniv : X.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff X _).2 (Set.subset_univ _)
  obtain ⟨V, hVc, hp, hs⟩ := step X r k hr hk _ Set.univ ⟨0, ⊤, fun x => by simp⟩ rfl
    (by rw [huniv]; exact one_ne_zero)
  refine ⟨V, hVc, ?_, hs⟩
  have h1 : probOf X Set.univ = 1 := by unfold probOf; rw [huniv]; rfl
  rw [h1, one_mul] at hp
  exact hp
