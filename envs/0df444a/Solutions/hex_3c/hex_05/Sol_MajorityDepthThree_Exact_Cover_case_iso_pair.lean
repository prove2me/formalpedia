-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_iso_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:14.924487+00:00
-- url     : https://prove2.me/submissions/f02a7082-b70a-4f04-ba3f-f9a64ff743c3

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_e3.hex_53.Thm_MajorityDepthThree_Exact_Cover_restrict_IH
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants

set_option autoImplicit false

open MajorityDepthThree.Exact

namespace MajorityDepthThree.Exact.SMALLAux

variable {α : Type} [DecidableEq α]

/-- A restriction without extra clauses. -/
def mkR (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) : Restriction V where
  pos := P
  neg := N
  pos_sub := hP
  neg_sub := hN
  disjoint := hd
  extra := ∅
  extra_valid := by intro c hc; simp at hc

@[simp] theorem mkR_pos (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).pos = P := rfl
@[simp] theorem mkR_neg (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).neg = N := rfl
@[simp] theorem mkR_extra (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).extra = ∅ := rfl
@[simp] theorem mkR_support (V P N : Finset α) (hP : P ⊆ V) (hN : N ⊆ V) (hd : Disjoint P N) :
    (mkR V P N hP hN hd).support = P ∪ N := rfl

theorem mem_transversals_mono {V : Finset α} {F : CNF α} (hm : Monotone F) {S : Finset α} :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, (S ∩ c.1).Nonempty := by
  classical
  unfold transversals
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    rcases h2 c hc with h | h
    · exact h
    · rw [hm c hc] at h; simp at h
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => Or.inl (h2 c hc)⟩

theorem meets {V : Finset α} {F : CNF α} (hm : Monotone F) {S : Finset α}
    (hS : S ∈ transversals V F) {c : Clause α} (hc : c ∈ F) : ∃ x ∈ c.1, x ∈ S := by
  obtain ⟨x, hx⟩ := ((mem_transversals_mono hm).1 hS).2 c hc
  exact ⟨x, (Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hx).1⟩

/-- Compatibility when the zeroed variables of `S` occur in no clause unsatisfied by `pos`. -/
theorem compat_of {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (hext : ρ.extra = ∅) {S : Finset α} (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S)
    (h : ∀ c ∈ F, Disjoint c.1 ρ.pos → ∀ x ∈ c.1, x ∈ S → x ∉ ρ.neg) :
    Compatible (transversals V F) ρ S := by
  apply Cover.compatible_of_hits V F hv hm ρ S hS hpos
  · intro c hc hd
    obtain ⟨x, hxc, hxS⟩ := meets hm hS hc
    refine ⟨x, hxc, hxS, ?_⟩
    intro hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Finset.disjoint_left.1 hd hxc hx
    · exact h c hc hd x hxc hxS hx
  · intro c hc; rw [hext] at hc; simp at hc

/-- Strongly consistent transversals are compatible. -/
theorem compat_strong {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (hext : ρ.extra = ∅) {S : Finset α} (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S) (hneg : Disjoint S ρ.neg) :
    Compatible (transversals V F) ρ S :=
  compat_of hv hm ρ hext hS hpos (fun _ _ _ x _ hxS hxn => Finset.disjoint_left.1 hneg hxS hxn)

theorem cov_single {k : ℕ} (P : Fin k → Prop) {inst : DecidablePred P} (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i : Fin k) (hi : P i) (h1 : 1 ≤ w i) :
    1 ≤ ∑ j ∈ Finset.univ.filter P, w j := by
  refine le_trans h1 ?_
  exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

theorem cov_pair {k : ℕ} (P : Fin k → Prop) {inst : DecidablePred P} (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i j : Fin k) (hij : i ≠ j) (hi : P i) (hj : P j)
    (h1 : 1 ≤ w i + w j) :
    1 ≤ ∑ l ∈ Finset.univ.filter P, w l := by
  refine le_trans h1 ?_
  have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ.filter P := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [hi, hj]
  calc w i + w j = ∑ l ∈ ({i, j} : Finset (Fin k)), w l := by
        rw [Finset.sum_pair hij]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun l _ _ => hw l)

/-- A clause of a monotone formula avoiding `pos` survives in the restriction. -/
theorem mem_restrict {V : Finset α} {F : CNF α} (hm : Monotone F) (ρ : Restriction V)
    {c : Clause α} (hc : c ∈ F) (hd : Disjoint c.1 ρ.pos) :
    ((c.1 \ ρ.support), (∅ : Finset α)) ∈ restrictCNF F ρ := by
  classical
  unfold restrictCNF
  apply Finset.mem_union_left
  refine Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hd, ?_⟩, ?_⟩
  · rw [hm c hc]; exact Finset.disjoint_empty_left _
  · rw [hm c hc]; simp

omit [DecidableEq α] in
theorem count_le {G : CNF α} (E : Finset (Clause α)) (hE : E ⊆ G)
    (hw : ∀ e ∈ E, e.width = 2) : E.card ≤ twoClauseCount G := by
  classical
  unfold twoClauseCount
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.2 ⟨hE he, hw e he⟩

/-- Residual bound from the induction hypothesis, for restrictions without extra clauses,
given `k` distinct 2-clauses in the restricted formula. -/
theorem res_bound {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (ρ : Restriction V) (hext : ρ.extra = ∅)
    (hne : ρ.support.Nonempty) (k : ℕ) (hk : k ≤ twoClauseCount (restrictCNF F ρ)) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget k * p ^ (V \ ρ.support).card := by
  obtain ⟨-, -, -, -, -, hp0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hanti, -⟩ :=
    Cover.constants
  have h := Cover.restrict_IH V F hv hm hw hIH ρ hne
    (by intro c hc; rw [hext] at hc; simp at hc) (by intro c hc; rw [hext] at hc; simp at hc)
  refine le_trans h ?_
  exact mul_le_mul_of_nonneg_right (hanti _ _ hk) (pow_nonneg hp0.le _)

/-- Induction hypothesis on a sub-formula avoiding a nonempty set `U ⊆ V`. -/
theorem ih_sub {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (U : Finset α) (hU : U ⊆ V) (hne : U.Nonempty)
    (G : CNF α) (hG : G ⊆ F) (hGU : ∀ c ∈ G, Disjoint c.1 U) :
    coverValue (transversals (V \ U) G) r q ≤ coverBudget (twoClauseCount G) * p ^ (V \ U).card := by
  apply hIH
  · rw [Finset.card_sdiff_of_subset hU]
    have := Finset.card_pos.2 hne
    have := Finset.card_le_card hU
    omega
  · intro c hc
    obtain ⟨h1, h2, h3⟩ := hv c (hG hc)
    refine ⟨?_, ?_, h3⟩
    · intro x hx
      exact Finset.mem_sdiff.2 ⟨h1 hx, fun hxU => Finset.disjoint_left.1 (hGU c hc) hx hxU⟩
    · rw [hm c (hG hc)]; exact Finset.empty_subset _
  · intro c hc; exact hm c (hG hc)
  · intro c hc; exact hw c (hG hc)

theorem ih_sub_one {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (U : Finset α) (hU : U ⊆ V) (hne : U.Nonempty)
    (G : CNF α) (hG : G ⊆ F) (hGU : ∀ c ∈ G, Disjoint c.1 U) :
    coverValue (transversals (V \ U) G) r q ≤ 1 * p ^ (V \ U).card := by
  obtain ⟨-, -, -, -, -, hp0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ :=
    Cover.constants
  refine le_trans (ih_sub hv hm hw hIH U hU hne G hG hGU) ?_
  exact mul_le_mul_of_nonneg_right (hb _).2 (pow_nonneg hp0.le _)

theorem pair_sub {V : Finset α} {F : CNF α} (hv : ValidCNF V F) {a b : α}
    (h : (({a, b} : Finset α), (∅ : Finset α)) ∈ F) : a ∈ V ∧ b ∈ V := by
  have := (hv _ h).1
  exact ⟨this (by simp), this (by simp)⟩

/-- In a monotone formula, a clause equals `(c.1, ∅)`. -/
theorem clause_eq {F : CNF α} (hm : Monotone F) {c : Clause α} (hc : c ∈ F) :
    c = (c.1, (∅ : Finset α)) := by
  rw [← hm c hc]

/-- Clauses of `F` disjoint from the support survive unchanged. -/
theorem mem_restrict_self {V : Finset α} {F : CNF α} (hm : Monotone F) (ρ : Restriction V)
    {c : Clause α} (hc : c ∈ F) (hd : Disjoint c.1 ρ.support) : c ∈ restrictCNF F ρ := by
  have h := mem_restrict hm ρ hc (Finset.disjoint_of_subset_right Finset.subset_union_left hd)
  rw [Finset.sdiff_eq_self_of_disjoint hd] at h
  rw [clause_eq hm hc]; exact h

/-- Two-branch argument on a 2-clause `(ab)` and a 3-clause `c ∋ a` avoiding `b`:
restrictions `a = 1` and `a = 0, b = 1`. -/
theorem branch {V : Finset α} {F : CNF α} (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) {a b : α} (hab : a ≠ b)
    (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F) {c : Clause α} (hc : c ∈ F)
    (hac : a ∈ c.1) (hbc : b ∉ c.1) (hc3 : c.1.card = 3)
    (E1 E2 : Finset (Clause α)) (hE1 : E1 ⊆ F) (hE2 : E2 ⊆ F)
    (hE1w : ∀ e ∈ E1, e.1.card = 2 ∧ a ∉ e.1)
    (hE2w : ∀ e ∈ E2, e.1.card = 2 ∧ a ∉ e.1 ∧ b ∉ e.1)
    (hnew : ((c.1 \ {a}), (∅ : Finset α)) ∉ E2) :
    coverValue (transversals V F) r q ≤
      ((1 / 2) * coverBudget E1.card + (q / 2) * coverBudget (E2.card + 1)) * p ^ V.card := by
  obtain ⟨-, -, -, -, hq0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    Cover.constants
  obtain ⟨haV, hbV⟩ := pair_sub hv h1
  set ρA := mkR V {a} ∅ (by simpa using haV) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) with hρA
  set ρB := mkR V {b} {a} (by simpa using hbV) (by simpa using haV)
    (by simpa using hab.symm) with hρB
  have key := Cover.restriction_cover_bound V F hv ![ρA, ρB] (fun _ => 1)
    ![coverBudget E1.card, coverBudget (E2.card + 1)] (fun _ => zero_le_one) ?cov ?res
  · refine le_trans key (le_of_eq ?_)
    rw [Fin.sum_univ_two]; congr 1; simp [hρA, hρB]; ring
  case cov =>
    intro S hS
    by_cases haS : a ∈ S
    · apply cov_single _ _ (fun i => by positivity) 0
      · exact compat_strong hv hm _ rfl hS (by simp [hρA, haS]) (by simp [hρA])
      · simp [hρA]
    · obtain ⟨x, hx, hxS⟩ := meets hm hS h1
      have hbS : b ∈ S := by
        simp at hx; rcases hx with rfl | rfl
        · exact absurd hxS haS
        · exact hxS
      apply cov_single _ _ (fun i => by positivity) 1
      · exact compat_strong hv hm _ rfl hS (by simp [hρB, hbS]) (by simp [hρB, haS])
      · have : S ∩ {a} = ∅ := by
          ext y; simp; rintro hy rfl; exact haS hy
        simp [hρB, this]
  case res =>
    intro i
    fin_cases i
    · show coverValue (transversals (V \ ρA.support) (restrictCNF F ρA)) r q ≤
        coverBudget E1.card * p ^ (V \ ρA.support).card
      apply res_bound hv hm hw hIH _ rfl (by simp [hρA])
      apply count_le
      · intro e he
        apply mem_restrict_self hm _ (hE1 he)
        simpa [hρA] using (hE1w e he).2
      · intro e he; unfold Clause.width; rw [(hE1w e he).1, hm e (hE1 he)]; rfl
    · show coverValue (transversals (V \ ρB.support) (restrictCNF F ρB)) r q ≤
        coverBudget (E2.card + 1) * p ^ (V \ ρB.support).card
      apply res_bound hv hm hw hIH _ rfl (by simp [hρB])
      rw [← Finset.card_insert_of_notMem hnew]
      apply count_le
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · have := mem_restrict hm ρB hc (by simpa [hρB] using hbc)
          have hs : c.1 \ ρB.support = c.1 \ {a} := by
            ext y; simp [hρB]; intro hy _; rintro rfl; exact hbc hy
          rw [hs] at this; exact this
        · apply mem_restrict_self hm _ (hE2 he)
          have := hE2w e he
          simp [hρB, Finset.disjoint_left]
          intro y hy; exact ⟨fun h => this.2.2 (h ▸ hy), fun h => this.2.1 (h ▸ hy)⟩
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · unfold Clause.width
          simp only [Finset.card_empty, add_zero]
          rw [Finset.card_sdiff_of_subset (by simpa using hac)]; simp [hc3]
        · unfold Clause.width; rw [(hE2w e he).1, hm e (hE2 he)]; rfl

end MajorityDepthThree.Exact.SMALLAux

open MajorityDepthThree.Exact.SMALLAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b : α) (hab : a ≠ b) (h1 : (({a, b} : Finset α), (∅ : Finset α)) ∈ F)
    (hiso : ∀ c ∈ F, c ≠ (({a, b} : Finset α), (∅ : Finset α)) → a ∉ c.1 ∧ b ∉ c.1) :
    coverValue (transversals V F) r q ≤
      q * coverBudget (twoClauseCount F - 1) * p ^ V.card := by
  obtain ⟨-, -, -, -, hq0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    Cover.constants
  obtain ⟨haV, hbV⟩ := pair_sub hv h1
  set ω := coverBudget (twoClauseCount F - 1) with hω
  set ρA := mkR V {a} {b} (by simpa using haV) (by simpa using hbV)
    (by simpa using hab) with hρA
  set ρB := mkR V {b} {a} (by simpa using hbV) (by simpa using haV)
    (by simpa using hab.symm) with hρB
  -- the 2-clauses of `F` other than `(ab)` survive both restrictions
  have hcount : ∀ ρ : Restriction V, ρ.support = {a, b} →
      twoClauseCount F - 1 ≤ twoClauseCount (restrictCNF F ρ) := by
    intro ρ hs
    classical
    have hmem : (({a, b} : Finset α), (∅ : Finset α)) ∈ F.filter (fun c => c.width = 2) := by
      refine Finset.mem_filter.2 ⟨h1, ?_⟩
      unfold Clause.width; simp [hab]
    have : ((F.filter (fun c => c.width = 2)).erase (({a, b} : Finset α), (∅ : Finset α))).card
        = twoClauseCount F - 1 := by
      rw [Finset.card_erase_of_mem hmem]; unfold twoClauseCount; congr
    rw [← this]
    apply count_le
    · intro e he
      obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
      have heF := (Finset.mem_filter.1 he).1
      apply mem_restrict_self hm _ heF
      rw [hs]
      have := hiso e heF hne
      simp [Finset.disjoint_left]
      intro y hy; exact ⟨fun h => this.1 (h ▸ hy), fun h => this.2 (h ▸ hy)⟩
    · intro e he
      exact (Finset.mem_filter.1 (Finset.mem_erase.1 he).2).2
  have key := Cover.restriction_cover_bound V F hv ![ρA, ρB] (fun _ => 1)
    (fun _ => ω) (fun _ => zero_le_one) ?cov ?res
  · refine le_trans key (le_of_eq ?_)
    rw [Fin.sum_univ_two]; congr 1; simp [hρA, hρB]; ring
  case cov =>
    intro S hS
    obtain ⟨x, hx, hxS⟩ := meets hm hS h1
    have hcA : ρA.pos ⊆ S → Compatible (transversals V F) ρA S := fun hp =>
      compat_of hv hm ρA rfl hS hp (by
        intro c hc hd y hy _ hyn
        have hne : c ≠ (({a, b} : Finset α), (∅ : Finset α)) := by
          rintro rfl; simp [hρA] at hd
        simp [hρA] at hyn; subst hyn; exact (hiso c hc hne).2 hy)
    have hcB : ρB.pos ⊆ S → Compatible (transversals V F) ρB S := fun hp =>
      compat_of hv hm ρB rfl hS hp (by
        intro c hc hd y hy _ hyn
        have hne : c ≠ (({a, b} : Finset α), (∅ : Finset α)) := by
          rintro rfl; simp [hρB] at hd
        simp [hρB] at hyn; subst hyn; exact (hiso c hc hne).1 hy)
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
    · apply cov_pair _ _ (fun i => by positivity) 0 1 (by decide)
      · exact hcA (by simp [hρA, haS])
      · exact hcB (by simp [hρB, hbS])
      · have h1' : S ∩ {b} = {b} := by simpa using hbS
        have h2' : S ∩ {a} = {a} := by simpa using haS
        simp [hρA, hρB, h1', h2']
        obtain ⟨-, -, -, -, -, -, -, hq, -⟩ := Cover.constants
        linarith
    · apply cov_single _ _ (fun i => by positivity) 0
      · exact hcA (by simp [hρA, haS])
      · have : S ∩ {b} = ∅ := by ext y; simp; rintro hy rfl; exact hbS hy
        simp [hρA, this]
    · apply cov_single _ _ (fun i => by positivity) 1
      · exact hcB (by simp [hρB, hbS])
      · have : S ∩ {a} = ∅ := by ext y; simp; rintro hy rfl; exact haS hy
        simp [hρB, this]
    · exfalso; simp at hx; rcases hx with rfl | rfl <;> contradiction
  case res =>
    intro i
    fin_cases i
    · show coverValue (transversals (V \ ρA.support) (restrictCNF F ρA)) r q ≤
        ω * p ^ (V \ ρA.support).card
      exact res_bound hv hm hw hIH _ rfl (by simp [hρA]) _ (hcount ρA (by simp [hρA]))
    · show coverValue (transversals (V \ ρB.support) (restrictCNF F ρB)) r q ≤
        ω * p ^ (V \ ρB.support).card
      exact res_bound hv hm hw hIH _ rfl (by simp [hρB]) _
        (hcount ρB (by simp [hρB, Finset.pair_comm]))
