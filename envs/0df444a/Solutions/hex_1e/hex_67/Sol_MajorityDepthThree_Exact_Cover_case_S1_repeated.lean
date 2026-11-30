-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.case_S1_repeated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:44.583975+00:00
-- url     : https://prove2.me/submissions/03cb5c13-bb35-4121-95d6-238396c4169f

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
import Theorems.hex_a8.hex_36.Thm_MajorityDepthThree_Exact_Cover_compatible_of_hits
import Theorems.hex_e3.hex_53.Thm_MajorityDepthThree_Exact_Cover_restrict_IH
import Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
import Theorems.hex_4f.hex_9b.Thm_MajorityDepthThree_Exact_Cover_unit_bound

set_option autoImplicit false

namespace MajorityDepthThree.Exact.S1AAux


variable {α : Type} [DecidableEq α]

/-- restriction with given positive and negative parts and no extra clauses -/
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

theorem mem_restrict {V : Finset α} (F : CNF α) (ρ : Restriction V) (x : Clause α) (hx : x ∈ F)
    (h1 : Disjoint x.1 ρ.pos) (h2 : Disjoint x.2 ρ.neg) :
    (x.1 \ ρ.support, x.2 \ ρ.support) ∈ restrictCNF F ρ := by
  unfold restrictCNF
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h1, h2⟩, rfl⟩

theorem restrict_cases {V : Finset α} (F : CNF α) (ρ : Restriction V) (y : Clause α)
    (hy : y ∈ restrictCNF F ρ) :
    (∃ x ∈ F, Disjoint x.1 ρ.pos ∧ Disjoint x.2 ρ.neg ∧ y = (x.1 \ ρ.support, x.2 \ ρ.support))
      ∨ y ∈ ρ.extra := by
  unfold restrictCNF at hy
  rcases Finset.mem_union.mp hy with h | h
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
    exact Or.inl ⟨x, hx, h1, h2, rfl⟩
  · exact Or.inr h

theorem restrict_valid_mono_width {V : Finset α} (F : CNF α) (hv : ValidCNF V F)
    (hm : Monotone F) (hw : Width 3 F) (ρ : Restriction V) (he : ρ.extra = ∅) :
    ValidCNF (V \ ρ.support) (restrictCNF F ρ) ∧ Monotone (restrictCNF F ρ) ∧
      Width 3 (restrictCNF F ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases restrict_cases F ρ y hy with ⟨x, hx, -, -, rfl⟩ | h
    · obtain ⟨h1, h2, h3⟩ := hv x hx
      refine ⟨Finset.sdiff_subset_sdiff h1 le_rfl, Finset.sdiff_subset_sdiff h2 le_rfl, ?_⟩
      exact Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset h3)
    · rw [he] at h; simp at h
  · intro y hy
    rcases restrict_cases F ρ y hy with ⟨x, hx, -, -, rfl⟩ | h
    · simp [hm x hx]
    · rw [he] at h; simp at h
  · intro y hy
    rcases restrict_cases F ρ y hy with ⟨x, hx, -, -, rfl⟩ | h
    · have := hw x hx
      unfold Clause.width at *
      have a1 := Finset.card_le_card (Finset.sdiff_subset (s := x.1) (t := ρ.support))
      have a2 := Finset.card_le_card (Finset.sdiff_subset (s := x.2) (t := ρ.support))
      simp only at *
      omega
    · rw [he] at h; simp at h

theorem ih_mono {n m : ℕ} (h : CoverIH α n) (hmn : m ≤ n) : CoverIH α m :=
  fun V F hV => h V F (lt_of_lt_of_le hV hmn)

/-- transversal meets each monotone clause -/
theorem trans_meets {V : Finset α} {F : CNF α} (hm : Monotone F) {S : Finset α}
    (hS : S ∈ transversals V F) {c : Clause α} (hc : c ∈ F) : ∃ x ∈ c.1, x ∈ S := by
  classical
  unfold transversals at hS
  have h := (Finset.mem_filter.mp hS).2 c hc
  rcases h with h | h
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hx).1⟩
  · rw [hm c hc] at h; simp at h

theorem trans_sub {V : Finset α} {F : CNF α} {S : Finset α}
    (hS : S ∈ transversals V F) : S ⊆ V := by
  classical
  unfold transversals at hS
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1

/-- compatibility via private variables -/
theorem compat_priv {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (he : ρ.extra = ∅) (S : Finset α) (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S) (hpriv : ∀ c ∈ F, Disjoint c.1 ρ.pos → ∀ x ∈ c.1, x ∈ S → x ∉ ρ.neg) :
    Compatible (transversals V F) ρ S := by
  apply Cover.compatible_of_hits V F hv hm ρ S hS hpos
  · intro c hc hd
    obtain ⟨x, hx, hxS⟩ := trans_meets hm hS hc
    refine ⟨x, hx, hxS, ?_⟩
    unfold Restriction.support
    intro hx'
    rcases Finset.mem_union.mp hx' with h | h
    · exact Finset.disjoint_left.mp hd hx h
    · exact hpriv c hc hd x hx hxS h
  · intro c hc; rw [he] at hc; simp at hc

theorem compat_strong {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (ρ : Restriction V) (he : ρ.extra = ∅) (S : Finset α) (hS : S ∈ transversals V F)
    (hpos : ρ.pos ⊆ S) (hneg : Disjoint S ρ.neg) :
    Compatible (transversals V F) ρ S :=
  compat_priv F hv hm ρ he S hS hpos (fun _ _ _ x _ hxS hxn => Finset.disjoint_left.mp hneg hxS hxn)

theorem cov_sub {k : ℕ} (P : Fin k → Prop) {inst : DecidablePred P}
    (g : Fin k → ℝ) (hg : ∀ i, 0 ≤ g i) (J : Finset (Fin k)) (hJ : ∀ i ∈ J, P i) :
    ∑ i ∈ J, g i ≤ ∑ i ∈ Finset.univ.filter P, g i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ i hi⟩
  · intro i _ _; exact hg i

theorem tc_ge {G : CNF α} (E : Finset (Clause α)) (hE : E ⊆ G) (hw : ∀ e ∈ E, e.width = 2) :
    E.card ≤ twoClauseCount G := by
  unfold twoClauseCount
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨hE he, hw e he⟩

theorem budget_le_of {k : ℕ} (G : CNF α) (h : k ≤ twoClauseCount G) :
    coverBudget (twoClauseCount G) ≤ coverBudget k :=
  (Cover.constants).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ h

theorem p_pos' : 0 < p := (Cover.constants).2.2.2.2.2.1

theorem res_le {V : Finset α} (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (ρ : Restriction V) (he : ρ.extra = ∅)
    (hne : ρ.support.Nonempty) (k : ℕ) (hk : k ≤ twoClauseCount (restrictCNF F ρ)) :
    coverValue (transversals (V \ ρ.support) (restrictCNF F ρ)) r q ≤
      coverBudget k * p ^ (V \ ρ.support).card := by
  refine le_trans (Cover.restrict_IH V F hv hm hw hIH ρ hne ?_ ?_) ?_
  · rw [he]; intro c hc; simp at hc
  · rw [he]; intro c hc; simp at hc
  · exact mul_le_mul_of_nonneg_right (budget_le_of _ hk) (pow_nonneg p_pos'.le _)

theorem budget_le_one (k : ℕ) : coverBudget k ≤ 1 :=
  ((Cover.constants).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k).2

theorem pair_width {x y : α} (h : x ≠ y) : Clause.width (({x, y} : Finset α), (∅ : Finset α)) = 2 := by
  unfold Clause.width; simp [Finset.card_pair h]

theorem valid_shrink {W I : Finset α} {G : CNF α} (hv : ValidCNF W G)
    (h : ∀ y ∈ G, Disjoint y.1 I ∧ Disjoint y.2 I) : ValidCNF (W \ I) G := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := hv y hy
  exact ⟨Finset.subset_sdiff.mpr ⟨h1, (h y hy).1⟩, Finset.subset_sdiff.mpr ⟨h2, (h y hy).2⟩, h3⟩

theorem card_sdiff_lt {V T : Finset α} {x : α} (hx : x ∈ V) (hxT : x ∈ T) :
    (V \ T).card < V.card :=
  Finset.card_lt_card ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hx)).2 hxT⟩

theorem q_pow_ge (k : ℕ) (hk : k ≤ 2) : q ^ 2 ≤ q ^ k := by
  obtain ⟨-, -, -, -, hq0, -, -, -, hqu, -⟩ := Cover.constants
  exact pow_le_pow_of_le_one hq0.le (by linarith) hk


theorem rep_ext {V : Finset α} (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F)
    (e0 : Clause α) (he0 : e0 ∈ F) (hae0 : a ∈ e0.1) (hbe0 : b ∉ e0.1) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  have haV : a ∈ V := (hv _ h1).1 (by simp)
  have hsub : ({a} : Finset α) ⊆ V := by simpa using haV
  let ρ0 := mkR V {a} ∅ hsub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  let ρ1 := mkR V ∅ {a} (Finset.empty_subset _) hsub (Finset.disjoint_empty_left _)
  have K := Cover.constants
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, -⟩ := Cover.constants
  have hc3 : c₃ = r := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have key := Cover.restriction_cover_bound V F hv ![ρ0, ρ1] ![1, 1] ![1, c₃]
    (by intro i; fin_cases i <;> simp) ?cov ?res
  · refine le_trans key (le_of_eq ?_)
    simp [Fin.sum_univ_two, ρ0, ρ1, hc3]
    rw [hrq]; ring
  case cov =>
    intro S hS
    have gnn : ∀ i, 0 ≤ ![(1:ℝ), 1] i * q ^ (S ∩ (![ρ0, ρ1] i).neg).card :=
      fun i => mul_nonneg (by fin_cases i <;> simp) (pow_nonneg hq0.le _)
    by_cases ha : a ∈ S
    · refine le_trans ?_ (cov_sub _ _ gnn {0} ?_)
      · simp [ρ0]
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        exact compat_strong F hv hm ρ0 rfl S hS (by simpa [ρ0] using ha) (by simp [ρ0])
    · refine le_trans ?_ (cov_sub _ _ gnn {1} ?_)
      · simp [ρ1, ha]
      · intro i hi
        rw [Finset.mem_singleton] at hi; subst hi
        exact compat_strong F hv hm ρ1 rfl S hS (by simp [ρ1]) (by simpa [ρ1] using ha)
  case res =>
    intro i
    fin_cases i
    · have := res_le F hv hm hw hIH ρ0 rfl (by simp [ρ0]) 0 (Nat.zero_le _)
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine le_trans this ?_
      exact mul_le_mul_of_nonneg_right (budget_le_one 0) (pow_nonneg hp0.le _)
    · have hk : 3 ≤ twoClauseCount (restrictCNF F ρ1) := by
        have m1 := mem_restrict F ρ1 _ h1 (by simp [ρ1]) (by simp [ρ1])
        have m2 := mem_restrict F ρ1 _ h2 (by simp [ρ1]) (by simp [ρ1])
        have m3 := mem_restrict F ρ1 e0 he0 (by simp [ρ1]) (by rw [hm e0 he0]; simp)
        have e1 : ({a, b, c} : Finset α) \ ρ1.support = {b, c} := by
          ext y; simp [ρ1]; constructor
          · rintro ⟨h | h | h, hy⟩ <;> simp_all
          · rintro (h | h) <;> subst h <;> simp_all [eq_comm]
        have e2 : ({a, b, d} : Finset α) \ ρ1.support = {b, d} := by
          ext y; simp [ρ1]; constructor
          · rintro ⟨h | h | h, hy⟩ <;> simp_all
          · rintro (h | h) <;> subst h <;> simp_all [eq_comm]
        have hw2 : (e0.1 \ ρ1.support).card = 2 := by
          have : e0.1 \ ρ1.support = e0.1.erase a := by
            ext y; simp [ρ1, and_comm]
          rw [this, Finset.card_erase_of_mem hae0, h3 e0 he0]
        have hb3 : b ∉ e0.1 \ ρ1.support := fun h => hbe0 (Finset.mem_sdiff.mp h).1
        simp only [e1, e2, Finset.empty_sdiff] at m1 m2
        have hcard : ({(({b, c} : Finset α), (∅ : Finset α)), (({b, d} : Finset α), (∅ : Finset α)),
            (e0.1 \ ρ1.support, e0.2 \ ρ1.support)} : Finset (Clause α)).card = 3 := by
          apply Finset.card_eq_three.mpr
          refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
          · intro h; have := congrArg (fun z : Clause α => c ∈ z.1) h; simp [hbc.symm, hcd] at this
          · intro h; have := congrArg (fun z : Clause α => b ∈ z.1) h; simp [hb3] at this
          · intro h; have := congrArg (fun z : Clause α => b ∈ z.1) h; simp [hb3] at this
        rw [← hcard]
        apply tc_ge
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact pair_width hbc
          · exact pair_width hbd
          · unfold Clause.width; simp [hw2, hm e0 he0]
      have := res_le F hv hm hw hIH ρ1 rfl (by simp [ρ1]) 3 hk
      have hb3 : coverBudget 3 = c₃ := K.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 3 le_rfl
      simpa [hb3] using this

theorem rep_tied {V : Finset α} (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F)
    (htied : ∀ e ∈ F, (a ∈ e.1 ↔ b ∈ e.1)) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  have haV : a ∈ V := (hv _ h1).1 (by simp)
  have hbV : b ∈ V := (hv _ h1).1 (by simp)
  have sa : ({a} : Finset α) ⊆ V := by simpa using haV
  have sb : ({b} : Finset α) ⊆ V := by simpa using hbV
  have sab : ({a, b} : Finset α) ⊆ V := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  let ρ1 := mkR V {a} {b} sa sb (by simp [hab])
  let ρ2 := mkR V {b} {a} sb sa (by simp [hab.symm])
  let ρ3 := mkR V ∅ {a, b} (Finset.empty_subset _) sab (Finset.disjoint_empty_left _)
  obtain ⟨hq2, hpq, hrq, hrp, hq0, hp0, hr0, hql, hqu, -⟩ := Cover.constants
  have key := Cover.restriction_cover_bound V F hv ![ρ1, ρ2, ρ3] ![1, 1, 1] ![1, 1, 1 / 4]
    (by intro i; fin_cases i <;> simp) ?cov ?res
  · refine le_trans key ?_
    have hsum : (∑ i, ![(1:ℝ), 1, 1] i * ![(1:ℝ), 1, 1 / 4] i *
        (1 / 2 : ℝ) ^ (![ρ1, ρ2, ρ3] i).pos.card * q ^ (![ρ1, ρ2, ρ3] i).neg.card) =
        q + q ^ 2 / 4 := by
      simp [Fin.sum_univ_three, ρ1, ρ2, ρ3, Finset.card_pair hab]; ring
    rw [hsum, hq2]
    have hpn : 0 < p ^ V.card := pow_pos hp0 _
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hpn.le) (by rw [one_mul])
    linarith
  case cov =>
    classical
    intro S hS
    have gnn : ∀ i, 0 ≤ ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρ1, ρ2, ρ3] i).neg).card :=
      fun i => mul_nonneg (by fin_cases i <;> simp) (pow_nonneg hq0.le _)
    have one : ∀ i : Fin 3, (![ρ1, ρ2, ρ3] i).pos ⊆ S → Disjoint S (![ρ1, ρ2, ρ3] i).neg →
        1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (![ρ1, ρ2, ρ3] i) S),
          ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρ1, ρ2, ρ3] i).neg).card := by
      intro i hi hd
      refine le_trans ?_ (cov_sub _ _ gnn {i} ?_)
      · rw [Finset.sum_singleton, Finset.disjoint_iff_inter_eq_empty.mp hd]
        fin_cases i <;> simp
      · intro k hk; rw [Finset.mem_singleton] at hk; rw [hk]
        exact compat_strong F hv hm _ (by fin_cases i <;> rfl) S hS hi hd
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · -- both: ρ1 and ρ2 each contribute q
      have c1 : Compatible (transversals V F) ρ1 S := by
        apply compat_priv F hv hm ρ1 rfl S hS (by simpa [ρ1] using ha)
        intro cl hcl hd x hx _ hxn
        simp only [ρ1, mkR_pos, mkR_neg, Finset.mem_singleton,
          Finset.disjoint_singleton_right] at hd hxn
        subst hxn
        exact hd ((htied cl hcl).mpr hx)
      have c2 : Compatible (transversals V F) ρ2 S := by
        apply compat_priv F hv hm ρ2 rfl S hS (by simpa [ρ2] using hb)
        intro cl hcl hd x hx _ hxn
        simp only [ρ2, mkR_pos, mkR_neg, Finset.mem_singleton,
          Finset.disjoint_singleton_right] at hd hxn
        subst hxn
        exact hd ((htied cl hcl).mp hx)
      have hge : ∀ i, q ^ 2 ≤ ![(1:ℝ), 1, 1] i * q ^ (S ∩ (![ρ1, ρ2, ρ3] i).neg).card := by
        intro i
        have hle : (S ∩ (![ρ1, ρ2, ρ3] i).neg).card ≤ 2 := by
          refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
          fin_cases i <;> simp [ρ1, ρ2, ρ3, Finset.card_le_two]
        fin_cases i <;> simpa using q_pow_ge _ hle
      refine le_trans ?_ (cov_sub _ _ gnn {0, 1} ?_)
      · rw [Finset.sum_pair (by decide)]
        have := hge 0; have := hge 1; linarith
      · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact c1
        · exact c2
    · exact one 0 (by simpa [ρ1] using ha) (by simp [ρ1, hb])
    · exact one 1 (by simpa [ρ2] using hb) (by simp [ρ2, ha])
    · exact one 2 (by simp [ρ3]) (by simp [ρ3, ha, hb])
  case res =>
    intro i
    fin_cases i
    · have := res_le F hv hm hw hIH ρ1 rfl (by simp [ρ1]) 0 (Nat.zero_le _)
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine le_trans this ?_
      exact mul_le_mul_of_nonneg_right (budget_le_one 0) (pow_nonneg hp0.le _)
    · have := res_le F hv hm hw hIH ρ2 rfl (by simp [ρ2]) 0 (Nat.zero_le _)
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine le_trans this ?_
      exact mul_le_mul_of_nonneg_right (budget_le_one 0) (pow_nonneg hp0.le _)
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      obtain ⟨hv3, hm3, hw3⟩ := restrict_valid_mono_width F hv hm hw ρ3 rfl
      have ec : ({a, b, c} : Finset α) \ ρ3.support = {c} := by
        ext y; simp [ρ3]; constructor
        · rintro ⟨h | h | h, hy⟩ <;> simp_all
        · rintro rfl; simp_all [eq_comm]
      have ed : ({a, b, d} : Finset α) \ ρ3.support = {d} := by
        ext y; simp [ρ3]; constructor
        · rintro ⟨h | h | h, hy⟩ <;> simp_all
        · rintro rfl; simp_all [eq_comm]
      have hU : ∀ x ∈ ({c, d} : Finset α), (({x} : Finset α), (∅ : Finset α)) ∈ restrictCNF F ρ3 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · have := mem_restrict F ρ3 _ h1 (by simp [ρ3]) (by simp [ρ3])
          simpa [ec] using this
        · have := mem_restrict F ρ3 _ h2 (by simp [ρ3]) (by simp [ρ3])
          simpa [ed] using this
      have hcV : c ∈ V := (hv _ h1).1 (by simp)
      have hb : coverValue (transversals ((V \ ρ3.support) \ {c, d})
          ((restrictCNF F ρ3).filter (fun e => Disjoint e.1 {c, d}))) r q ≤
          1 * p ^ ((V \ ρ3.support) \ {c, d}).card := by
        have hlt : ((V \ ρ3.support) \ {c, d}).card < V.card :=
          lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
            (card_sdiff_lt haV (by simp [ρ3]))
        have hvf : ValidCNF (V \ ρ3.support) ((restrictCNF F ρ3).filter (fun e => Disjoint e.1 {c, d})) :=
          fun y hy => hv3 y (Finset.mem_filter.mp hy).1
        have hv' : ValidCNF ((V \ ρ3.support) \ {c, d})
            ((restrictCNF F ρ3).filter (fun e => Disjoint e.1 {c, d})) :=
          valid_shrink hvf (fun y hy => ⟨(Finset.mem_filter.mp hy).2,
            by rw [hm3 y (Finset.mem_filter.mp hy).1]; exact Finset.disjoint_empty_left _⟩)
        refine le_trans (hIH _ _ hlt hv' (fun y hy => hm3 y (Finset.mem_filter.mp hy).1)
          (fun y hy => hw3 y (Finset.mem_filter.mp hy).1)) ?_
        exact mul_le_mul_of_nonneg_right (budget_le_one _) (pow_nonneg hp0.le _)
      have := Cover.unit_bound (V \ ρ3.support) {c, d} (restrictCNF F ρ3) hv3 hm3 hU 1 hb
      rw [Finset.card_pair hcd] at this
      refine le_trans this (le_of_eq ?_)
      norm_num

end MajorityDepthThree.Exact.S1AAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.S1AAux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) (a b c d : α) (hdist : [a, b, c, d].Nodup)
    (h1 : (({a, b, c} : Finset α), (∅ : Finset α)) ∈ F)
    (h2 : (({a, b, d} : Finset α), (∅ : Finset α)) ∈ F) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hdist
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hdist
  by_cases hA : ∃ e0 ∈ F, a ∈ e0.1 ∧ b ∉ e0.1
  · obtain ⟨e0, he0, ha0, hb0⟩ := hA
    exact rep_ext F hv hm hw hIH h3 a b c d hab hac had hbc hbd hcd h1 h2 e0 he0 ha0 hb0
  by_cases hB : ∃ e0 ∈ F, b ∈ e0.1 ∧ a ∉ e0.1
  · obtain ⟨e0, he0, hb0, ha0⟩ := hB
    have h1' : (({b, a, c} : Finset α), (∅ : Finset α)) ∈ F := by
      rw [Finset.insert_comm]; exact h1
    have h2' : (({b, a, d} : Finset α), (∅ : Finset α)) ∈ F := by
      rw [Finset.insert_comm]; exact h2
    exact rep_ext F hv hm hw hIH h3 b a c d (fun h => hab h.symm) hbc hbd hac had hcd h1' h2' e0 he0 hb0 ha0
  push Not at hA hB
  exact rep_tied F hv hm hw hIH a b c d hab hac had hbc hbd hcd h1 h2
    (fun e he => ⟨hA e he, hB e he⟩)
