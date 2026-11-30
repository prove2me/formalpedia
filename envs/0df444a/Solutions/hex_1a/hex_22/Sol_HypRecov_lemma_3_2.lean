-- Prove2me | solution 1 for HypRecov.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:38:32.007132+00:00
-- url     : https://prove2.me/submissions/e9ce2c46-6128-4893-a2d9-3c1b43594b9d

import Mathlib
import Definitions.hex_d5.hex_71.Def_HypRecov_inclusionMatrix
import Theorems.hex_a3.hex_0a.Thm_HypRecov_lemma_3_1

open HypRecov

namespace HypRecov.FA

variable {n : ℕ}

/-- The moment `∑_{e ⊇ B} h e`. -/
def mom (h : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ e, if B ⊆ e then h e else 0

/-- `h` is supported on crossing `r`-sets. -/
def Supp (r : ℕ) (S : Finset (Fin n)) (h : Finset (Fin n) → ℝ) : Prop :=
  ∀ e, h e ≠ 0 → e.card = r ∧ IsCrossing S e

/-- All crossing moments of degree `≤ q` vanish. -/
def MomZero (q : ℕ) (S : Finset (Fin n)) (h : Finset (Fin n) → ℝ) : Prop :=
  ∀ B, IsCrossing S B → B.card ≤ q → mom h B = 0

/-- Number of positive entries. -/
noncomputable def npos (h : Finset (Fin n) → ℝ) : ℕ := (Finset.univ.filter (fun e => 0 < h e)).card

lemma isCrossing_compl (S A : Finset (Fin n)) : IsCrossing Sᶜ A ↔ IsCrossing S A := by
  simp only [IsCrossing, Finset.Nonempty, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
    not_not]
  tauto

lemma crossing_mono {S A A' : Finset (Fin n)} (hA : IsCrossing S A) (hAA : A ⊆ A') :
    IsCrossing S A' := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hA
  rw [Finset.mem_inter] at hx
  rw [Finset.mem_sdiff] at hy
  exact ⟨⟨x, Finset.mem_inter.mpr ⟨hAA hx.1, hx.2⟩⟩, ⟨y, Finset.mem_sdiff.mpr ⟨hAA hy.1, hy.2⟩⟩⟩

lemma mom_neg_of (h : Finset (Fin n) → ℝ) (P e0 : Finset (Fin n)) (hP : P ⊆ e0) (h0 : h e0 < 0)
    (hall : ∀ e, P ⊆ e → h e ≤ 0) : mom h P < 0 := by
  unfold mom
  calc (∑ e, if P ⊆ e then h e else 0) < ∑ _e : Finset (Fin n), (0:ℝ) := by
        apply Finset.sum_lt_sum
        · intro e _
          split_ifs with he
          exacts [hall e he, le_rfl]
        · exact ⟨e0, Finset.mem_univ _, by simp [hP, h0]⟩
    _ = 0 := by simp

lemma mom_neg (h : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : mom (-h) B = - mom h B := by
  unfold mom
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

lemma supp_neg {r : ℕ} {S : Finset (Fin n)} {h : Finset (Fin n) → ℝ} (hs : Supp r S h) :
    Supp r S (-h) := fun e he => hs e (by simpa using he)

lemma momZero_neg {q : ℕ} {S : Finset (Fin n)} {h : Finset (Fin n) → ℝ} (hm : MomZero q S h) :
    MomZero q S (-h) := fun B hB hc => by rw [mom_neg, hm B hB hc, neg_zero]

lemma pair_card_le (x y : Fin n) : ({x, y} : Finset (Fin n)).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

lemma exists_pos {r : ℕ} {S : Finset (Fin n)} {h : Finset (Fin n) → ℝ} (hs : Supp r S h)
    (hm : MomZero 2 S h) (hne : h ≠ 0) : ∃ e, 0 < h e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e0, he0⟩ : ∃ e, h e ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  have hneg : h e0 < 0 := lt_of_le_of_ne (hcon e0) he0
  obtain ⟨-, ⟨s, hs1⟩, ⟨t, ht1⟩⟩ := hs e0 he0
  rw [Finset.mem_inter] at hs1
  rw [Finset.mem_sdiff] at ht1
  have hcr : IsCrossing S {s, t} := ⟨⟨s, by simp [hs1.2]⟩, ⟨t, by simp [ht1.2]⟩⟩
  have h1 := hm _ hcr (pair_card_le s t)
  have hlt := mom_neg_of h {s, t} e0
    (by intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hs1.1, ht1.1]) hneg
    (fun e _ => hcon e)
  linarith

/-- Degree-two case: at least two positive entries. -/
lemma two_le_npos {r : ℕ} {S : Finset (Fin n)} {h : Finset (Fin n) → ℝ} (hs : Supp r S h)
    (hm : MomZero 2 S h) (hne : h ≠ 0) : 2 ≤ npos h := by
  by_contra hlt
  push Not at hlt
  obtain ⟨ep, hep⟩ := exists_pos hs hm hne
  obtain ⟨en, hen⟩ := exists_pos (supp_neg hs) (momZero_neg hm) (neg_ne_zero.mpr hne)
  simp only [Pi.neg_apply, neg_pos] at hen
  have huniq : ∀ e, 0 < h e → e = ep := by
    intro e he
    have hle : npos h ≤ 1 := by omega
    exact Finset.card_le_one.mp hle e (by simp [he]) ep (by simp [hep])
  have hsub : en ⊆ ep := by
    intro x hx
    obtain ⟨-, ⟨s, hs1⟩, ⟨t, ht1⟩⟩ := hs en hen.ne
    rw [Finset.mem_inter] at hs1
    rw [Finset.mem_sdiff] at ht1
    obtain ⟨y, hy, hcr⟩ : ∃ y ∈ en, IsCrossing S {x, y} := by
      by_cases hxS : x ∈ S
      · exact ⟨t, ht1.1, ⟨x, by simp [hxS]⟩, ⟨t, by simp [ht1.2]⟩⟩
      · exact ⟨s, hs1.1, ⟨s, by simp [hs1.2]⟩, ⟨x, by simp [hxS]⟩⟩
    have h0 := hm _ hcr (pair_card_le x y)
    by_contra hxp
    have hPsub : ¬ ({x, y} : Finset (Fin n)) ⊆ ep := fun hh => hxp (hh (by simp))
    have := mom_neg_of h {x, y} en
      (by intro z hz; simp at hz; rcases hz with rfl | rfl; exacts [hx, hy]) hen
      (fun e he => by
        by_contra hpos
        push Not at hpos
        exact hPsub (by rwa [huniq e hpos] at he))
    linarith
  have hcard : en.card = ep.card := by rw [(hs en hen.ne).1, (hs ep hep.ne').1]
  have := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [this] at hen
  linarith

/-- Bijection between Boolean vectors and finite sets. -/
def boolEquiv : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i => x i = true)
  invFun e i := decide (i ∈ e)
  left_inv := by intro x; funext i; simp
  right_inv := by intro e; ext i; simp

lemma prod_ind_eq (x : Fin n → Bool) (B : Finset (Fin n)) :
    (∏ i ∈ B, (if x i then (1:ℝ) else 0)) = if B ⊆ boolEquiv x then 1 else 0 := by
  by_cases hsub : B ⊆ boolEquiv x
  · rw [if_pos hsub]
    apply Finset.prod_eq_one
    intro i hi
    have := hsub hi
    simp [boolEquiv] at this
    simp [this]
  · rw [if_neg hsub]
    rw [Finset.not_subset] at hsub
    obtain ⟨i, hi, hni⟩ := hsub
    apply Finset.prod_eq_zero hi
    simp [boolEquiv] at hni
    simp [hni]

/-- The inductive step (`q ≥ 3`), with a splitting vertex `v ∈ S`. -/
lemma step {r q : ℕ} (hq : 3 ≤ q) {S : Finset (Fin n)} {h : Finset (Fin n) → ℝ}
    (IH : ∀ (S : Finset (Fin n)) (h : Finset (Fin n) → ℝ), Supp r S h → MomZero (q - 1) S h →
      h ≠ 0 → 2 ^ (q - 2) ≤ npos h)
    (hs : Supp r S h) (hm : MomZero q S h) (v : Fin n) (hv : v ∈ S)
    (a b : Finset (Fin n)) (ha : 0 < h a) (hb : 0 < h b) (hva : v ∈ a) (hvb : v ∉ b) :
    2 ^ (q - 1) ≤ npos h := by
  classical
  -- the part avoiding `v`
  set h0 : Finset (Fin n) → ℝ := fun e => if v ∈ e then 0 else h e with hh0
  have hs0 : Supp r S h0 := by
    intro e he
    apply hs e
    intro hz
    apply he
    simp [hh0, hz]
  have hm0 : MomZero (q - 1) S h0 := by
    intro B hB hcard
    have e1 : mom h0 B = mom h B - mom h (insert v B) := by
      unfold mom
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [hh0, Finset.insert_subset_iff]
      by_cases hB' : B ⊆ e <;> by_cases hve : v ∈ e <;> simp [hB', hve]
    rw [e1, hm B hB (by omega), hm (insert v B) (crossing_mono hB (Finset.subset_insert _ _))
      ((Finset.card_insert_le _ _).trans (by omega))]
    simp
  have hne0 : h0 ≠ 0 := by
    intro hz
    have := congrFun hz b
    simp [hh0, hvb] at this
    linarith
  have c0 := IH S h0 hs0 hm0 hne0
  -- the part through `v`, weighted by `|e ∩ T|`
  set ν : Finset (Fin n) → ℝ := fun e => if v ∈ e then ((e \ S).card : ℝ) * h e else 0 with hν
  have hνpos : ∀ e, 0 < ν e ↔ v ∈ e ∧ 0 < h e := by
    intro e
    by_cases hve : v ∈ e
    · simp only [hν, hve, if_true, true_and]
      constructor
      · intro hp
        by_contra hneg
        push Not at hneg
        have : ((e \ S).card : ℝ) * h e ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        linarith
      · intro hp
        have hcr := (hs e hp.ne').2
        have : (0:ℝ) < (e \ S).card := by exact_mod_cast hcr.2.card_pos
        positivity
    · simp [hν, hve]
  have hνmom : ∀ B : Finset (Fin n), B.card ≤ q - 2 →
      ∑ e, ν e * (if B ⊆ e then 1 else 0) = 0 := by
    intro B hB
    have key : ∀ e, ν e * (if B ⊆ e then 1 else 0) =
        ∑ u, if u ∈ S then 0 else (if insert u (insert v B) ⊆ e then h e else 0) := by
      intro e
      by_cases hve : v ∈ e
      · by_cases hBe : B ⊆ e
        · have : ∀ u, (if u ∈ S then (0:ℝ) else
              (if insert u (insert v B) ⊆ e then h e else 0)) =
              if u ∈ e \ S then h e else 0 := by
            intro u
            by_cases huS : u ∈ S <;> by_cases hue : u ∈ e <;>
              simp [huS, hue, Finset.insert_subset_iff, hve, hBe]
          rw [Finset.sum_congr rfl (fun u _ => this u), Fintype.sum_ite_mem, Finset.sum_const,
            nsmul_eq_mul]
          simp [hν, hve, hBe]
        · have : ∀ u, (if u ∈ S then (0:ℝ) else
              (if insert u (insert v B) ⊆ e then h e else 0)) = 0 := by
            intro u
            simp [Finset.insert_subset_iff, hBe]
          rw [Finset.sum_congr rfl (fun u _ => this u)]
          simp [hBe]
      · have : ∀ u, (if u ∈ S then (0:ℝ) else
            (if insert u (insert v B) ⊆ e then h e else 0)) = 0 := by
          intro u
          simp [Finset.insert_subset_iff, hve]
        rw [Finset.sum_congr rfl (fun u _ => this u)]
        simp [hν, hve]
    rw [Finset.sum_congr rfl (fun e _ => key e), Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    by_cases huS : u ∈ S
    · simp [huS]
    · simp only [huS, if_false]
      have hcr : IsCrossing S (insert u (insert v B)) :=
        ⟨⟨v, by simp [hv]⟩, ⟨u, by simp [huS]⟩⟩
      exact hm _ hcr (by
        have h1 := Finset.card_insert_le u (insert v B)
        have h2 := Finset.card_insert_le v B
        omega)
  set μ : (Fin n → Bool) → ℝ := fun x => ν (boolEquiv x) with hμ
  have hμne : μ ≠ 0 := by
    intro hz
    have := congrFun hz (boolEquiv.symm a)
    simp only [hμ, Equiv.apply_symm_apply, Pi.zero_apply] at this
    have := (hνpos a).2 ⟨hva, ha⟩
    linarith
  have hμmom : ∀ B : Finset (Fin n), B.card ≤ q - 2 →
      ∑ x, μ x * ∏ i ∈ B, (if x i then (1:ℝ) else 0) = 0 := by
    intro B hB
    rw [Fintype.sum_equiv boolEquiv _ (fun e => ν e * (if B ⊆ e then 1 else 0))
      (fun x => by rw [prod_ind_eq])]
    exact hνmom B hB
  have c1 := (HypRecov.lemma_3_1 n (q - 2) μ hμne hμmom).1
  have hcount1 : (Finset.univ.filter (fun x => 0 < μ x)).card =
      (Finset.univ.filter (fun e => v ∈ e ∧ 0 < h e)).card := by
    apply Finset.card_equiv boolEquiv
    intro x
    simp [hμ, hνpos]
  have hcount0 : npos h0 = (Finset.univ.filter (fun e => v ∉ e ∧ 0 < h e)).card := by
    unfold npos
    congr 1
    ext e
    by_cases hve : v ∈ e <;> simp [hh0, hve]
  have hsplit : npos h = (Finset.univ.filter (fun e => v ∈ e ∧ 0 < h e)).card +
      (Finset.univ.filter (fun e => v ∉ e ∧ 0 < h e)).card := by
    unfold npos
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun e => 0 < h e)) (fun e => v ∈ e),
      Finset.filter_filter, Finset.filter_filter]
    congr 2 <;> ext e <;> simp [and_comm]
  have hpow : 2 ^ (q - 1) = 2 ^ (q - 2) + 2 ^ (q - 2) := by
    have : q - 1 = (q - 2) + 1 := by omega
    rw [this, pow_succ]
    ring
  omega

/-- Main induction (moment form). -/
lemma main (r : ℕ) : ∀ q, 2 ≤ q → ∀ (S : Finset (Fin n)) (h : Finset (Fin n) → ℝ),
    Supp r S h → MomZero q S h → h ≠ 0 → 2 ^ (q - 1) ≤ npos h := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    intro S h hs hm hne
    simpa using two_le_npos hs hm hne
  | succ q hq ih =>
    intro S h hs hm hne
    have hm2 : MomZero 2 S h := fun B hB hc => hm B hB (by omega)
    have h2 := two_le_npos hs hm2 hne
    obtain ⟨e1, he1, e2, he2, hne12⟩ := (Finset.one_lt_card (s := Finset.univ.filter (fun e => 0 < h e))).mp
      (by unfold npos at h2; omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    obtain ⟨a, b, ha, hb, v, hva, hvb⟩ : ∃ a b, 0 < h a ∧ 0 < h b ∧ ∃ v, v ∈ a ∧ v ∉ b := by
      by_cases h12 : e1 ⊆ e2
      · have : ¬ e2 ⊆ e1 := fun h21 => hne12 (Finset.Subset.antisymm h12 h21)
        obtain ⟨v, hv1, hv2⟩ := Finset.not_subset.mp this
        exact ⟨e2, e1, he2, he1, v, hv1, hv2⟩
      · obtain ⟨v, hv1, hv2⟩ := Finset.not_subset.mp h12
        exact ⟨e1, e2, he1, he2, v, hv1, hv2⟩
    have IH' : ∀ (S : Finset (Fin n)) (h : Finset (Fin n) → ℝ), Supp r S h →
        MomZero (q + 1 - 1) S h → h ≠ 0 → 2 ^ (q + 1 - 2) ≤ npos h := by
      have e1 : q + 1 - 1 = q := by omega
      have e2 : q + 1 - 2 = q - 1 := by omega
      rw [e1, e2]
      exact ih
    by_cases hvS : v ∈ S
    · exact step (by omega) IH' hs hm v hvS a b ha hb hva hvb
    · have hs' : Supp r Sᶜ h := fun e he => by
        rw [isCrossing_compl]
        exact hs e he
      have hm' : MomZero (q + 1) Sᶜ h := fun B hB hc => hm B ((isCrossing_compl S B).mp hB) hc
      exact step (by omega) IH' hs' hm' v (Finset.mem_compl.mpr hvS) a b ha hb hva hvb

/-- From vanishing top-degree crossing moments to all lower degrees. -/
lemma mom_all {r q : ℕ} (hqr : q ≤ r) {S : Finset (Fin n)} {h : Finset (Fin n) → ℝ}
    (hs : Supp r S h) (htop : ∀ A, IsCrossing S A → A.card = q → mom h A = 0) :
    MomZero q S h := by
  classical
  have key : ∀ k, ∀ B, IsCrossing S B → B.card + k = q → mom h B = 0 := by
    intro k
    induction k with
    | zero => intro B hB hc; exact htop B hB (by omega)
    | succ k ih =>
      intro B hB hc
      have iden : mom h B * ((r:ℝ) - B.card) =
          ∑ u, if u ∈ B then 0 else mom h (insert u B) := by
        have r1 : ∀ u, (if u ∈ B then 0 else mom h (insert u B)) =
            ∑ e, if u ∉ B ∧ insert u B ⊆ e then h e else 0 := by
          intro u
          by_cases hu : u ∈ B <;> simp [hu, mom]
        rw [Finset.sum_congr rfl (fun u _ => r1 u), Finset.sum_comm, mom, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        by_cases hBe : B ⊆ e
        · have r2 : ∀ u, (if u ∉ B ∧ insert u B ⊆ e then h e else 0) =
              if u ∈ e \ B then h e else 0 := by
            intro u
            by_cases hu : u ∈ B <;> by_cases hue : u ∈ e <;>
              simp [hu, hue, Finset.insert_subset_iff, hBe]
          rw [Finset.sum_congr rfl (fun u _ => r2 u), Fintype.sum_ite_mem, Finset.sum_const,
            nsmul_eq_mul, if_pos hBe]
          by_cases hhe : h e = 0
          · simp [hhe]
          · have hc := (hs e hhe).1
            have h3 := Finset.card_sdiff_add_card_eq_card hBe
            have : ((e \ B).card : ℝ) = r - B.card := by
              rw [← hc, ← h3]
              push_cast
              ring
            rw [this]
            ring
        · rw [if_neg hBe, zero_mul]
          symm
          apply Finset.sum_eq_zero
          intro u _
          rw [if_neg]
          rintro ⟨-, hh⟩
          exact hBe ((Finset.subset_insert _ _).trans hh)
      have rhs0 : (∑ u, if u ∈ B then (0:ℝ) else mom h (insert u B)) = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        by_cases hu : u ∈ B
        · simp [hu]
        · rw [if_neg hu]
          exact ih _ (crossing_mono hB (Finset.subset_insert _ _))
            (by rw [Finset.card_insert_of_notMem hu]; omega)
      rw [rhs0] at iden
      have hlt : B.card < r := by omega
      have hlt' : (B.card : ℝ) < r := by exact_mod_cast hlt
      have hne : ((r:ℝ) - B.card) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt')
      exact (mul_eq_zero.mp iden).resolve_right hne
  intro B hB hc
  exact key (q - B.card) B hB (by omega)

end HypRecov.FA

open HypRecov.FA in
theorem solution (n q r : ℕ) (hq : 2 ≤ q) (hqr : q ≤ r) (S : Finset (Fin n))
    (h : {e : Finset (Fin n) // e.card = r ∧ IsCrossing S e} → ℝ) (hne : h ≠ 0)
    (hker : (crossingMatrix n q r S).mulVec h = 0) :
    2 ^ (q - 1) ≤ (Finset.univ.filter (fun e => 0 < h e)).card ∧
      2 ^ (q - 1) ≤ (Finset.univ.filter (fun e => h e < 0)).card := by
  classical
  set H : Finset (Fin n) → ℝ := fun e =>
    if he : e.card = r ∧ IsCrossing S e then h ⟨e, he⟩ else 0 with hH
  have hHval : ∀ e : {e : Finset (Fin n) // e.card = r ∧ IsCrossing S e}, H e.1 = h e := by
    intro e
    simp only [hH, dif_pos e.2]
  have hs : Supp r S H := by
    intro e he
    by_contra hc
    apply he
    simp only [hH]
    rw [dif_neg hc]
  have hHne : H ≠ 0 := by
    intro hz
    apply hne
    funext e
    have := congrFun hz e.1
    rw [hHval] at this
    simpa using this
  have htop : ∀ A, IsCrossing S A → A.card = q → mom H A = 0 := by
    intro A hA hAc
    have hk := congrFun hker ⟨A, hAc, hA⟩
    simp only [Matrix.mulVec, dotProduct, crossingMatrix, Pi.zero_apply] at hk
    rw [← hk]
    unfold mom
    rw [← Fintype.sum_subtype_add_sum_subtype (fun e => e.card = r ∧ IsCrossing S e)]
    rw [Finset.sum_eq_zero (s := Finset.univ)
      (f := fun e : {e : Finset (Fin n) // ¬ (e.card = r ∧ IsCrossing S e)} =>
        if A ⊆ e.1 then H e.1 else 0), add_zero]
    · apply Finset.sum_congr rfl
      intro e _
      rw [hHval]
      split_ifs <;> simp
    · intro e _
      have : H e.1 = 0 := by
        simp only [hH]
        rw [dif_neg e.2]
      simp [this]
  have hm : MomZero q S H := mom_all hqr hs htop
  have hpos := main r q hq S H hs hm hHne
  have hneg := main r q hq S (-H) (supp_neg hs) (momZero_neg hm) (neg_ne_zero.mpr hHne)
  have c1 : (Finset.univ.filter (fun e => 0 < h e)).card = npos H := by
    unfold npos
    apply Finset.card_bij (fun a _ => a.1)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hHval]
      exact ha
    · intro a₁ _ a₂ _ hh
      exact Subtype.ext hh
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hb0 : H b ≠ 0 := hb.ne'
      refine ⟨⟨b, hs b hb0⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hHval]
      exact hb
  have c2 : (Finset.univ.filter (fun e => h e < 0)).card = npos (-H) := by
    unfold npos
    apply Finset.card_bij (fun a _ => a.1)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_pos] at ha ⊢
      rw [hHval]
      exact ha
    · intro a₁ _ a₂ _ hh
      exact Subtype.ext hh
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_pos] at hb
      have hb0 : H b ≠ 0 := hb.ne
      refine ⟨⟨b, hs b hb0⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hHval]
      exact hb
  rw [c1, c2]
  exact ⟨hpos, hneg⟩
