-- Prove2me | solution 1 for TwoSidedPI.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:23:30.543187+00:00
-- url     : https://prove2.me/submissions/d14b985a-3838-40f8-9293-dea1b6b888c5

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Definitions.hex_ce.hex_af.Def_TwoSidedPI_Outcome
import Definitions.hex_95.hex_6a.Def_TwoSidedPI_Algorithm1

open MeasureTheory TwoSidedPI

namespace TwoSidedPI_Lemma3

def trades {B S : Type*} (st : State B S) : List (Offer B S) :=
  st.log.filter (fun o => decide (o.response = Response.trade))

lemma mem_trades {B S : Type*} {st : State B S} {o : Offer B S} :
    o ∈ trades st ↔ o ∈ st.log ∧ o.response = Response.trade := by
  simp [trades]

lemma trades_append_keep {B S : Type*} (st : State B S) (i : B) (j : S) (p : ℝ) :
    (st.log ++ [Offer.mk i j p Response.keep]).filter (fun o => decide (o.response = Response.trade)) =
      trades st := by
  simp [trades]

lemma trades_append_decline {B S : Type*} (st : State B S) (i : B) (j : S) (p : ℝ) :
    (st.log ++ [Offer.mk i j p Response.decline]).filter (fun o => decide (o.response = Response.trade)) =
      trades st := by
  simp [trades]

lemma trades_append_trade {B S : Type*} (st : State B S) (i : B) (j : S) (p : ℝ) :
    (st.log ++ [Offer.mk i j p Response.trade]).filter (fun o => decide (o.response = Response.trade)) =
      trades st ++ [Offer.mk i j p Response.trade] := by
  simp [trades]

lemma step_of_not_nonempty {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : ¬ (st.MBUY.Nonempty ∧ st.MSELL.Nonempty)) :
    step M D rkB rkS b st = st := by
  unfold step
  classical
  exact dif_neg hne

lemma step_of_not_canAdd {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {i : B} (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hcan : ¬ CanAdd M st.AB st.r i) :
    step M D rkB rkS b st = { st with MBUY := st.MBUY.erase i } := by
  subst hi
  unfold step
  classical
  rw [dif_pos hne]
  exact if_neg hcan

lemma step_of_keep {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ}
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (hkeep : p < b (Sum.inr j)) :
    step M D rkB rkS b st =
      { st with AS := insert j st.AS, MSELL := st.MSELL.erase j, r := st.r - 1,
                log := st.log ++ [Offer.mk i j p Response.keep] } := by
  subst hj; subst hi; subst hp
  unfold step
  classical
  rw [dif_pos hne]
  dsimp only
  rw [if_pos hcan, if_pos hkeep]

lemma step_of_trade {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ}
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (hkeep : ¬ p < b (Sum.inr j)) (htrade : p < b (Sum.inl i)) :
    step M D rkB rkS b st =
      { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                log := st.log ++ [Offer.mk i j p Response.trade] } := by
  subst hj; subst hi; subst hp
  unfold step
  classical
  rw [dif_pos hne]
  dsimp only
  rw [if_pos hcan, if_neg hkeep, if_pos htrade]

lemma step_of_decline {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ}
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (hkeep : ¬ p < b (Sum.inr j)) (htrade : ¬ p < b (Sum.inl i)) :
    step M D rkB rkS b st =
      { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] } := by
  subst hj; subst hi; subst hp
  unfold step
  classical
  rw [dif_pos hne]
  dsimp only
  rw [if_pos hcan, if_neg hkeep, if_neg htrade]

structure GoodState {B S : Type*} [DecidableEq S] (b : B ⊕ S → ℝ) (st : State B S) : Prop where
  disjB : Disjoint st.AB st.MBUY
  disjS : Disjoint st.AS st.MSELL
  buyerNodup : ((trades st).map Offer.buyer).Nodup
  sellerNodup : ((trades st).map Offer.seller).Nodup
  abIff : ∀ i : B, i ∈ st.AB ↔ ∃ o ∈ trades st, o.buyer = i
  keepsIff : ∀ j : S, j ∈ st.AS ∪ st.MSELL ↔ ∀ o ∈ trades st, o.seller ≠ j
  tradeBounds : ∀ o ∈ trades st, o.price < b (Sum.inl o.buyer) ∧ b (Sum.inr o.seller) ≤ o.price

lemma goodState_init {B S : Type*} [Fintype B] [Fintype S] [DecidableEq S] (b : B ⊕ S → ℝ) :
    GoodState b (State.init B S) where
  disjB := Finset.disjoint_empty_left _
  disjS := Finset.disjoint_empty_left _
  buyerNodup := by simp [State.init, trades]
  sellerNodup := by simp [State.init, trades]
  abIff := by intro i; simp [State.init, trades]
  keepsIff := by intro j; simp [State.init, trades]
  tradeBounds := by intro o ho; simp [State.init, trades] at ho

lemma pickSeller_mem {B S : Type*} (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (T : Finset S) (h : T.Nonempty) :
    pickSeller D rkS T h ∈ T :=
  (Classical.choose_spec (T.exists_min_image (fun j => toLex (thrS D j, rkS j)) h)).1

lemma pickSeller_min {B S : Type*} (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (T : Finset S) (h : T.Nonempty) {j' : S} (hj' : j' ∈ T) :
    toLex (thrS D (pickSeller D rkS T h), rkS (pickSeller D rkS T h)) ≤
      toLex (thrS D j', rkS j') :=
  (Classical.choose_spec (T.exists_min_image (fun j => toLex (thrS D j, rkS j)) h)).2 j' hj'

lemma pickSeller_eq_of_min {B S : Type*} (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (hrkS : Function.Injective rkS) (T : Finset S) (h : T.Nonempty) (j : S) (hj : j ∈ T)
    (hmin : ∀ j' ∈ T, toLex (thrS D j, rkS j) ≤ toLex (thrS D j', rkS j')) :
    pickSeller D rkS T h = j := by
  have h1 := pickSeller_min D rkS T h hj
  have h2 := hmin (pickSeller D rkS T h) (pickSeller_mem D rkS T h)
  have heq : toLex (thrS D (pickSeller D rkS T h), rkS (pickSeller D rkS T h)) =
      toLex (thrS D j, rkS j) := le_antisymm h1 h2
  have hrk : rkS (pickSeller D rkS T h) = rkS j := congrArg (fun x => (ofLex x).2) heq
  exact hrkS hrk

lemma pickBuyer_mem {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (AB : Finset B) (r : ℕ) (T : Finset B) (h : T.Nonempty) :
    pickBuyer M D rkB AB r T h ∈ T :=
  (Classical.choose_spec (T.exists_max_image (fun i => toLex (thrB M D AB r i, rkB i)) h)).1

lemma pickBuyer_max {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (AB : Finset B) (r : ℕ) (T : Finset B) (h : T.Nonempty) {i' : B} (hi' : i' ∈ T) :
    toLex (thrB M D AB r i', rkB i') ≤
      toLex (thrB M D AB r (pickBuyer M D rkB AB r T h), rkB (pickBuyer M D rkB AB r T h)) :=
  (Classical.choose_spec (T.exists_max_image (fun i => toLex (thrB M D AB r i, rkB i)) h)).2 i' hi'

lemma goodState_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (h : GoodState b st) :
    GoodState b (step M D rkB rkS b st) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i j
    by_cases hcan : CanAdd M st.AB st.r i
    · by_cases hkeep : p < b (Sum.inr j)
      · rw [step_of_keep M D rkB rkS b st hne rfl rfl rfl hcan hkeep]
        have hjM : j ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne.2
        have htr : trades ({ st with
            AS := insert j st.AS, MSELL := st.MSELL.erase j, r := st.r - 1,
            log := st.log ++ [Offer.mk i j p Response.keep] }) = trades st :=
          trades_append_keep st i j p
        refine ⟨h.disjB, ?_, by rw [htr]; exact h.buyerNodup, by rw [htr]; exact h.sellerNodup,
          by intro k; rw [htr]; exact h.abIff k, ?_, by rw [htr]; exact h.tradeBounds⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase j _, Finset.disjoint_of_subset_right (Finset.erase_subset j _) h.disjS⟩
        · intro s
          rw [htr, ← h.keepsIff s]
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hsj : s = pickSeller D rkS st.MSELL hne.2
          · subst hsj; simp [show pickSeller D rkS st.MSELL hne.2 ∈ st.MSELL from hjM]
          · simp [hsj]
      · by_cases htrade : p < b (Sum.inl i)
        · rw [step_of_trade M D rkB rkS b st hne rfl rfl rfl hcan hkeep htrade]
          have hjM : j ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne.2
          have hiM : i ∈ st.MBUY := pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
          have hiAB : i ∉ st.AB := fun hi => Finset.disjoint_left.mp h.disjB hi hiM
          have hjAS : j ∉ st.AS := fun hj => Finset.disjoint_left.mp h.disjS hj hjM
          have htr : trades ({ st with
              AB := insert i st.AB, MBUY := st.MBUY.erase i,
              MSELL := st.MSELL.erase j, log := st.log ++ [Offer.mk i j p Response.trade] }) =
              trades st ++ [Offer.mk i j p Response.trade] := trades_append_trade st i j p
          have hi_not_tr : ∀ o ∈ trades st, o.buyer ≠ i :=
            fun o ho heq => hiAB ((h.abIff i).mpr ⟨o, ho, heq⟩)
          have hj_not_tr : ∀ o ∈ trades st, o.seller ≠ j :=
            (h.keepsIff j).mp (Finset.mem_union_right _ hjM)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase i _, Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB⟩
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset j _) h.disjS
          · rw [htr, List.map_append, List.nodup_append]
            refine ⟨h.buyerNodup, List.nodup_singleton i, ?_⟩
            intro x hx y hy
            simp only [List.mem_map] at hx
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
            rcases hx with ⟨o, ho, rfl⟩
            exact fun heq => hi_not_tr o ho (hy ▸ heq)
          · rw [htr, List.map_append, List.nodup_append]
            refine ⟨h.sellerNodup, List.nodup_singleton j, ?_⟩
            intro x hx y hy
            simp only [List.mem_map] at hx
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
            rcases hx with ⟨o, ho, rfl⟩
            exact fun heq => hj_not_tr o ho (hy ▸ heq)
          · intro k
            rw [htr]
            simp only [Finset.mem_insert, List.mem_append, List.mem_singleton]
            rw [h.abIff k]
            constructor
            · rintro (rfl | ⟨o, ho, rfl⟩)
              · exact ⟨Offer.mk i j p Response.trade, Or.inr rfl, rfl⟩
              · exact ⟨o, Or.inl ho, rfl⟩
            · rintro ⟨o, ho | rfl, rfl⟩
              · exact Or.inr ⟨o, ho, rfl⟩
              · exact Or.inl rfl
          · intro s
            rw [htr]
            simp only [Finset.mem_union, Finset.mem_erase, List.mem_append, List.mem_singleton]
            constructor
            · rintro (hsAS | ⟨hsne, hsM⟩) o (ho | rfl)
              · exact (h.keepsIff s).mp (Finset.mem_union_left _ hsAS) o ho
              · intro heq; dsimp only at heq; exact hjAS (heq ▸ hsAS)
              · exact (h.keepsIff s).mp (Finset.mem_union_right _ hsM) o ho
              · exact fun heq => hsne heq.symm
            · intro hall
              have hsne : s ≠ j := fun heq => hall (Offer.mk i j p Response.trade) (Or.inr rfl) heq.symm
              have hmem := (h.keepsIff s).mpr (fun o ho => hall o (Or.inl ho))
              rcases Finset.mem_union.mp hmem with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨hsne, h2⟩
          · intro o ho
            rw [htr, List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact h.tradeBounds o ho
            · exact ⟨htrade, not_lt.mp hkeep⟩
        · rw [step_of_decline M D rkB rkS b st hne rfl rfl rfl hcan hkeep htrade]
          have htr : trades ({ st with
              MBUY := st.MBUY.erase i,
              log := st.log ++ [Offer.mk i j p Response.decline] }) = trades st :=
            trades_append_decline st i j p
          refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB, h.disjS,
            by rw [htr]; exact h.buyerNodup, by rw [htr]; exact h.sellerNodup,
            by intro k; rw [htr]; exact h.abIff k, by intro s; rw [htr]; exact h.keepsIff s,
            by rw [htr]; exact h.tradeBounds⟩
    · rw [step_of_not_canAdd M D rkB rkS b st hne rfl hcan]
      exact ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB, h.disjS,
        h.buyerNodup, h.sellerNodup, h.abIff, h.keepsIff, h.tradeBounds⟩
  · rw [step_of_not_nonempty M D rkB rkS b st hne]
    exact h

lemma goodState_iter {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (n : ℕ) :
    GoodState b ((step M D rkB rkS b)^[n] (State.init B S)) := by
  induction n with
  | zero => exact goodState_init b
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact goodState_step M D rkB rkS b _ ih

lemma goodState_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) :
    GoodState b (run1 M D rkB rkS b) :=
  goodState_iter M D rkB rkS b _

lemma eq_of_nodup_map {α β : Type*} {l : List α} {f : α → β} (hnd : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exfalso; exact hnd.1 (hxy ▸ List.mem_map_of_mem hy')
    · exfalso; exact hnd.1 (hxy.symm ▸ List.mem_map_of_mem hx')
    · exact ih hnd.2 hx' hy'

lemma sum_filter_eq_of_unique {α : Type*} (l : List α) (p : α → Bool) (f : α → ℝ)
    (huniq : ∀ x ∈ l, ∀ y ∈ l, p x = true → p y = true → x = y)
    (hnd : l.Nodup) :
    ∀ x ∈ l, p x = true → ((l.filter p).map f).sum = f x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a as ih =>
    intro x hx hpx
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [hpx]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      have hempty : as.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hpy
        have := huniq x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) hpx hpy
        exact hnd.1 (this ▸ hy)
      simp [hempty]
    · by_cases hpa : p a = true
      · exfalso
        have := huniq a (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx') hpa hpx
        exact hnd.1 (this ▸ hx')
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun u hu v hv => huniq u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
          hnd.2 x hx' hpx

lemma pay_eq_of_mem_trades {B S : Type*} [DecidableEq B] [DecidableEq S]
    {b : B ⊕ S → ℝ} {st : State B S} (h : GoodState b st)
    {o : Offer B S} (ho : o ∈ trades st) :
    ((st.log.filter (fun o' => decide (o'.buyer = o.buyer ∧ o'.response = Response.trade))).map
      Offer.price).sum = o.price := by
  have hfilt : st.log.filter (fun o' => decide (o'.buyer = o.buyer ∧ o'.response = Response.trade)) =
      (trades st).filter (fun o' => decide (o'.buyer = o.buyer)) := by
    unfold trades
    rw [List.filter_filter]
    congr 1; funext o'
    cases ho1 : decide (o'.buyer = o.buyer) <;> cases ho2 : decide (o'.response = Response.trade) <;> simp_all
  rw [hfilt]
  have hnd : (trades st).Nodup := List.Nodup.of_map Offer.buyer h.buyerNodup
  exact sum_filter_eq_of_unique (trades st) (fun o' => decide (o'.buyer = o.buyer)) Offer.price
    (fun x hx y hy hpx hpy => eq_of_nodup_map h.buyerNodup hx hy (by simp at hpx hpy; rw [hpx, hpy]))
    hnd o ho (by simp)

lemma pay_eq_zero_of_not_mem {B S : Type*} [DecidableEq B] [DecidableEq S]
    {b : B ⊕ S → ℝ} {st : State B S} (h : GoodState b st)
    {i : B} (hi : i ∉ st.AB) :
    ((st.log.filter (fun o' => decide (o'.buyer = i ∧ o'.response = Response.trade))).map
      Offer.price).sum = 0 := by
  have hempty : st.log.filter (fun o' => decide (o'.buyer = i ∧ o'.response = Response.trade)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho
    simp only [decide_eq_true_eq, not_and]
    intro hbi htr
    exact hi ((h.abIff i).mpr ⟨o, mem_trades.mpr ⟨ho, htr⟩, hbi⟩)
  rw [hempty]
  simp

lemma recv_eq_of_mem_trades {B S : Type*} [DecidableEq S]
    {b : B ⊕ S → ℝ} {st : State B S} (h : GoodState b st)
    {o : Offer B S} (ho : o ∈ trades st) :
    ((st.log.filter (fun o' => decide (o'.seller = o.seller ∧ o'.response = Response.trade))).map
      Offer.price).sum = o.price := by
  have hfilt : st.log.filter (fun o' => decide (o'.seller = o.seller ∧ o'.response = Response.trade)) =
      (trades st).filter (fun o' => decide (o'.seller = o.seller)) := by
    unfold trades
    rw [List.filter_filter]
    congr 1; funext o'
    cases ho1 : decide (o'.seller = o.seller) <;> cases ho2 : decide (o'.response = Response.trade) <;> simp_all
  rw [hfilt]
  have hnd : (trades st).Nodup := List.Nodup.of_map Offer.seller h.sellerNodup
  exact sum_filter_eq_of_unique (trades st) (fun o' => decide (o'.seller = o.seller)) Offer.price
    (fun x hx y hy hpx hpy => eq_of_nodup_map h.sellerNodup hx hy (by simp at hpx hpy; rw [hpx, hpy]))
    hnd o ho (by simp)

lemma recv_eq_zero_of_mem_keeps {B S : Type*} [DecidableEq S]
    {b : B ⊕ S → ℝ} {st : State B S} (h : GoodState b st)
    {j : S} (hj : j ∈ st.AS ∪ st.MSELL) :
    ((st.log.filter (fun o' => decide (o'.seller = j ∧ o'.response = Response.trade))).map
      Offer.price).sum = 0 := by
  have hempty : st.log.filter (fun o' => decide (o'.seller = j ∧ o'.response = Response.trade)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho
    simp only [decide_eq_true_eq, not_and]
    intro hbj htr
    exact (h.keepsIff j).mp hj o (mem_trades.mpr ⟨ho, htr⟩) hbj
  rw [hempty]
  simp

lemma mech1_dsbb {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) :
    IsDSBB (mech1 M D rkB rkS) := by
  intro b _
  set st := run1 M D rkB rkS b
  have hg : GoodState b st := goodState_run1 M D rkB rkS b
  classical
  let T : Finset (B × S × ℝ) := ((trades st).map (fun o => (o.buyer, o.seller, o.price))).toFinset
  have hTmem : ∀ t : B × S × ℝ, t ∈ T ↔ ∃ o ∈ trades st, (o.buyer, o.seller, o.price) = t := by
    intro t; simp [T]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht t' ht' h1
    obtain ⟨o, ho, rfl⟩ := (hTmem t).mp ht
    obtain ⟨o', ho', rfl⟩ := (hTmem t').mp ht'
    have hoeq := eq_of_nodup_map hg.buyerNodup ho ho' h1
    subst hoeq; rfl
  · intro t ht t' ht' h2
    obtain ⟨o, ho, rfl⟩ := (hTmem t).mp ht
    obtain ⟨o', ho', rfl⟩ := (hTmem t').mp ht'
    have hoeq := eq_of_nodup_map hg.sellerNodup ho ho' h2
    subst hoeq; rfl
  · intro i
    change i ∈ st.AB ↔ ∃ t ∈ T, t.1 = i
    rw [hg.abIff i]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨(o.buyer, o.seller, o.price), (hTmem _).mpr ⟨o, ho, rfl⟩, rfl⟩
    · rintro ⟨t, ht, h1⟩
      obtain ⟨o, ho, rfl⟩ := (hTmem t).mp ht
      exact ⟨o, ho, h1⟩
  · intro j
    change j ∈ st.AS ∪ st.MSELL ↔ ∀ t ∈ T, t.2.1 ≠ j
    rw [hg.keepsIff j]
    constructor
    · intro hall t ht
      obtain ⟨o, ho, rfl⟩ := (hTmem t).mp ht
      exact hall o ho
    · intro hall o ho
      exact hall (o.buyer, o.seller, o.price) ((hTmem _).mpr ⟨o, ho, rfl⟩)
  · intro i
    change ((st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade))).map
      Offer.price).sum = ∑ t ∈ T with t.1 = i, t.2.2
    by_cases hi : i ∈ st.AB
    · obtain ⟨o, ho, hbi⟩ := (hg.abIff i).mp hi
      subst hbi
      rw [pay_eq_of_mem_trades hg ho]
      have hfilt : T.filter (fun t => t.1 = o.buyer) = {(o.buyer, o.seller, o.price)} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton, hTmem]
        constructor
        · rintro ⟨⟨o', ho', rfl⟩, h1⟩
          have := eq_of_nodup_map hg.buyerNodup ho' ho h1
          subst this; rfl
        · rintro rfl
          exact ⟨⟨o, ho, rfl⟩, rfl⟩
      rw [hfilt, Finset.sum_singleton]
    · rw [pay_eq_zero_of_not_mem hg hi]
      have hfilt : T.filter (fun t => t.1 = i) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, hTmem]
        rintro ⟨o, ho, rfl⟩ h1
        exact hi ((hg.abIff i).mpr ⟨o, ho, h1⟩)
      rw [hfilt, Finset.sum_empty]
  · intro j
    change ((st.log.filter (fun o => decide (o.seller = j ∧ o.response = Response.trade))).map
      Offer.price).sum = ∑ t ∈ T with t.2.1 = j, t.2.2
    by_cases hj : j ∈ st.AS ∪ st.MSELL
    · rw [recv_eq_zero_of_mem_keeps hg hj]
      have hfilt : T.filter (fun t => t.2.1 = j) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, hTmem]
        rintro ⟨o, ho, rfl⟩ h2
        exact (hg.keepsIff j).mp hj o ho h2
      rw [hfilt, Finset.sum_empty]
    · have hex : ∃ o ∈ trades st, o.seller = j := by
        by_contra hno
        push Not at hno
        exact hj ((hg.keepsIff j).mpr hno)
      obtain ⟨o, ho, hbj⟩ := hex
      subst hbj
      rw [recv_eq_of_mem_trades hg ho]
      have hfilt : T.filter (fun t => t.2.1 = o.seller) = {(o.buyer, o.seller, o.price)} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton, hTmem]
        constructor
        · rintro ⟨⟨o', ho', rfl⟩, h2⟩
          have := eq_of_nodup_map hg.sellerNodup ho' ho h2
          subst this; rfl
        · rintro rfl
          exact ⟨⟨o, ho, rfl⟩, rfl⟩
      rw [hfilt, Finset.sum_singleton]

lemma mech1_ir {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) :
    IsIR (mech1 M D rkB rkS) := by
  intro b _
  set st := run1 M D rkB rkS b
  have hg : GoodState b st := goodState_run1 M D rkB rkS b
  constructor
  · intro i
    unfold utility mech1
    simp only []
    by_cases hi : i ∈ st.AB
    · rw [if_pos hi]
      obtain ⟨o, ho, hbi⟩ := (hg.abIff i).mp hi
      subst hbi
      rw [pay_eq_of_mem_trades hg ho]
      linarith [(hg.tradeBounds o ho).1]
    · rw [if_neg hi, pay_eq_zero_of_not_mem hg hi]
      linarith
  · intro j
    unfold utility mech1
    simp only []
    by_cases hj : j ∈ st.AS ∪ st.MSELL
    · rw [if_pos hj, recv_eq_zero_of_mem_keeps hg hj]
      linarith
    · rw [if_neg hj]
      have hex : ∃ o ∈ trades st, o.seller = j := by
        by_contra hno
        push Not at hno
        exact hj ((hg.keepsIff j).mpr hno)
      obtain ⟨o, ho, hbj⟩ := hex
      subst hbj
      rw [recv_eq_of_mem_trades hg ho]
      linarith [(hg.tradeBounds o ho).2]

lemma buyer_stable_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (i : B) (st : State B S) (hi : i ∉ st.MBUY) :
    let st' := step M D rkB rkS b st
    i ∉ st'.MBUY ∧ (i ∈ st'.AB ↔ i ∈ st.AB) ∧
      st'.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) =
      st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i0 := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i0 j
    have hne_i : i0 ≠ i := fun heq => hi (heq ▸ pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1)
    by_cases hcan : CanAdd M st.AB st.r i0
    · by_cases hkeep : p < b (Sum.inr j)
      · rw [step_of_keep M D rkB rkS b st hne rfl rfl rfl hcan hkeep]
        exact ⟨hi, Iff.rfl, by simp⟩
      · by_cases htrade : p < b (Sum.inl i0)
        · rw [step_of_trade M D rkB rkS b st hne rfl rfl rfl hcan hkeep htrade]
          refine ⟨fun h => hi (Finset.mem_of_mem_erase h), ?_, ?_⟩
          · simp [show pickBuyer M D rkB st.AB st.r st.MBUY hne.1 ≠ i from hne_i,
                  show i ≠ pickBuyer M D rkB st.AB st.r st.MBUY hne.1 from hne_i.symm]
          · simp [show pickBuyer M D rkB st.AB st.r st.MBUY hne.1 ≠ i from hne_i]
        · rw [step_of_decline M D rkB rkS b st hne rfl rfl rfl hcan hkeep htrade]
          exact ⟨fun h => hi (Finset.mem_of_mem_erase h), Iff.rfl, by simp⟩
    · rw [step_of_not_canAdd M D rkB rkS b st hne rfl hcan]
      exact ⟨fun h => hi (Finset.mem_of_mem_erase h), Iff.rfl, rfl⟩
  · rw [step_of_not_nonempty M D rkB rkS b st hne]
    exact ⟨hi, Iff.rfl, rfl⟩

lemma buyer_stable_iter {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (i : B) (n : ℕ) (st : State B S) (hi : i ∉ st.MBUY) :
    let st' := (step M D rkB rkS b)^[n] st
    i ∉ st'.MBUY ∧ (i ∈ st'.AB ↔ i ∈ st.AB) ∧
      st'.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) =
      st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) := by
  induction n generalizing st with
  | zero => exact ⟨hi, Iff.rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, h3⟩ := buyer_stable_step M D rkB rkS b i st hi
    obtain ⟨h4, h5, h6⟩ := ih (step M D rkB rkS b st) h1
    exact ⟨h4, h5.trans h2, h6.trans h3⟩

lemma seller_stable_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (j : S) (st : State B S) (hj : j ∉ st.MSELL) :
    let st' := step M D rkB rkS b st
    j ∉ st'.MSELL ∧ (j ∈ st'.AS ∪ st'.MSELL ↔ j ∈ st.AS ∪ st.MSELL) ∧
      st'.log.filter (fun o => decide (o.seller = j ∧ o.response = Response.trade)) =
      st.log.filter (fun o => decide (o.seller = j ∧ o.response = Response.trade)) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j0 := pickSeller D rkS st.MSELL hne.2
    set i0 := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i0 j0
    have hne_j : j0 ≠ j := fun heq => hj (heq ▸ pickSeller_mem D rkS st.MSELL hne.2)
    by_cases hcan : CanAdd M st.AB st.r i0
    · by_cases hkeep : p < b (Sum.inr j0)
      · rw [step_of_keep M D rkB rkS b st hne rfl rfl rfl hcan hkeep]
        refine ⟨fun h => hj (Finset.mem_of_mem_erase h), ?_, by simp⟩
        simp [hj, show j ≠ pickSeller D rkS st.MSELL hne.2 from hne_j.symm]
      · by_cases htrade : p < b (Sum.inl i0)
        · rw [step_of_trade M D rkB rkS b st hne rfl rfl rfl hcan hkeep htrade]
          refine ⟨fun h => hj (Finset.mem_of_mem_erase h), ?_, ?_⟩
          · simp [hj]
          · simp [show pickSeller D rkS st.MSELL hne.2 ≠ j from hne_j]
        · rw [step_of_decline M D rkB rkS b st hne rfl rfl rfl hcan hkeep htrade]
          exact ⟨hj, Iff.rfl, by simp⟩
    · rw [step_of_not_canAdd M D rkB rkS b st hne rfl hcan]
      exact ⟨hj, Iff.rfl, rfl⟩
  · rw [step_of_not_nonempty M D rkB rkS b st hne]
    exact ⟨hj, Iff.rfl, rfl⟩

lemma seller_stable_iter {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (j : S) (n : ℕ) (st : State B S) (hj : j ∉ st.MSELL) :
    let st' := (step M D rkB rkS b)^[n] st
    j ∉ st'.MSELL ∧ (j ∈ st'.AS ∪ st'.MSELL ↔ j ∈ st.AS ∪ st.MSELL) ∧
      st'.log.filter (fun o => decide (o.seller = j ∧ o.response = Response.trade)) =
      st.log.filter (fun o => decide (o.seller = j ∧ o.response = Response.trade)) := by
  induction n generalizing st with
  | zero => exact ⟨hj, Iff.rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, h3⟩ := seller_stable_step M D rkB rkS b j st hj
    obtain ⟨h4, h5, h6⟩ := ih (step M D rkB rkS b st) h1
    exact ⟨h4, h5.trans h2, h6.trans h3⟩

lemma dsic_buyer {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (i : B) (x : ℝ) :
    utility (mech1 M D rkB rkS b) (Sum.inl i) x ≤
      utility (mech1 M D rkB rkS (Function.update b (Sum.inl i) x)) (Sum.inl i) x := by
  set b' := Function.update b (Sum.inl i) x
  have hmain : ∀ (n : ℕ) (st : State B S), GoodState b st →
      (let s1 := (step M D rkB rkS b)^[n] st
       let s2 := (step M D rkB rkS b')^[n] st
       (if i ∈ s1.AB then x else 0) -
         ((s1.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade))).map Offer.price).sum ≤
       (if i ∈ s2.AB then x else 0) -
         ((s2.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade))).map Offer.price).sum) := by
    intro n
    induction n with
    | zero => intro st _; exact le_rfl
    | succ n ih =>
      intro st hgst
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      by_cases hstep_eq : step M D rkB rkS b st = step M D rkB rkS b' st
      · rw [hstep_eq]
        exact ih (step M D rkB rkS b' st) (hstep_eq ▸ goodState_step M D rkB rkS b st hgst)
      · have hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty := by
          by_contra h
          exact hstep_eq ((step_of_not_nonempty M D rkB rkS b st h).trans
            (step_of_not_nonempty M D rkB rkS b' st h).symm)
        set j := pickSeller D rkS st.MSELL hne.2
        set i0 := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
        set p := priceReal M D st.AB st.r i0 j
        have hcan : CanAdd M st.AB st.r i0 := by
          by_contra h
          exact hstep_eq ((step_of_not_canAdd M D rkB rkS b st hne rfl h).trans
            (step_of_not_canAdd M D rkB rkS b' st hne rfl h).symm)
        have hb'_s : b' (Sum.inr j) = b (Sum.inr j) := by simp [b']
        have hnotkeep : ¬ p < b (Sum.inr j) := by
          intro hkp
          have hkp' : p < b' (Sum.inr j) := by rwa [hb'_s]
          exact hstep_eq ((step_of_keep M D rkB rkS b st hne rfl rfl rfl hcan hkp).trans
            (step_of_keep M D rkB rkS b' st hne rfl rfl rfl hcan hkp').symm)
        have hnotkeep' : ¬ p < b' (Sum.inr j) := by rwa [hb'_s]
        have hi0 : i0 = i := by
          by_contra hneq
          have hb'_i0 : b' (Sum.inl i0) = b (Sum.inl i0) := by simp [b', hneq]
          by_cases htr : p < b (Sum.inl i0)
          · have htr' : p < b' (Sum.inl i0) := by rwa [hb'_i0]
            exact hstep_eq ((step_of_trade M D rkB rkS b st hne rfl rfl rfl hcan hnotkeep htr).trans
              (step_of_trade M D rkB rkS b' st hne rfl rfl rfl hcan hnotkeep' htr').symm)
          · have htr' : ¬ p < b' (Sum.inl i0) := by rwa [hb'_i0]
            exact hstep_eq ((step_of_decline M D rkB rkS b st hne rfl rfl rfl hcan hnotkeep htr).trans
              (step_of_decline M D rkB rkS b' st hne rfl rfl rfl hcan hnotkeep' htr').symm)
        have hiM : i ∈ st.MBUY := hi0 ▸ pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
        have hiAB : i ∉ st.AB := fun h => Finset.disjoint_left.mp hgst.disjB h hiM
        have hfilt0 : st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro o ho; simp only [decide_eq_true_eq, not_and]; intro hbi htr
          exact hiAB ((hgst.abIff i).mpr ⟨o, mem_trades.mpr ⟨ho, htr⟩, hbi⟩)
        have hcan_i : CanAdd M st.AB st.r i := hi0 ▸ hcan
        have hp_i : p = priceReal M D st.AB st.r i j := by simp only [p, hi0]
        have hst1 : step M D rkB rkS b st =
            if p < b (Sum.inl i) then
              { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                        log := st.log ++ [Offer.mk i j p Response.trade] }
            else
              { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] } := by
          by_cases htr : p < b (Sum.inl i)
          · rw [if_pos htr]
            exact step_of_trade M D rkB rkS b st hne rfl hi0.symm hp_i hcan_i hnotkeep htr
          · rw [if_neg htr]
            exact step_of_decline M D rkB rkS b st hne rfl hi0.symm hp_i hcan_i hnotkeep htr
        have hst2 : step M D rkB rkS b' st =
            if p < x then
              { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                        log := st.log ++ [Offer.mk i j p Response.trade] }
            else
              { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] } := by
          by_cases htr : p < x
          · rw [if_pos htr]
            exact step_of_trade M D rkB rkS b' st hne rfl hi0.symm hp_i hcan_i hnotkeep' (by simpa [b'] using htr)
          · rw [if_neg htr]
            exact step_of_decline M D rkB rkS b' st hne rfl hi0.symm hp_i hcan_i hnotkeep' (by simpa [b'] using htr)
        have hnot1 : i ∉ (step M D rkB rkS b st).MBUY := by
          rw [hst1]; split_ifs <;> exact Finset.notMem_erase i _
        have hnot2 : i ∉ (step M D rkB rkS b' st).MBUY := by
          rw [hst2]; split_ifs <;> exact Finset.notMem_erase i _
        obtain ⟨_, hab1, hlog1⟩ := buyer_stable_iter M D rkB rkS b i n (step M D rkB rkS b st) hnot1
        obtain ⟨_, hab2, hlog2⟩ := buyer_stable_iter M D rkB rkS b' i n (step M D rkB rkS b' st) hnot2
        simp only [hab1, hab2, hlog1, hlog2]
        rw [hst1, hst2]
        by_cases hb_i : p < b (Sum.inl i) <;> by_cases hx_i : p < x
        · rw [if_pos hb_i, if_pos hx_i]
        · rw [if_pos hb_i, if_neg hx_i]
          dsimp only
          rw [if_pos (Finset.mem_insert_self i _), if_neg hiAB,
              List.filter_append, List.filter_append, hfilt0]
          simp
          linarith
        · rw [if_neg hb_i, if_pos hx_i]
          dsimp only
          rw [if_neg hiAB, if_pos (Finset.mem_insert_self i _),
              List.filter_append, List.filter_append, hfilt0]
          simp
          linarith
        · rw [if_neg hb_i, if_neg hx_i]
  exact hmain (Fintype.card B + Fintype.card S) (State.init B S) (goodState_init b)

def SellerCeiling {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (j : S) (p0 : ℝ) (st : State B S) : Prop :=
  (j ∈ st.MSELL ∧
    (∀ j' ∈ st.MSELL, toLex (thrS D j, rkS j) ≤ toLex (thrS D j', rkS j')) ∧
    (∀ i' ∈ st.MBUY, CanAdd M st.AB st.r i' → priceReal M D st.AB st.r i' j ≤ p0) ∧
    (∀ o ∈ trades st, o.seller ≠ j)) ∨
  (j ∉ st.MSELL ∧ ∀ o ∈ trades st, o.seller = j → o.price ≤ p0)

lemma sellerCeiling_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (rkS : S → ℕ) (hrkS : Function.Injective rkS) (b : B ⊕ S → ℝ) (j : S) (p0 : ℝ)
    (st : State B S) (hc : SellerCeiling M D rkS j p0 st) :
    SellerCeiling M D rkS j p0 (step M D rkB rkS b st) := by
  rcases hc with ⟨hjM, hmin, hprice, hnotr⟩ | ⟨hjnot, htrle⟩
  · by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
    · have hpick : j = pickSeller D rkS st.MSELL hne.2 :=
        (pickSeller_eq_of_min D rkS hrkS st.MSELL hne.2 j hjM hmin).symm
      set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
      have hiM : i ∈ st.MBUY := pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
      set p := priceReal M D st.AB st.r i j
      by_cases hcan : CanAdd M st.AB st.r i
      · by_cases hkeep : p < b (Sum.inr j)
        · rw [step_of_keep M D rkB rkS b st hne hpick rfl rfl hcan hkeep]
          right
          refine ⟨Finset.notMem_erase j _, ?_⟩
          intro o ho
          rw [mem_trades] at ho
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho.1 with ho' | rfl
          · exact fun hs => absurd hs (hnotr o (mem_trades.mpr ⟨ho', ho.2⟩))
          · exact absurd ho.2 (by simp)
        · by_cases htrade : p < b (Sum.inl i)
          · rw [step_of_trade M D rkB rkS b st hne hpick rfl rfl hcan hkeep htrade]
            right
            refine ⟨Finset.notMem_erase j _, ?_⟩
            intro o ho hs
            rw [mem_trades] at ho
            simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho.1 with ho' | rfl
            · exact absurd hs (hnotr o (mem_trades.mpr ⟨ho', ho.2⟩))
            · exact hprice i hiM hcan
          · rw [step_of_decline M D rkB rkS b st hne hpick rfl rfl hcan hkeep htrade]
            left
            refine ⟨hjM, hmin, fun i' hi' hcan' => hprice i' (Finset.mem_of_mem_erase hi') hcan', ?_⟩
            intro o ho
            rw [mem_trades] at ho
            simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho.1 with ho' | rfl
            · exact hnotr o (mem_trades.mpr ⟨ho', ho.2⟩)
            · exact absurd ho.2 (by simp)
      · rw [step_of_not_canAdd M D rkB rkS b st hne rfl hcan]
        left
        exact ⟨hjM, hmin, fun i' hi' hcan' => hprice i' (Finset.mem_of_mem_erase hi') hcan', hnotr⟩
    · rw [step_of_not_nonempty M D rkB rkS b st hne]
      left
      exact ⟨hjM, hmin, hprice, hnotr⟩
  · right
    obtain ⟨h1, _, h3⟩ := seller_stable_step M D rkB rkS b j st hjnot
    refine ⟨h1, ?_⟩
    intro o ho hs
    have hmem : o ∈ (step M D rkB rkS b st).log.filter
        (fun o' => decide (o'.seller = j ∧ o'.response = Response.trade)) := by
      rw [List.mem_filter]
      exact ⟨(mem_trades.mp ho).1, by simp [hs, (mem_trades.mp ho).2]⟩
    rw [h3, List.mem_filter] at hmem
    exact htrle o (mem_trades.mpr ⟨hmem.1, (by simpa using hmem.2 : o.seller = j ∧ o.response = Response.trade).2⟩) hs

lemma sellerCeiling_iter {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (rkS : S → ℕ) (hrkS : Function.Injective rkS) (b : B ⊕ S → ℝ) (j : S) (p0 : ℝ)
    (n : ℕ) (st : State B S) (hc : SellerCeiling M D rkS j p0 st) :
    SellerCeiling M D rkS j p0 ((step M D rkB rkS b)^[n] st) := by
  induction n generalizing st with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step M D rkB rkS b st) (sellerCeiling_step M D rkB rkS hrkS b j p0 st hc)

lemma dsic_seller {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (rkS : S → ℕ) (hrkS : Function.Injective rkS)
    (b : B ⊕ S → ℝ) (hb : ∀ a, 0 ≤ b a) (j : S) (x : ℝ) (hx : 0 ≤ x) :
    utility (mech1 M D rkB rkS b) (Sum.inr j) x ≤
      utility (mech1 M D rkB rkS (Function.update b (Sum.inr j) x)) (Sum.inr j) x := by
  set b' := Function.update b (Sum.inr j) x
  have hb' : ∀ a, 0 ≤ b' a := by
    intro a; by_cases ha : a = Sum.inr j
    · subst ha; simpa [b'] using hx
    · simp [b', ha, hb a]
  have hir_b' : x ≤ utility (mech1 M D rkB rkS b') (Sum.inr j) x := by
    have h := (mech1_ir M D rkB rkS b' hb').2 j
    simpa [b'] using h
  set N := Fintype.card B + Fintype.card S
  have hmain : (∃ m, m < N ∧
      (step M D rkB rkS b)^[m] (State.init B S) = (step M D rkB rkS b')^[m] (State.init B S) ∧
      step M D rkB rkS b ((step M D rkB rkS b)^[m] (State.init B S)) ≠
        step M D rkB rkS b' ((step M D rkB rkS b')^[m] (State.init B S))) ∨
      run1 M D rkB rkS b = run1 M D rkB rkS b' := by
    have haux : ∀ d : ℕ, d ≤ N →
        (∃ m, m < d ∧
          (step M D rkB rkS b)^[m] (State.init B S) = (step M D rkB rkS b')^[m] (State.init B S) ∧
          step M D rkB rkS b ((step M D rkB rkS b)^[m] (State.init B S)) ≠
            step M D rkB rkS b' ((step M D rkB rkS b')^[m] (State.init B S))) ∨
        (step M D rkB rkS b)^[d] (State.init B S) = (step M D rkB rkS b')^[d] (State.init B S) := by
      intro d
      induction d with
      | zero => intro _; exact Or.inr rfl
      | succ d ih =>
        intro hle
        rcases ih (by omega) with ⟨m, hm1, hm2, hm3⟩ | heqd
        · exact Or.inl ⟨m, by omega, hm2, hm3⟩
        · by_cases hnext : step M D rkB rkS b ((step M D rkB rkS b)^[d] (State.init B S)) =
              step M D rkB rkS b' ((step M D rkB rkS b')^[d] (State.init B S))
          · right
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact hnext
          · left
            exact ⟨d, by omega, heqd, hnext⟩
    exact haux N (le_refl N)
  rcases hmain with ⟨m, hm_lt, hmeq, hdiv⟩ | halleq
  · set st := (step M D rkB rkS b)^[m] (State.init B S)
    have hgst : GoodState b st := goodState_iter M D rkB rkS b m
    have hdiv' : step M D rkB rkS b st ≠ step M D rkB rkS b' st := by
      rwa [← hmeq] at hdiv
    have hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty := by
      by_contra h
      exact hdiv' ((step_of_not_nonempty M D rkB rkS b st h).trans
        (step_of_not_nonempty M D rkB rkS b' st h).symm)
    set j0 := pickSeller D rkS st.MSELL hne.2
    set i0 := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i0 j0
    have hcan : CanAdd M st.AB st.r i0 := by
      by_contra h
      exact hdiv' ((step_of_not_canAdd M D rkB rkS b st hne rfl h).trans
        (step_of_not_canAdd M D rkB rkS b' st hne rfl h).symm)
    have hb'_i0 : b' (Sum.inl i0) = b (Sum.inl i0) := by simp [b']
    have hj0 : j0 = j := by
      by_contra hneq
      have hb'_j0 : b' (Sum.inr j0) = b (Sum.inr j0) := by simp [b', hneq]
      by_cases hkp : p < b (Sum.inr j0)
      · have hkp' : p < b' (Sum.inr j0) := by rwa [hb'_j0]
        exact hdiv' ((step_of_keep M D rkB rkS b st hne rfl rfl rfl hcan hkp).trans
          (step_of_keep M D rkB rkS b' st hne rfl rfl rfl hcan hkp').symm)
      · have hkp' : ¬ p < b' (Sum.inr j0) := by rwa [hb'_j0]
        by_cases htr : p < b (Sum.inl i0)
        · have htr' : p < b' (Sum.inl i0) := by rwa [hb'_i0]
          exact hdiv' ((step_of_trade M D rkB rkS b st hne rfl rfl rfl hcan hkp htr).trans
            (step_of_trade M D rkB rkS b' st hne rfl rfl rfl hcan hkp' htr').symm)
        · have htr' : ¬ p < b' (Sum.inl i0) := by rwa [hb'_i0]
          exact hdiv' ((step_of_decline M D rkB rkS b st hne rfl rfl rfl hcan hkp htr).trans
            (step_of_decline M D rkB rkS b' st hne rfl rfl rfl hcan hkp' htr').symm)
    have hjM : j ∈ st.MSELL := hj0 ▸ pickSeller_mem D rkS st.MSELL hne.2
    have hmin_j : ∀ j' ∈ st.MSELL, toLex (thrS D j, rkS j) ≤ toLex (thrS D j', rkS j') := by
      intro j' hj'
      rw [← hj0]
      exact pickSeller_min D rkS st.MSELL hne.2 hj'
    have hp_j : p = priceReal M D st.AB st.r i0 j := by simp only [p, hj0]
    by_cases hkeep_b : p < b (Sum.inr j)
    · have hstep_b := step_of_keep M D rkB rkS b st hne hj0.symm rfl hp_j hcan hkeep_b
      have hj_not : j ∉ (step M D rkB rkS b st).MSELL := by
        rw [hstep_b]; exact Finset.notMem_erase j _
      have hj_keeps_1 : j ∈ (step M D rkB rkS b st).AS ∪ (step M D rkB rkS b st).MSELL := by
        rw [hstep_b]; exact Finset.mem_union_left _ (Finset.mem_insert_self j _)
      have hrun_eq : run1 M D rkB rkS b =
          (step M D rkB rkS b)^[N - (m + 1)] (step M D rkB rkS b st) := by
        unfold run1
        calc (step M D rkB rkS b)^[N] (State.init B S)
            = (step M D rkB rkS b)^[N - (m + 1) + (m + 1)] (State.init B S) := by congr 1; omega
          _ = (step M D rkB rkS b)^[N - (m + 1)] ((step M D rkB rkS b)^[m + 1] (State.init B S)) :=
              Function.iterate_add_apply _ _ _ _
          _ = (step M D rkB rkS b)^[N - (m + 1)] (step M D rkB rkS b st) := by
              rw [Function.iterate_succ_apply']
      obtain ⟨_, hkeeps_fin, _⟩ :=
        seller_stable_iter M D rkB rkS b j (N - (m + 1)) (step M D rkB rkS b st) hj_not
      have hj_keeps_fin : j ∈ (run1 M D rkB rkS b).AS ∪ (run1 M D rkB rkS b).MSELL := by
        rw [hrun_eq]; exact hkeeps_fin.mpr hj_keeps_1
      have hgb_fin := goodState_run1 M D rkB rkS b
      have hutil_b : utility (mech1 M D rkB rkS b) (Sum.inr j) x = x := by
        unfold utility mech1
        simp only []
        rw [if_pos hj_keeps_fin, recv_eq_zero_of_mem_keeps hgb_fin hj_keeps_fin, add_zero]
      rw [hutil_b]
      exact hir_b'
    · have hkeep_b' : p < x := by
        by_contra hnotx
        have hnotx' : ¬ p < b' (Sum.inr j) := by simpa [b'] using hnotx
        by_cases htr : p < b (Sum.inl i0)
        · have htr' : p < b' (Sum.inl i0) := by rwa [hb'_i0]
          exact hdiv' ((step_of_trade M D rkB rkS b st hne hj0.symm rfl hp_j hcan hkeep_b htr).trans
            (step_of_trade M D rkB rkS b' st hne hj0.symm rfl hp_j hcan hnotx' htr').symm)
        · have htr' : ¬ p < b' (Sum.inl i0) := by rwa [hb'_i0]
          exact hdiv' ((step_of_decline M D rkB rkS b st hne hj0.symm rfl hp_j hcan hkeep_b htr).trans
            (step_of_decline M D rkB rkS b' st hne hj0.symm rfl hp_j hcan hnotx' htr').symm)
      have hstep_b' := step_of_keep M D rkB rkS b' st hne hj0.symm rfl hp_j hcan (by simpa [b'] using hkeep_b')
      have hj_not' : j ∉ (step M D rkB rkS b' st).MSELL := by
        rw [hstep_b']; exact Finset.notMem_erase j _
      have hj_keeps_1' : j ∈ (step M D rkB rkS b' st).AS ∪ (step M D rkB rkS b' st).MSELL := by
        rw [hstep_b']; exact Finset.mem_union_left _ (Finset.mem_insert_self j _)
      have hrun_eq' : run1 M D rkB rkS b' =
          (step M D rkB rkS b')^[N - (m + 1)] (step M D rkB rkS b' st) := by
        unfold run1
        have hstepm : (step M D rkB rkS b')^[m] (State.init B S) = st := hmeq.symm
        calc (step M D rkB rkS b')^[N] (State.init B S)
            = (step M D rkB rkS b')^[N - (m + 1) + (m + 1)] (State.init B S) := by congr 1; omega
          _ = (step M D rkB rkS b')^[N - (m + 1)] ((step M D rkB rkS b')^[m + 1] (State.init B S)) :=
              Function.iterate_add_apply _ _ _ _
          _ = (step M D rkB rkS b')^[N - (m + 1)] (step M D rkB rkS b' st) := by
              rw [Function.iterate_succ_apply', hstepm]
      obtain ⟨_, hkeeps_fin', _⟩ :=
        seller_stable_iter M D rkB rkS b' j (N - (m + 1)) (step M D rkB rkS b' st) hj_not'
      have hj_keeps_fin' : j ∈ (run1 M D rkB rkS b').AS ∪ (run1 M D rkB rkS b').MSELL := by
        rw [hrun_eq']; exact hkeeps_fin'.mpr hj_keeps_1'
      have hgb'_fin := goodState_run1 M D rkB rkS b'
      have hutil_b' : utility (mech1 M D rkB rkS b') (Sum.inr j) x = x := by
        unfold utility mech1
        simp only []
        rw [if_pos hj_keeps_fin', recv_eq_zero_of_mem_keeps hgb'_fin hj_keeps_fin', add_zero]
      rw [hutil_b']
      have hceil_st : SellerCeiling M D rkS j p st := by
        left
        refine ⟨hjM, hmin_j, ?_, (hgst.keepsIff j).mp (Finset.mem_union_right _ hjM)⟩
        intro i' hi' hcan'
        have hmax := pickBuyer_max M D rkB st.AB st.r st.MBUY hne.1 hi'
        have hthr : thrB M D st.AB st.r i' ≤ thrB M D st.AB st.r i0 := by
          rcases Prod.Lex.le_iff.mp hmax with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq
        have hthrR : thrBReal M D st.AB st.r i' ≤ thrBReal M D st.AB st.r i0 := by
          unfold thrB at hthr
          classical
          rw [if_pos hcan', if_pos hcan, WithTop.coe_le_coe] at hthr
          exact hthr
        simp only [hp_j, priceReal]
        linarith
      have hrun_b : run1 M D rkB rkS b = (step M D rkB rkS b)^[N - m] st := by
        unfold run1
        calc (step M D rkB rkS b)^[N] (State.init B S)
            = (step M D rkB rkS b)^[N - m + m] (State.init B S) := by congr 1; omega
          _ = (step M D rkB rkS b)^[N - m] st := Function.iterate_add_apply _ _ _ _
      have hceil_fin : SellerCeiling M D rkS j p (run1 M D rkB rkS b) := by
        rw [hrun_b]
        exact sellerCeiling_iter M D rkB rkS hrkS b j p (N - m) st hceil_st
      have hgb_fin := goodState_run1 M D rkB rkS b
      unfold utility mech1
      simp only []
      by_cases hjk : j ∈ (run1 M D rkB rkS b).AS ∪ (run1 M D rkB rkS b).MSELL
      · rw [if_pos hjk, recv_eq_zero_of_mem_keeps hgb_fin hjk]; linarith
      · rw [if_neg hjk]
        have hex : ∃ o ∈ trades (run1 M D rkB rkS b), o.seller = j := by
          by_contra hno; push Not at hno
          exact hjk ((hgb_fin.keepsIff j).mpr hno)
        obtain ⟨o, ho, hbj⟩ := hex
        rw [← hbj, recv_eq_of_mem_trades hgb_fin ho, zero_add]
        rcases hceil_fin with ⟨_, _, _, hno⟩ | ⟨_, hle⟩
        · exact absurd hbj (hno o ho)
        · linarith [hle o ho hbj]
  · have hm : mech1 M D rkB rkS b = mech1 M D rkB rkS b' := by
      unfold mech1; rw [halleq]
    rw [hm]

end TwoSidedPI_Lemma3

open TwoSidedPI_Lemma3

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (hrkB : Function.Injective rkB) (rkS : S → ℕ) (hrkS : Function.Injective rkS) :
    IsDSBB (mech1 M D rkB rkS) ∧ IsDSIC (mech1 M D rkB rkS) ∧ IsIR (mech1 M D rkB rkS) := by
  refine ⟨mech1_dsbb M D rkB rkS, ?_, mech1_ir M D rkB rkS⟩
  intro b hb a x hx
  cases a with
  | inl i => exact dsic_buyer M D rkB rkS b i x
  | inr j => exact dsic_seller M D rkB rkS hrkS b hb j x hx
