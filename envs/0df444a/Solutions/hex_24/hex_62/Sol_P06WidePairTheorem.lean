-- Prove2me | solution 1 for P06WidePairTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:19:34.363121+00:00
-- url     : https://prove2.me/submissions/181c3e9d-7195-457a-8c46-f7baaccfa7b9

import Definitions.hex_88.hex_07.Def_P06WidePair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Max

namespace P06WidePair

theorem family_unsatisfiable (m : Nat) (hm : 2 ≤ m) :
    ¬ ∃ a : Assignment m, Satisfies a := by
  intro h
  obtain ⟨a, hc, hl, hr⟩ := h
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hr
  have cross := hc i j
  simp [CrossClause, hi, hj] at cross

theorem cross_clause_irredundant (m : Nat) (hm : 2 ≤ m) (i j : Fin m) :
    ∃ a : Assignment m,
      LeftClause a ∧ RightClause a ∧
      (∀ u v, (u, v) ≠ (i, j) → CrossClause a u v) ∧
      ¬ CrossClause a i j := by
  let a : Assignment m :=
    (fun u => decide (u ≠ i), fun v => decide (v ≠ j))
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · exact ⟨i, by simp [a]⟩
  · exact ⟨j, by simp [a]⟩
  · intro u v huv
    simp only [CrossClause, a]
    by_cases hui : u = i
    · subst u
      have hvj : v ≠ j := by
        intro h
        apply huv
        simp [h]
      simp [hvj]
    · simp [hui]
  · simp [CrossClause, a]

theorem long_clause_irredundant (m : Nat) (hm : 2 ≤ m) :
    ∃ a : Assignment m,
      (∀ i j, CrossClause a i j) ∧ RightClause a ∧ ¬ LeftClause a := by
  let j : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩
  let a : Assignment m := (fun _ => true, fun v => decide (v ≠ j))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i k
    exact Or.inl rfl
  · exact ⟨j, by simp [a]⟩
  · intro h
    obtain ⟨i, hi⟩ := h
    simp [a] at hi

theorem right_clause_irredundant (m : Nat) (hm : 2 ≤ m) :
    ∃ a : Assignment m,
      (∀ i j, CrossClause a i j) ∧ LeftClause a ∧ ¬ RightClause a := by
  let i : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩
  let a : Assignment m := (fun u => decide (u ≠ i), fun _ => true)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro u v
    exact Or.inr rfl
  · exact ⟨i, by simp [a]⟩
  · intro h
    obtain ⟨j, hj⟩ := h
    simp [a] at hj

theorem rootedBramble_bag_card
    {I V N : Type*} [Fintype I] [Nonempty I] [Fintype V] [DecidableEq V]
    (D : RootedBrambleData I V N) :
    ∃ n, Fintype.card I ≤ (D.bags n).card := by
  classical
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j => D.depth (D.root j))
      Finset.univ_nonempty
  have hroot : ∀ j, D.ancestor (D.root j) (D.root i) := by
    intro j
    obtain ⟨n, hjn, hin⟩ := D.pairwise_touch j i
    have hjroot := D.root_below_occurrence j n hjn
    have hiroot := D.root_below_occurrence i n hin
    rcases D.ancestors_comparable hjroot hiroot with hj | hi'
    · exact hj
    · have hdepth : D.depth (D.root i) ≤ D.depth (D.root j) :=
        D.depth_mono hi'
      have hmax' : D.depth (D.root j) ≤ D.depth (D.root i) :=
        hmax j (Finset.mem_univ j)
      have heq : D.depth (D.root j) = D.depth (D.root i) :=
        Nat.le_antisymm hmax' hdepth
      have hEq : D.root j = D.root i := by
        by_contra hne
        have hne' : D.root i ≠ D.root j := fun e => hne e.symm
        exact (Nat.not_lt_of_ge (le_of_eq heq)) (D.depth_strict hi' hne')
      simpa [hEq] using D.ancestor_refl (D.root i)
  have hocc : ∀ j, ∃ v, v ∈ D.branches j ∧ v ∈ D.bags (D.root i) := by
    intro j
    obtain ⟨n, hjn, hin⟩ := D.pairwise_touch j i
    exact D.interval j (D.root i) n hjn (hroot j)
      (D.root_below_occurrence i n hin)
  let representative (j : I) : {v // v ∈ D.bags (D.root i)} :=
    ⟨Classical.choose (hocc j), (Classical.choose_spec (hocc j)).2⟩
  have hinj : Function.Injective representative := by
    intro j k h
    by_contra hne
    have heq : (representative j).val = (representative k).val :=
      congrArg Subtype.val h
    have hj := (Classical.choose_spec (hocc j)).1
    have hk : (representative j).val ∈ D.branches k := by
      simpa only [heq] using (Classical.choose_spec (hocc k)).1
    exact Finset.disjoint_left.mp (D.disjoint_branches hne) hj hk
  refine ⟨D.root i, ?_⟩
  simpa using Fintype.card_le_of_injective representative hinj

@[simp] lemma pairBranchFin_eq_iff {m : Nat} (hm : 2 ≤ m)
    (i j : Fin (m - 1)) :
    pairBranchFin hm i = pairBranchFin hm j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    simpa [pairBranchFin] using congrArg Fin.val h
  · rintro rfl
    rfl

lemma pairBranchFin_injective {m : Nat} (hm : 2 ≤ m) :
    Function.Injective (pairBranchFin hm) :=
  fun _ _ h => (pairBranchFin_eq_iff hm _ _).1 h

@[simp] lemma pairBranchFin_ne_last {m : Nat} (hm : 2 ≤ m) (i : Fin (m - 1)) :
    pairBranchFin hm i ≠ lastBranchFin m hm := by
  intro h
  have hv := congrArg Fin.val h
  simp [pairBranchFin, lastBranchFin] at hv
  exact (Nat.ne_of_lt i.isLt) hv

lemma incidenceBramble_disjoint (m : Nat) (hm : 2 ≤ m) :
    ∀ {i j : PairBranchIndex m}, i ≠ j →
      Disjoint (IncidenceBranch hm i) (IncidenceBranch hm j) := by
  classical
  intro i j hij
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have hab : a ≠ b := by
        intro h
        exact hij (congrArg Sum.inl h)
      have hba : b ≠ a := Ne.symm hab
      simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
        IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross]
    | inr b =>
      cases b
      · have hlast : lastBranchFin m hm ≠ pairBranchFin hm a :=
          (pairBranchFin_ne_last hm a).symm
        simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
          IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross, hlast]
      · simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
          IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross]
  | inr a =>
    cases a
    · cases j with
      | inl b =>
        have hlast : lastBranchFin m hm ≠ pairBranchFin hm b :=
          (pairBranchFin_ne_last hm b).symm
        simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
          IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross, hlast]
      | inr b =>
        cases b
        · exact False.elim (hij rfl)
        · simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
            IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross]
    · cases j with
      | inl b =>
        have hlast : lastBranchFin m hm ≠ pairBranchFin hm b :=
          (pairBranchFin_ne_last hm b).symm
        simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
          IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross, hlast]
      | inr b =>
        cases b
        · simp_all [Finset.disjoint_left, IncidenceBranch, incidenceRow,
            IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross]
        · exact False.elim (hij rfl)

lemma incidenceBramble_connected (m : Nat) (hm : 2 ≤ m) :
    ∀ i : PairBranchIndex m,
      IncidenceConnected m (IncidenceBranch hm i) := by
  intro i
  cases i with
  | inl a =>
    let x := pairBranchFin hm a
    refine ⟨IncidenceVertex.x x, ?_, ?_⟩
    · simp [IncidenceBranch, x, incidenceRow]
    · intro v hv
      simp [IncidenceBranch, incidenceRow,
        IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross] at hv
      rcases hv with hx | hy | ⟨j, hcross⟩
      · exact Or.inl hx
      · right
        right
        refine ⟨IncidenceVertex.cross x x, ?_, ?_, ?_⟩
        · simp [IncidenceBranch, incidenceRow, x]
        · simp [IncidenceAdj, IncidenceVertex.x, IncidenceVertex.cross, x]
        · rw [hy]
          simp [IncidenceAdj, IncidenceVertex.cross, IncidenceVertex.y, x]
      · right
        left
        rw [← hcross]
        simp [IncidenceAdj, IncidenceVertex.x, IncidenceVertex.cross, x]
  | inr b =>
    cases b
    · let x := lastBranchFin m hm
      refine ⟨IncidenceVertex.x x, ?_, ?_⟩
      · simp [IncidenceBranch, incidenceRow, x]
      · intro v hv
        simp [IncidenceBranch, incidenceRow,
          IncidenceVertex.x, IncidenceVertex.y, IncidenceVertex.cross] at hv
        rcases hv with hx | ⟨j, hcross⟩
        · exact Or.inl hx
        · right
          left
          rw [← hcross]
          simp [IncidenceAdj, IncidenceVertex.x, IncidenceVertex.cross, x]
    · let y := lastBranchFin m hm
      refine ⟨IncidenceVertex.y y, ?_, ?_⟩
      · simp [IncidenceBranch, y]
      · intro v hv
        simp [IncidenceBranch, IncidenceVertex.y] at hv
        rcases hv with rfl
        exact Or.inl rfl

lemma pairBranchIndex_card (m : Nat) (hm : 2 ≤ m) :
    Fintype.card (PairBranchIndex m) = m + 1 := by
  simp [PairBranchIndex,
    Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hm),
    Nat.add_assoc, Nat.add_comm]

lemma incidenceBramble_touch (m : Nat) (hm : 2 ≤ m) :
    ∀ i j : PairBranchIndex m,
      i = j ∨ ∃ u ∈ IncidenceBranch hm i,
        ∃ v ∈ IncidenceBranch hm j, IncidenceAdj u v := by
  classical
  intro i j
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      by_cases hab : a = b
      · subst b
        exact Or.inl rfl
      · right
        refine ⟨IncidenceVertex.cross (pairBranchFin hm a) (pairBranchFin hm b),
          ?_, IncidenceVertex.y (pairBranchFin hm b), ?_, ?_⟩
        · simp [IncidenceBranch, incidenceRow]
        · simp [IncidenceBranch]
        · simp [IncidenceAdj, IncidenceVertex.cross, IncidenceVertex.y]
    | inr b =>
      cases b
      · right
        refine ⟨IncidenceVertex.y (pairBranchFin hm a), ?_,
          IncidenceVertex.cross (lastBranchFin m hm) (pairBranchFin hm a), ?_, ?_⟩
        · simp [IncidenceBranch]
        · simp [IncidenceBranch, incidenceRow]
        · simp [IncidenceAdj, IncidenceVertex.y, IncidenceVertex.cross]
      · right
        refine ⟨IncidenceVertex.cross (pairBranchFin hm a) (lastBranchFin m hm), ?_,
          IncidenceVertex.y (lastBranchFin m hm), ?_, ?_⟩
        · simp [IncidenceBranch, incidenceRow]
        · simp [IncidenceBranch]
        · simp [IncidenceAdj, IncidenceVertex.cross, IncidenceVertex.y]
  | inr a =>
    cases a
    · cases j with
      | inl b =>
        right
        refine ⟨IncidenceVertex.cross (lastBranchFin m hm) (pairBranchFin hm b), ?_,
          IncidenceVertex.y (pairBranchFin hm b), ?_, ?_⟩
        · simp [IncidenceBranch, incidenceRow]
        · simp [IncidenceBranch]
        · simp [IncidenceAdj, IncidenceVertex.cross, IncidenceVertex.y]
      | inr b =>
        cases b
        · exact Or.inl rfl
        · right
          refine ⟨IncidenceVertex.cross (lastBranchFin m hm) (lastBranchFin m hm), ?_,
            IncidenceVertex.y (lastBranchFin m hm), ?_, ?_⟩
          · simp [IncidenceBranch, incidenceRow]
          · simp [IncidenceBranch]
          · simp [IncidenceAdj, IncidenceVertex.cross, IncidenceVertex.y]
    · cases j with
      | inl b =>
        right
        refine ⟨IncidenceVertex.y (lastBranchFin m hm), ?_,
          IncidenceVertex.cross (pairBranchFin hm b) (lastBranchFin m hm), ?_, ?_⟩
        · simp [IncidenceBranch]
        · simp [IncidenceBranch, incidenceRow]
        · simp [IncidenceAdj, IncidenceVertex.y, IncidenceVertex.cross]
      | inr b =>
        cases b
        · right
          refine ⟨IncidenceVertex.y (lastBranchFin m hm),
            ?_, IncidenceVertex.cross (lastBranchFin m hm) (lastBranchFin m hm),
            ?_, ?_⟩
          · simp [IncidenceBranch]
          · simp [IncidenceBranch, incidenceRow]
          · simp [IncidenceAdj, IncidenceVertex.cross, IncidenceVertex.y]
        · exact Or.inl rfl

theorem combinatorics (m : Nat) (hm : 2 ≤ m) :
    (¬ ∃ a : Assignment m, Satisfies a) ∧
    (∀ i j : Fin m, ∃ a : Assignment m,
      LeftClause a ∧ RightClause a ∧
      (∀ u v, (u, v) ≠ (i, j) → CrossClause a u v) ∧
      ¬ CrossClause a i j) ∧
    (∃ a : Assignment m,
      (∀ i j, CrossClause a i j) ∧ RightClause a ∧ ¬ LeftClause a) ∧
    (∃ a : Assignment m,
      (∀ i j, CrossClause a i j) ∧ LeftClause a ∧ ¬ RightClause a) ∧
    (∀ i : PairBranchIndex m, IncidenceConnected m (IncidenceBranch hm i)) ∧
    (∀ i j : PairBranchIndex m, i ≠ j →
      Disjoint (IncidenceBranch hm i) (IncidenceBranch hm j)) ∧
    (∀ i j : PairBranchIndex m, i ≠ j →
      ∃ u ∈ IncidenceBranch hm i, ∃ v ∈ IncidenceBranch hm j, IncidenceAdj u v) ∧
    Fintype.card (PairBranchIndex m) = m + 1 := by
  refine ⟨family_unsatisfiable m hm,
    ?_, long_clause_irredundant m hm, right_clause_irredundant m hm,
    incidenceBramble_connected m hm, ?_, ?_, pairBranchIndex_card m hm⟩
  · intro i j
    exact cross_clause_irredundant m hm i j
  · intro i j hij
    exact incidenceBramble_disjoint m hm hij
  · intro i j hij
    rcases incidenceBramble_touch m hm i j with h | h
    · exact (hij h).elim
    · exact h

private def Hit {m : ℕ} {N : Type} (D : Decomposition m N) (s : Finset (IncidenceVertex m))
    (root : N) (u : IncidenceVertex m) : Prop :=
  ∀ n, u ∈ D.bags n → D.anc root n ∧ ∀ a, D.anc root a → D.anc a n →
    ∃ w ∈ s, w ∈ D.bags a

private theorem covering {m : ℕ} {N : Type} (D : Decomposition m N)
    (s : Finset (IncidenceVertex m)) (hs : IncidenceConnected m s) :
    ∃ root, (∃ w ∈ s, w ∈ D.bags root) ∧ ∀ u ∈ s, Hit D s root u := by
  obtain ⟨c,hc,hstar⟩ := hs
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image s (fun u => D.lvl (D.top u)) ⟨c,hc⟩
  let z := D.top v
  have start : Hit D s z v := fun n hn =>
    ⟨D.above hn, fun a hza han => ⟨v,hv,D.connected hn hza han⟩⟩
  have step {u w : IncidenceVertex m} (hw : w ∈ s)
      (he : IncidenceAdj u w ∨ IncidenceAdj w u) (hu : Hit D s z u) : Hit D s z w := by
    obtain ⟨b,hub,hwb⟩ : ∃ b, u ∈ D.bags b ∧ w ∈ D.bags b := by
      rcases he with h|h
      · exact D.edge h
      · obtain ⟨b,hw',hu'⟩ := D.edge h; exact ⟨b,hu',hw'⟩
    obtain ⟨hzb,hcover⟩ := hu b hub
    have hzt : D.anc z (D.top w) := by
      rcases D.compare hzb (D.above hwb) with h|h
      · exact h
      · by_cases he : D.top w = z
        · rw [he]; exact D.refl _
        · exact ((not_lt_of_ge (hmin w hw)) (D.strict h he)).elim
    intro n hn
    refine ⟨D.trans hzt (D.above hn),?_⟩
    intro a hza han
    rcases D.compare han (D.above hn) with ht|ht
    · exact hcover a hza (D.trans ht (D.above hwb))
    · exact ⟨w,hw,D.connected hn ht han⟩
  have center : Hit D s z c := by
    rcases hstar v hv with h|h|⟨u,hu,ha,hb⟩
    · exact h ▸ start
    · exact step hc (.inr h) start
    · exact step hc (.inr ha) (step hu (.inr hb) start)
  refine ⟨z,⟨v,hv,D.vertex _⟩,?_⟩
  intro u hu
  rcases hstar u hu with rfl|h|⟨w,hw,ha,hb⟩
  · exact center
  · exact step hu (.inl h) center
  · exact step hu (.inl hb) (step hw (.inl ha) center)

private theorem wide (m : ℕ) (hm : 2 ≤ m) : Wide m := by
  intro N D
  classical
  obtain ⟨_,_,_,_,con,dis,touch,card⟩ := combinatorics m hm
  choose root prop using fun i => covering D _ (con i)
  let data : RootedBrambleData (PairBranchIndex m) (IncidenceVertex m) N :=
    { ancestor := D.anc, depth := D.lvl, branches := IncidenceBranch hm, bags := D.bags
      root := root, ancestor_refl := D.refl, ancestor_trans := D.trans
      ancestor_antisymm := D.antisymm, ancestors_comparable := D.compare
      depth_mono := D.mono, depth_strict := D.strict
      occurs_root := fun i => (prop i).1
      root_below_occurrence := by
        rintro i n ⟨v,hv,hn⟩
        exact ((prop i).2 v hv n hn).1
      interval := by
        rintro i a n ⟨v,hv,hn⟩
        exact ((prop i).2 v hv n hn).2 a
      pairwise_touch := by
        intro i j
        by_cases he : i=j
        · subst j; exact ⟨root i,(prop i).1,(prop i).1⟩
        obtain ⟨u,hu,v,hv,he⟩ := touch i j he
        obtain ⟨n,hu',hv'⟩ := D.edge he
        exact ⟨n,⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩
      disjoint_branches := fun {i j} => dis i j }
  letI : Nonempty (PairBranchIndex m) := ⟨.inr true⟩
  rw [← card]
  exact rootedBramble_bag_card data

namespace Expr
open MvPolynomial
variable {m n : ℕ} {R : Type} [CommRing R] (x : Input m → R)

private theorem product_eval (f : Fin n → Expr m) :
    (product f).eval x = ∏ i, (f i).eval x := by
  induction n with
  | zero => simp [product,eval]
  | succ n ih => rw [product,eval,Fin.prod_univ_succ,ih]

private theorem zero_horner (f z : Fin n → Expr m) (hz : ∀ i, (z i).eval x = 0) :
    (horner f z).eval x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [horner,eval,eval,hz,ih _ _ (fun i => hz i.succ),mul_zero,zero_add]

private theorem telescoping [CharP R 2] (f z : Fin n → Expr m) (c : R)
    (hz : ∀ i, (z i).eval x = (1+(f i).eval x)*c) :
    (horner f z).eval x = (1+∏ i, (f i).eval x)*c := by
  induction n with
  | zero => simp [horner,eval,CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [horner,eval,eval,hz,ih _ _ (fun i => hz i.succ),Fin.prod_univ_succ]
    let a := (f 0).eval x * c
    calc
      _ = (1 + (f 0).eval x * ∏ i : Fin n, (f i.succ).eval x)*c + (a+a) := by
        unfold a; ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

private theorem resources (f z : Fin n → Expr m) (t d : ℕ) (hdpos : 1 ≤ d)
    (hf : ∀ i, (f i).gates = 0 ∧ (f i).deg = 1)
    (hz : ∀ i, (z i).gates ≤ t ∧ (z i).deg ≤ d) :
    (horner f z).gates ≤ n*(t+2) ∧ (horner f z).deg ≤ (n-1)+d := by
  induction n with
  | zero => simp [horner,gates,deg]
  | succ n ih =>
    rw [horner]
    have ⟨hc,hd⟩ := ih (fun i => f i.succ) (fun i => z i.succ)
      (fun i => hf i.succ) (fun i => hz i.succ)
    obtain ⟨ht,hz'⟩ := hz 0
    simp only [gates,deg,(hf 0).1,(hf 0).2,Nat.succ_mul]
    cases n with
    | zero => simp only [horner,deg] at *; omega
    | succ n => omega

private theorem product_cost (f : Fin n → Expr m)
    (hf : ∀ i, (f i).gates = 0 ∧ (f i).deg = 1) :
    (product f).gates = n ∧ (product f).deg = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := ih (fun i => f i.succ) (fun i => hf i.succ)
    simp [product,gates,deg,(hf 0).1,(hf 0).2,h.1,h.2,add_comm]

private theorem degree_bound (e : Expr m) :
    (e.eval (X : Input m → MvPolynomial (Input m) (ZMod 2))).totalDegree ≤ e.deg := by
  induction e with
  | zero | one | var => simp [eval,deg]
  | add a b ia ib => exact (totalDegree_add _ _).trans (max_le_max ia ib)
  | mul a b ia ib => exact (totalDegree_mul _ _).trans (Nat.add_le_add ia ib)

theorem short (m : ℕ) (hm : 2 ≤ m) : Short m := by
  let y := inputs (m:=m) true
  let f := inputs (m:=m) false
  let z : Fin m → Fin m → Expr m := fun i j => var (.inr (.inr (i,j)))
  have inner (i : Fin m) := resources y (z i) 0 1 le_rfl
    (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨le_rfl,le_rfl⟩)
  have outer := resources f (fun i => horner y (z i)) (m*2) (m-1+1) (by omega)
    (fun _ => ⟨rfl,rfl⟩) inner
  have prod := product_cost f (fun _ => ⟨rfl,rfl⟩)
  refine ⟨?_,(degree_bound _).trans ?_,?_⟩
  · have eq : m*(m*2+2)=2*m*m+2*m := by ring
    rw [eq] at outer
    change ((0 + (0 + (product f).gates + 1 + 0 + 1) + 1) +
      (horner f (fun i => horner y (z i))).gates + 1) ≤ _
    omega
  · change max (max 1 (max 0 (product f).deg + 1)) (horner f (fun i => horner y (z i))).deg ≤ _
    omega
  intro R _ _ a b
  constructor
  · let r := assignment a b (fun _ => 0)
    have h (i : Fin m) := zero_horner r y (z i) (fun _ => rfl)
    have he := zero_horner r f (fun i => horner y (z i)) h
    change 0 + (1+(product f).eval r)*0 + (horner f (fun i => horner y (z i))).eval r = 0
    rw [he,mul_zero,zero_add,zero_add]
  · let r := assignment a b (falsify a b)
    have h (i : Fin m) : (horner y (z i)).eval r = (1+a i)*(1+∏ j, b j) := by
      rw [mul_comm]
      apply telescoping r y (z i) (1+a i)
      intro j
      exact mul_comm _ _
    have he := telescoping r f (fun i => horner y (z i)) (1+∏ j, b j) h
    change (∏ i, a i) + (1+(product f).eval r)*(∏ j, b j) +
      (horner f (fun i => horner y (z i))).eval r = 1
    rw [he,product_eval]
    let p := ∏ i, a i
    let q := ∏ j, b j
    change p + (1+p)*q + (1+p)*(1+q) = 1
    calc
      _ = 1 + (p+p) + ((1+p)*q+(1+p)*q) := by ring
      _ = _ := by simp [CharTwo.add_self_eq_zero]
end Expr

end P06WidePair

theorem solution : ∀ m : ℕ, 2 ≤ m → P06WidePair.Minimal m ∧ P06WidePair.Wide m ∧
    P06WidePair.Expr.Short m := by
  intro m hm
  obtain ⟨h1,h2,h3,h4,_⟩ := P06WidePair.combinatorics m hm
  exact ⟨⟨h1,h2,h3,h4⟩,P06WidePair.wide m hm,P06WidePair.Expr.short m hm⟩
