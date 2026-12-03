-- Prove2me | solution 1 for EfronBroadcast.Main.retrieval_resolution
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:27:50.332678+00:00
-- url     : https://prove2.me/submissions/57951fc4-b148-46af-8ed5-86f88ac4074e

import Mathlib
import Definitions.hex_0c.hex_c5.Def_EfronBroadcast_Main_Bisect
import Definitions.hex_5f.hex_64.Def_EfronBroadcast_Main_Ladder
set_option autoImplicit false
namespace EfronBroadcast.Main

def rmStep {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
    (counts : X → ℕ × ℕ) (st : BisectReceiver X × (List Bool → ℕ)) (x : X) :
    BisectReceiver X × (List Bool → ℕ) :=
  let σ := S.node x
  let l := (counts x).1
  let r := (counts x).2
  let goLeft := decide (st.2 σ < l)
  let node' := σ ++ [!goLeft]
  let w' := if goLeft then l else r
  let z' := if goLeft then Function.update st.2 σ (st.2 σ + 1) else st.2
  (⟨F, Function.update st.1.node x node', Function.update st.1.weight x w'⟩, z')

def rmOrder {X : Type} [DecidableEq X] (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) : List X :=
  (P.filter (fun x => x ∉ F)).mergeSort (fun x y =>
    (cnt x).1 > (cnt y).1 ∨ ((cnt x).1 = (cnt y).1 ∧ P.idxOf x ≤ P.idxOf y))

lemma receiverMove_eq {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) :
    receiverMove h A P S messages =
      ((rmOrder P (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0))).foldl
        (rmStep S (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0)))
        (⟨rejectCounts N h P S messages, S.node, S.weight⟩,
          fun σ => ((interval (σ ++ [false])) ∩ A).card)).1 := by
  unfold receiverMove
  rfl

lemma fold_rmStep {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
    (cnt : X → ℕ × ℕ) :
    ∀ (L : List X) (start : BisectReceiver X × (List Bool → ℕ)) (done : List X),
      start.1.F = F →
      (∀ z ∈ done, ∃ b, start.1.node z = S.node z ++ [b] ∧
        (start.1.weight z = (cnt z).1 ∨ start.1.weight z = (cnt z).2)) →
      (L.foldl (rmStep S F cnt) start).1.F = F ∧
      ∀ z ∈ done ++ L, ∃ b, (L.foldl (rmStep S F cnt) start).1.node z = S.node z ++ [b] ∧
        ((L.foldl (rmStep S F cnt) start).1.weight z = (cnt z).1 ∨
          (L.foldl (rmStep S F cnt) start).1.weight z = (cnt z).2)
  | [], start, done, hF, hd => by
    simp only [List.foldl_nil, List.append_nil]; exact ⟨hF, hd⟩
  | x :: L, start, done, hF, hd => by
    have := fold_rmStep S F cnt L (rmStep S F cnt start x) (done ++ [x]) (by simp [rmStep]) (by
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        refine ⟨!decide (start.2 (S.node z) < (cnt z).1), by simp [rmStep], ?_⟩
        simp only [rmStep, Function.update_self]
        split_ifs <;> simp
      · have hz' : z ∈ done := by simpa [hzx] using hz
        obtain ⟨b, h1, h2⟩ := hd z hz'
        refine ⟨b, ?_, ?_⟩
        · simp [rmStep, Function.update_of_ne hzx, h1]
        · simpa [rmStep, Function.update_of_ne hzx] using h2)
    simpa [List.foldl_cons, List.append_assoc] using this

lemma receiverMove_spec {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (S : BisectReceiver X) (messages : X → List BisectMessage) :
    (receiverMove h A P S messages).F = rejectCounts N h P S messages ∧
    ∀ x ∈ P, x ∉ (receiverMove h A P S messages).F → ∃ b l r,
      (receiverMove h A P S messages).node x = S.node x ++ [b] ∧
      firstCount (messages x) = some (l, r) ∧ l ≤ N / 2 ^ h ∧ r ≤ N / 2 ^ h ∧
      ((receiverMove h A P S messages).weight x = l ∨
        (receiverMove h A P S messages).weight x = r) := by
  rw [receiverMove_eq]
  obtain ⟨hF, hall⟩ := fold_rmStep S (rejectCounts N h P S messages)
    (fun x => (firstCount (messages x)).getD (0, 0))
    (rmOrder P (rejectCounts N h P S messages) (fun x => (firstCount (messages x)).getD (0, 0)))
    (⟨rejectCounts N h P S messages, S.node, S.weight⟩,
      fun σ => ((interval (σ ++ [false])) ∩ A).card) [] rfl (by simp)
  refine ⟨hF, ?_⟩
  intro x hx hxF
  rw [hF] at hxF
  have hmem : x ∈ rmOrder P (rejectCounts N h P S messages)
      (fun x => (firstCount (messages x)).getD (0, 0)) := by
    unfold rmOrder
    rw [List.mem_mergeSort]
    simp [hx, hxF]
  obtain ⟨b, hb1, hb2⟩ := hall x (by simpa using hmem)
  have hrej := hxF
  simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
    not_and] at hrej
  have hc := hrej.2 hx
  rcases hfc : firstCount (messages x) with _ | ⟨l, r⟩
  · simp [hfc] at hc
  · simp only [hfc, not_or, not_lt] at hc
    simp only [hfc, Option.getD_some] at hb2
    exact ⟨b, l, r, hb1, rfl, hc.1, hc.2.1, hb2⟩

lemma bisectState_zero {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) :
    bisectState k q A P W adv 0 = initialReceiver A P := by
  simp [bisectState, bisectHistory]

lemma not_corruptAt_of_correct' {n : ℕ} {a : Corruptions n} {p : Party n} (h : IsCorrect a p)
    (r : ℕ) : ¬ IsCorruptAt a r p := by
  rintro ⟨s, hs, -⟩
  simp [IsCorrect] at h
  simp [h] at hs

lemma bisectState_succ {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∃ msgs, bisectState k q A P W adv (h + 1) =
      receiverMove (h + 1) A P (bisectState k q A P W adv h) msgs := by
  have hb : (((bisectHistory k q A P W adv h).getLast?.map BisectLayer.after).getD
      ⟨initialReceiver A P, fun _ => [], fun _ => []⟩).receiver = bisectState k q A P W adv h := by
    unfold bisectState
    rcases (bisectHistory k q A P W adv h).getLast? with _ | l <;> simp
  have e : bisectState k q A P W adv (h + 1) = (bisectLayer k h q A P W adv
      (bisectHistory k q A P W adv h) (((bisectHistory k q A P W adv h).getLast?.map
        BisectLayer.after).getD ⟨initialReceiver A P, fun _ => [], fun _ => []⟩)).after.receiver := by
    simp [bisectState, bisectHistory]
  rw [e]
  simp only [bisectLayer, if_neg (not_corruptAt_of_correct' hq _), hb]
  exact ⟨_, rfl⟩

lemma survivor_spec {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv h).F →
      ((bisectState k q A P W adv h).node x).length = h := by
  induction h with
  | zero => intro x _ _; simp [bisectState_zero, initialReceiver]
  | succ h ih =>
    intro x hx hxF
    obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
    rw [he] at hxF ⊢
    obtain ⟨hF, hs⟩ := receiverMove_spec (h + 1) A P (bisectState k q A P W adv h) msgs
    obtain ⟨b, l, r, hn, -⟩ := hs x hx hxF
    have : x ∉ (bisectState k q A P W adv h).F := by
      intro hc; apply hxF; rw [hF]; unfold rejectCounts; exact Finset.mem_union_left _ hc
    rw [hn, List.length_append, ih x hx this]; rfl

lemma survivor_weight {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv (h + 1)).F →
      (bisectState k q A P W adv (h + 1)).weight x ≤ n / 2 ^ (h + 1) := by
  intro x hx hxF
  obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
  rw [he] at hxF ⊢
  obtain ⟨-, hs⟩ := receiverMove_spec (h + 1) A P (bisectState k q A P W adv h) msgs
  obtain ⟨b, l, r, -, -, hl, hr, hw⟩ := hs x hx hxF
  rcases hw with hw | hw <;> rw [hw] <;> assumption

/-! Interval tree facts. -/

lemma foldl_sub {α : Type} (g : Finset α → Bool → Finset α) (hg : ∀ I b, g I b ⊆ I) :
    ∀ (σ : List Bool) (I : Finset α), σ.foldl g I ⊆ I
  | [], I => by simp
  | b :: σ, I => by
    simp only [List.foldl_cons]
    exact (foldl_sub g hg σ (g I b)).trans (hg I b)

lemma foldl_disj {α : Type} (g : Finset α → Bool → Finset α) (hg : ∀ I b, g I b ⊆ I)
    (hd : ∀ I, Disjoint (g I false) (g I true)) :
    ∀ (σ τ : List Bool) (I : Finset α), σ.length = τ.length → σ ≠ τ →
      Disjoint (σ.foldl g I) (τ.foldl g I)
  | [], [], _, _, h => absurd rfl h
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: σ, b :: τ, I, hl, hne => by
    simp only [List.foldl_cons]
    by_cases hab : a = b
    · subst hab
      exact foldl_disj g hg hd σ τ (g I a) (by simpa using hl) (by simpa using hne)
    · refine Disjoint.mono (foldl_sub g hg σ _) (foldl_sub g hg τ _) ?_
      cases a <;> cases b <;> simp at hab
      · exact hd I
      · exact (hd I).symm

lemma interval_disjoint {n : ℕ} (σ τ : List Bool) (hl : σ.length = τ.length) (hne : σ ≠ τ) :
    Disjoint (interval (n := n) σ) (interval τ) := by
  unfold interval
  apply foldl_disj
  · intro I b
    simp only
    split_ifs
    · exact Finset.sdiff_subset
    · intro x hx
      rw [List.mem_toFinset] at hx
      have := List.mem_of_mem_take hx
      rw [List.mem_mergeSort] at this
      exact Finset.mem_toList.mp this
  · intro I
    simp only [Bool.false_eq_true, if_false, if_true]
    exact Finset.disjoint_sdiff
  · exact hl
  · exact hne

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Fold
variable {X : Type} [DecidableEq X] (S : BisectReceiver X) (F : Finset X)
  (cnt : X → ℕ × ℕ) (z₀ : List Bool → ℕ)

/-- Number of processed senders at `σ` that went left. -/
def leftCount (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) (σ : List Bool) : ℕ :=
  (D.toFinset.filter (fun y => S.node y = σ ∧ st.1.node y = σ ++ [false])).card

def FoldInv (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) : Prop :=
  st.1.F = F ∧
  (∀ y, y ∉ D → st.1.node y = S.node y) ∧
  (∀ y ∈ D, (st.1.node y = S.node y ++ [false] ∧ st.1.weight y = (cnt y).1) ∨
    (st.1.node y = S.node y ++ [true] ∧ st.1.weight y = (cnt y).2)) ∧
  (∀ σ, st.2 σ = z₀ σ + leftCount S st D σ) ∧
  (∀ y ∈ D, st.1.node y = S.node y ++ [false] →
    z₀ (S.node y) + leftCount S st D (S.node y) ≤ (cnt y).1) ∧
  (∀ y ∈ D, st.1.node y = S.node y ++ [true] →
    (cnt y).1 ≤ z₀ (S.node y) + leftCount S st D (S.node y))

lemma leftCount_step (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) (x : X)
    (hx : x ∉ D) (σ : List Bool) :
    leftCount S (rmStep S F cnt st x) (D ++ [x]) σ =
      leftCount S st D σ +
        (if S.node x = σ ∧ st.2 (S.node x) < (cnt x).1 then 1 else 0) := by
  unfold leftCount
  have hset : (D ++ [x]).toFinset = insert x D.toFinset := by
    ext y; simp
  rw [hset, Finset.filter_insert]
  have hcongr : D.toFinset.filter (fun y => S.node y = σ ∧
      (rmStep S F cnt st x).1.node y = σ ++ [false]) =
      D.toFinset.filter (fun y => S.node y = σ ∧ st.1.node y = σ ++ [false]) := by
    apply Finset.filter_congr
    intro y hy
    have hyx : y ≠ x := by rintro rfl; exact hx (List.mem_toFinset.mp hy)
    simp [rmStep, Function.update_of_ne hyx]
  have hxn : x ∉ D.toFinset.filter (fun y => S.node y = σ ∧
      (rmStep S F cnt st x).1.node y = σ ++ [false]) := by
    simp [hx]
  have hxc : (S.node x = σ ∧ (rmStep S F cnt st x).1.node x = σ ++ [false]) ↔
      (S.node x = σ ∧ st.2 (S.node x) < (cnt x).1) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      subst h1
      simp only [rmStep, Function.update_self] at h2
      simpa using h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      subst h1
      simp [rmStep, h2]
  by_cases hc : S.node x = σ ∧ st.2 (S.node x) < (cnt x).1
  · rw [if_pos (hxc.mpr hc), Finset.card_insert_of_notMem hxn, hcongr, if_pos hc]
  · rw [if_neg (fun h => hc (hxc.mp h)), hcongr, if_neg hc]; simp

lemma foldInv_step (st : BisectReceiver X × (List Bool → ℕ)) (D : List X) (x : X)
    (hI : FoldInv S F cnt z₀ st D) (hx : x ∉ D) (hle : ∀ y ∈ D, (cnt x).1 ≤ (cnt y).1) :
    FoldInv S F cnt z₀ (rmStep S F cnt st x) (D ++ [x]) := by
  obtain ⟨hF, hN, hW, hZ, hL, hR⟩ := hI
  have hlc := leftCount_step S F cnt st D x hx
  have hnode : ∀ y, y ≠ x → (rmStep S F cnt st x).1.node y = st.1.node y := by
    intro y hy; simp [rmStep, Function.update_of_ne hy]
  have hwt : ∀ y, y ≠ x → (rmStep S F cnt st x).1.weight y = st.1.weight y := by
    intro y hy; simp [rmStep, Function.update_of_ne hy]
  have hnx : (rmStep S F cnt st x).1.node x =
      S.node x ++ [!decide (st.2 (S.node x) < (cnt x).1)] := by simp [rmStep]
  have hwx : (rmStep S F cnt st x).1.weight x =
      if st.2 (S.node x) < (cnt x).1 then (cnt x).1 else (cnt x).2 := by
    simp [rmStep]
  have hzx : (rmStep S F cnt st x).2 = if st.2 (S.node x) < (cnt x).1 then
      Function.update st.2 (S.node x) (st.2 (S.node x) + 1) else st.2 := by
    simp [rmStep]
  refine ⟨by simp [rmStep], ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hyx : y ≠ x := by rintro rfl; simp at hy
    rw [hnode y hyx]; exact hN y (by simp_all)
  · intro y hy
    by_cases hyx : y = x
    · subst hyx
      rw [hnx, hwx]
      by_cases hg : st.2 (S.node y) < (cnt y).1 <;> simp [hg]
    · rw [hnode y hyx, hwt y hyx]
      exact hW y (by simpa [hyx] using hy)
  · intro σ
    rw [hlc, hzx]
    by_cases hg : st.2 (S.node x) < (cnt x).1
    · rw [if_pos hg]
      by_cases hσ : S.node x = σ
      · subst hσ
        rw [Function.update_self, if_pos ⟨rfl, hg⟩, hZ]
        omega
      · rw [Function.update_of_ne (Ne.symm hσ), hZ σ]; simp [hσ]
    · rw [if_neg hg, hZ σ]; simp [hg]
  · intro y hy hyl
    rw [hlc]
    by_cases hyx : y = x
    · subst hyx
      rw [hnx] at hyl
      have hg : st.2 (S.node y) < (cnt y).1 := by
        by_contra hg; simp [hg] at hyl
      rw [if_pos ⟨rfl, hg⟩]
      have := hZ (S.node y); omega
    · have hyD : y ∈ D := by simpa [hyx] using hy
      rw [hnode y hyx] at hyl
      have h1 := hL y hyD hyl
      split_ifs with hc
      · have h2 := hZ (S.node x)
        have h3 := hle y hyD
        rw [hc.1] at h2
        have h4 := hc.2
        rw [hc.1] at h4
        omega
      · omega
  · intro y hy hyr
    rw [hlc]
    by_cases hyx : y = x
    · subst hyx
      rw [hnx] at hyr
      have hg : ¬ st.2 (S.node y) < (cnt y).1 := by
        intro hg; simp [hg] at hyr
      have := hZ (S.node y); simp [hg]; omega
    · have hyD : y ∈ D := by simpa [hyx] using hy
      rw [hnode y hyx] at hyr
      have h1 := hR y hyD hyr
      split_ifs <;> omega

lemma foldInv_foldl : ∀ (L : List X) (st : BisectReceiver X × (List Bool → ℕ)) (D : List X),
    FoldInv S F cnt z₀ st D → (D ++ L).Nodup →
    (∀ y ∈ D, ∀ x ∈ L, (cnt x).1 ≤ (cnt y).1) →
    L.Pairwise (fun a b => (cnt b).1 ≤ (cnt a).1) →
    FoldInv S F cnt z₀ (L.foldl (rmStep S F cnt) st) (D ++ L)
  | [], st, D, hI, _, _, _ => by simpa using hI
  | x :: L, st, D, hI, hnd, hle, hpw => by
    rw [List.pairwise_cons] at hpw
    have hxD : x ∉ D := by
      intro h; rw [List.nodup_append] at hnd; exact hnd.2.2 x h x (by simp) rfl
    have key := foldInv_foldl L (rmStep S F cnt st x) (D ++ [x])
      (foldInv_step S F cnt z₀ st D x hI hxD (fun y hy => hle y hy x (by simp)))
      (by simpa using hnd)
      (by
        intro y hy z hz
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hle y hy z (by simp [hz])
        · exact hpw.1 z hz)
      hpw.2
    simpa [List.foldl_cons] using key

end Fold

lemma interval_snoc {n : ℕ} (σ : List Bool) (b : Bool) :
    interval (n := n) (σ ++ [b]) =
      (if b then interval (n := n) σ \ (((interval (n := n) σ).toList.mergeSort
          (fun x y => x.val ≤ y.val)).take ((interval (n := n) σ).card / 2)).toFinset
        else (((interval (n := n) σ).toList.mergeSort
          (fun x y => x.val ≤ y.val)).take ((interval (n := n) σ).card / 2)).toFinset) := by
  conv_lhs => unfold interval
  rw [List.foldl_append]
  rfl

lemma interval_nil {n : ℕ} : interval (n := n) [] = Finset.univ := by simp [interval]

lemma interval_split_card {n : ℕ} (σ : List Bool) (A : Finset (Fin n)) :
    ((interval (σ ++ [false])) ∩ A).card + ((interval (σ ++ [true])) ∩ A).card =
      ((interval σ) ∩ A).card := by
  rw [interval_snoc σ false, interval_snoc σ true]
  simp only [Bool.false_eq_true, if_false, if_true]
  set I := interval (n := n) σ
  set L := ((I.toList.mergeSort (fun x y => x.val ≤ y.val)).take (I.card / 2)).toFinset
  have hL : L ⊆ I := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have := List.mem_of_mem_take hx
    rw [List.mem_mergeSort] at this
    exact Finset.mem_toList.mp this
  have heq : I ∩ A = (L ∩ A) ∪ ((I \ L) ∩ A) := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : v ∈ L
      · exact Or.inl ⟨h3, h2⟩
      · exact Or.inr ⟨⟨h1, h3⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
      · exact ⟨hL h1, h2⟩
      · exact ⟨h1, h2⟩
  rw [heq, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro v h1 h2
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1

section Order
variable {X : Type} [DecidableEq X]

lemma rmOrder_mem (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) (x : X) :
    x ∈ rmOrder P F cnt ↔ x ∈ P ∧ x ∉ F := by
  simp [rmOrder]

lemma rmOrder_nodup (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) (hP : P.Nodup) :
    (rmOrder P F cnt).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (hP.filter _)

lemma rmOrder_pairwise (P : List X) (F : Finset X) (cnt : X → ℕ × ℕ) :
    (rmOrder P F cnt).Pairwise (fun a b => (cnt b).1 ≤ (cnt a).1) := by
  unfold rmOrder
  refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · intro a b hab
    simp only [decide_eq_true_eq] at hab
    omega

end Order

lemma count_invariant {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)
    (hq : IsCorrect adv.corruptions q) (hP : P.Nodup) (h : ℕ) :
    ∀ x ∈ P, x ∉ (bisectState k q A P W adv h).F →
      (P.toFinset.filter (fun y => y ∉ (bisectState k q A P W adv h).F ∧
        (bisectState k q A P W adv h).node y = (bisectState k q A P W adv h).node x)).card +
        ((interval ((bisectState k q A P W adv h).node x)) ∩ A).card ≤
        (bisectState k q A P W adv h).weight x := by
  induction h with
  | zero =>
    intro x _ _
    rw [bisectState_zero]
    simp only [initialReceiver, interval_nil, Finset.univ_inter]
    refine le_trans (Nat.add_le_add_right
      ((Finset.card_filter_le _ _).trans (List.toFinset_card_le P)) _) ?_
    omega
  | succ h ih =>
    intro x hx hxF
    obtain ⟨msgs, he⟩ := bisectState_succ k q A P W adv hq h
    rw [he] at hxF ⊢
    set S := bisectState k q A P W adv h with hS
    set F' := rejectCounts n (h + 1) P S msgs with hF'
    set cnt : Party n → ℕ × ℕ := fun x => (firstCount (msgs x)).getD (0, 0) with hcnt
    set z₀ : List Bool → ℕ := fun σ => ((interval (σ ++ [false])) ∩ A).card with hz₀
    set O := rmOrder P F' cnt with hO
    have hR := receiverMove_eq (h + 1) A P S msgs
    have hI := foldInv_foldl S F' cnt z₀ O (⟨F', S.node, S.weight⟩, z₀) []
      ⟨rfl, fun _ _ => rfl, by simp, by simp [leftCount], by simp, by simp⟩
      (by simpa using rmOrder_nodup P F' cnt hP) (by simp) (rmOrder_pairwise P F' cnt)
    rw [List.nil_append] at hI
    rw [hR] at hxF ⊢
    set fin := List.foldl (rmStep S F' cnt) (⟨F', S.node, S.weight⟩, z₀) O with hfin
    obtain ⟨hFF, -, hW, -, hL, hRt⟩ := hI
    rw [hFF] at hxF ⊢
    have hSF : S.F ⊆ F' := by
      intro y hy; rw [hF']; unfold rejectCounts; exact Finset.mem_union_left _ hy
    have hxS : x ∉ S.F := fun h => hxF (hSF h)
    have hxO : x ∈ O := (rmOrder_mem P F' cnt x).mpr ⟨hx, hxF⟩
    -- the rejection test
    have hrej := hxF
    rw [hF'] at hrej
    simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
      not_and] at hrej
    have hc := hrej.2 hx
    obtain ⟨l, r, hfc, hsum⟩ : ∃ l r, firstCount (msgs x) = some (l, r) ∧ S.weight x ≤ l + r := by
      rcases hfc : firstCount (msgs x) with _ | ⟨l, r⟩
      · simp [hfc] at hc
      · simp only [hfc, not_or, not_lt] at hc
        exact ⟨l, r, rfl, hc.2.2⟩
    have hcx : cnt x = (l, r) := by simp [hcnt, hfc]
    set σ := S.node x with hσ
    -- target sets
    have hT : ∀ b : Bool, P.toFinset.filter (fun y => y ∉ F' ∧ fin.1.node y = σ ++ [b]) =
        O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [b]) := by
      intro b
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hyP, hyF, hyn⟩
        have hyO : y ∈ O := (rmOrder_mem P F' cnt y).mpr ⟨hyP, hyF⟩
        refine ⟨hyO, ?_, hyn⟩
        rcases hW y hyO with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          exact List.append_inj_left' (h1.symm.trans hyn) rfl
      · rintro ⟨hyO, -, hyn⟩
        exact ⟨((rmOrder_mem P F' cnt y).mp hyO).1, ((rmOrder_mem P F' cnt y).mp hyO).2, hyn⟩
    have hsplit := interval_split_card σ A
    rcases hW x hxO with ⟨hn, hw⟩ | ⟨hn, hw⟩
    · rw [hn, hw, hT false]
      have := hL x hxO hn
      simp only [leftCount, hcx, hz₀, ← hσ] at this ⊢
      omega
    · rw [hn, hw, hT true]
      have h1 := hRt x hxO hn
      rw [hcx] at h1 hw ⊢
      simp only at h1 ⊢
      set G := O.toFinset.filter (fun y => S.node y = σ) with hG
      have hpart := Finset.card_filter_add_card_filter_not
        (s := G) (fun y => fin.1.node y = σ ++ [false])
      have e1 : G.filter (fun y => fin.1.node y = σ ++ [false]) =
          O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [false]) := by
        rw [hG, Finset.filter_filter]
      have e2 : G.filter (fun y => ¬ fin.1.node y = σ ++ [false]) =
          O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [true]) := by
        rw [hG, Finset.filter_filter]
        apply Finset.filter_congr
        intro y hy
        have hyO := List.mem_toFinset.mp hy
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases hW y hyO with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact absurd (h3.trans (by rw [h1])) h2
          · rw [h3, h1]
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [h2]; simp
      rw [e1, e2] at hpart
      have hGsub : G.card ≤ (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card := by
        apply Finset.card_le_card
        intro y hy
        rw [hG, Finset.mem_filter, List.mem_toFinset] at hy
        have := (rmOrder_mem P F' cnt y).mp hy.1
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨this.1, fun h => this.2 (hSF h), hy.2⟩
      have hih := ih x hx hxS
      simp only [leftCount, hz₀] at h1
      simp only [← hσ] at h1 hpart hih hGsub hsplit ⊢
      omega

end EfronBroadcast.Main


namespace EfronBroadcast.Main

lemma interval_card (k : ℕ) : ∀ τ : List Bool, τ.length ≤ k →
    (interval (n := 2 ^ k) τ).card = 2 ^ (k - τ.length) := by
  intro τ
  induction τ using List.reverseRecOn with
  | nil => intro _; simp [interval_nil]
  | append_singleton τ b ih =>
    intro hl
    simp only [List.length_append, List.length_singleton] at hl ⊢
    have hI := ih (by omega)
    rw [interval_snoc]
    set I := interval (n := 2 ^ k) τ
    set lo := (I.toList.mergeSort (fun x y => x.val ≤ y.val)).take (I.card / 2)
    have hnd : lo.Nodup :=
      ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList I)).sublist
        (List.take_sublist _ _)
    have hlo : lo.toFinset.card = I.card / 2 := by
      rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_mergeSort,
        Finset.length_toList]
      omega
    have hsub : lo.toFinset ⊆ I := by
      intro x hx
      rw [List.mem_toFinset] at hx
      have := List.mem_of_mem_take hx
      rw [List.mem_mergeSort] at this
      exact Finset.mem_toList.mp this
    obtain ⟨m, hm⟩ : ∃ m, k - τ.length = m + 1 := ⟨k - τ.length - 1, by omega⟩
    have hk : k - (τ.length + 1) = m := by omega
    rw [hk]
    rw [hm, pow_succ] at hI
    cases b
    · simp only [Bool.false_eq_true, if_false]; rw [hlo, hI]; simp
    · simp only [if_true]; rw [Finset.card_sdiff_of_subset hsub, hlo, hI]; omega

noncomputable def snap {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n) (h : ℕ) :
    BisectSnapshot n :=
  ((bisectHistory k q A P W adv h).getLast?.map BisectLayer.after).getD
    ⟨initialReceiver A P, fun _ => [], fun _ => []⟩

section Snap
variable {n : ℕ} (k : ℕ) (q : Party n) (A : Finset (Fin n))
    (P : List (Party n)) (W : Party n → Finset (Fin n)) (adv : BisectAdversary n)

lemma snap_receiver (h : ℕ) : (snap k q A P W adv h).receiver = bisectState k q A P W adv h := by
  unfold snap bisectState
  rcases (bisectHistory k q A P W adv h).getLast? with _ | l <;> simp

lemma snap_zero : snap k q A P W adv 0 = ⟨initialReceiver A P, fun _ => [], fun _ => []⟩ := by
  simp [snap, bisectHistory]

lemma snap_succ (h : ℕ) : snap k q A P W adv (h + 1) =
    (bisectLayer k h q A P W adv (bisectHistory k q A P W adv h) (snap k q A P W adv h)).after := by
  simp [snap, bisectHistory]

end Snap

lemma receiverMove_dir {N : ℕ} {X : Type} [DecidableEq X] (h : ℕ) (A : Finset (Fin N))
    (P : List X) (hP : P.Nodup) (S : BisectReceiver X) (messages : X → List BisectMessage)
    (x : X) (hx : x ∈ P) (hxF : x ∉ (receiverMove h A P S messages).F) :
    ((receiverMove h A P S messages).node x = S.node x ++ [false] ∧
      (receiverMove h A P S messages).weight x = ((firstCount (messages x)).getD (0, 0)).1) ∨
    ((receiverMove h A P S messages).node x = S.node x ++ [true] ∧
      (receiverMove h A P S messages).weight x = ((firstCount (messages x)).getD (0, 0)).2) := by
  rw [receiverMove_eq] at hxF ⊢
  set F' := rejectCounts N h P S messages
  set cnt : X → ℕ × ℕ := fun x => (firstCount (messages x)).getD (0, 0)
  set z₀ : List Bool → ℕ := fun σ => ((interval (σ ++ [false])) ∩ A).card
  have hI := foldInv_foldl S F' cnt z₀ (rmOrder P F' cnt) (⟨F', S.node, S.weight⟩, z₀) []
    ⟨rfl, fun _ _ => rfl, by simp, by simp [leftCount], by simp, by simp⟩
    (by simpa using rmOrder_nodup P F' cnt hP) (by simp) (rmOrder_pairwise P F' cnt)
  rw [List.nil_append] at hI
  obtain ⟨hFF, -, hW, -⟩ := hI
  rw [hFF] at hxF
  exact hW x ((rmOrder_mem P F' cnt x).mpr ⟨hx, hxF⟩)

lemma senderNode_child (σ : List Bool) (b : Bool) :
    senderNode σ [BisectMessage.node (σ ++ [b])] = σ ++ [b] := by
  cases b <;> simp [senderNode]

lemma valid_inv (k : ℕ) (q : Party (2 ^ k)) (A : Finset (Fin (2 ^ k)))
    (P : List (Party (2 ^ k))) (W : Party (2 ^ k) → Finset (Fin (2 ^ k)))
    (adv : BisectAdversary (2 ^ k)) (hq : IsCorrect adv.corruptions q) (hP : P.Nodup)
    (p : Party (2 ^ k)) (hpP : p ∈ P) (hp : IsCorrect adv.corruptions p)
    (hW0 : A.card + P.length ≤ (W p).card) :
    ∀ h ≤ k, p ∉ (bisectState k q A P W adv h).F ∧
      (bisectState k q A P W adv h).weight p ≤
        ((interval ((bisectState k q A P W adv h).node p)) ∩ W p).card ∧
      (h < k → senderNode ((snap k q A P W adv h).sender p) ((snap k q A P W adv h).inbox p) =
        (bisectState k q A P W adv h).node p) := by
  intro h
  induction h with
  | zero =>
    intro _
    rw [bisectState_zero, snap_zero]
    refine ⟨by simp [initialReceiver], ?_, ?_⟩
    · simpa [initialReceiver, interval_nil] using hW0
    · intro _; simp [senderNode, initialReceiver]
  | succ h ih =>
    intro hk
    obtain ⟨hF0, hw0, hs0⟩ := ih (by omega)
    have hs := hs0 (by omega)
    set B := snap k q A P W adv h with hB
    set S := bisectState k q A P W adv h with hS
    set L := bisectLayer k h q A P W adv (bisectHistory k q A P W adv h) B with hL
    have hBr : B.receiver = S := snap_receiver k q A P W adv h
    have hS1 : bisectState k q A P W adv (h + 1) = L.after.receiver := by
      rw [← snap_receiver, snap_succ]
    have hrecv : L.after.receiver = receiverMove (h + 1) A P S L.counts := by
      rw [← hBr]; simp [hL, bisectLayer, if_neg (not_corruptAt_of_correct' hq _)]
    have hcount : L.counts p = [honestCount (W p) (S.node p)] := by
      rw [← hs]; simp [hL, bisectLayer, hpP, if_neg (not_corruptAt_of_correct' hp _)]
    have hsend : L.after.sender p = S.node p := by
      rw [← hs]; simp [hL, bisectLayer, if_neg (not_corruptAt_of_correct' hp _)]
    have hinbox : L.after.inbox p = if h + 1 < k ∧ p ∈ P ∧ p ∉ L.after.receiver.F then
        [BisectMessage.node (L.after.receiver.node p)] else [] := by
      simp [hL, bisectLayer, if_neg (not_corruptAt_of_correct' hq _)]
    rw [hS1, hrecv]
    set R := receiverMove (h + 1) A P S L.counts with hR
    set σ := S.node p with hσ
    have hlen : σ.length = h := survivor_spec k q A P W adv hq h p hpP hF0
    set l := ((interval (σ ++ [false])) ∩ W p).card with hl
    set r := ((interval (σ ++ [true])) ∩ W p).card with hr
    have hfc : firstCount (L.counts p) = some (l, r) := by
      rw [hcount]; simp [firstCount, honestCount, hl, hr]
    have hcardc : ∀ b : Bool, ((interval (n := 2 ^ k) (σ ++ [b])) ∩ W p).card ≤ 2 ^ k / 2 ^ (h + 1) := by
      intro b
      refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
      rw [interval_card k (σ ++ [b]) (by simp; omega), Nat.pow_div (by omega) (by norm_num)]
      simp [hlen]
    have hsplit := interval_split_card σ (W p)
    have hpR : p ∉ R.F := by
      rw [(receiverMove_spec (h + 1) A P S L.counts).1]
      simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
        not_and]
      refine ⟨hF0, fun _ => ?_⟩
      rw [hfc]
      simp only [not_or, not_lt]
      exact ⟨hcardc false, hcardc true, by omega⟩
    have hdir := receiverMove_dir (h + 1) A P hP S L.counts p hpP hpR
    rw [hfc] at hdir
    simp only [Option.getD_some] at hdir
    refine ⟨hpR, ?_, ?_⟩
    · rcases hdir with ⟨hn, hw⟩ | ⟨hn, hw⟩ <;> rw [hn, hw]
    · intro hk'
      rw [snap_succ, ← hL, hsend, hinbox, hrecv, if_pos ⟨hk', hpP, hpR⟩]
      rw [← hR] at hdir
      rcases hdir with ⟨hn, -⟩ | ⟨hn, -⟩ <;> rw [hn] <;> exact senderNode_child _ _

end EfronBroadcast.Main


namespace EfronBroadcast.Main

/-- Bisect's receiver run for `h` layers on arbitrary delivered counts. -/
noncomputable def iterB {X : Type} [DecidableEq X] {N : ℕ} (A : Finset (Fin N)) (V : List X)
    (msgs : ℕ → X → List BisectMessage) : ℕ → BisectReceiver X
  | 0 => initialReceiver A V
  | h + 1 => receiverMove (h + 1) A V (iterB A V msgs h) (msgs h)

section IterB
variable {X : Type} [DecidableEq X] {N : ℕ} (A : Finset (Fin N)) (V : List X)
  (msgs : ℕ → X → List BisectMessage)

lemma iterB_zero : iterB A V msgs 0 = initialReceiver A V := rfl
lemma iterB_succ (h : ℕ) : iterB A V msgs (h + 1) =
    receiverMove (h + 1) A V (iterB A V msgs h) (msgs h) := rfl

lemma iterB_agree (msgs' : ℕ → X → List BisectMessage) :
    ∀ h, (∀ i < h, msgs i = msgs' i) → iterB A V msgs h = iterB A V msgs' h
  | 0, _ => rfl
  | h + 1, hag => by
    rw [iterB_succ, iterB_succ, iterB_agree msgs' h (fun i hi => hag i (by omega)),
      hag h (by omega)]

lemma iterB_len : ∀ h, ∀ x ∈ V, x ∉ (iterB A V msgs h).F → ((iterB A V msgs h).node x).length = h
  | 0 => by intro x _ _; simp [iterB_zero, initialReceiver]
  | h + 1 => by
    intro x hx hxF
    rw [iterB_succ] at hxF ⊢
    obtain ⟨hF, hs⟩ := receiverMove_spec (h + 1) A V (iterB A V msgs h) (msgs h)
    obtain ⟨b, l, r, hn, -⟩ := hs x hx hxF
    have : x ∉ (iterB A V msgs h).F := by
      intro hc; apply hxF; rw [hF]; unfold rejectCounts; exact Finset.mem_union_left _ hc
    rw [hn, List.length_append, iterB_len h x hx this]; rfl

lemma iterB_weight (h : ℕ) : ∀ x ∈ V, x ∉ (iterB A V msgs (h + 1)).F →
    (iterB A V msgs (h + 1)).weight x ≤ N / 2 ^ (h + 1) := by
  intro x hx hxF
  rw [iterB_succ] at hxF ⊢
  obtain ⟨-, hs⟩ := receiverMove_spec (h + 1) A V (iterB A V msgs h) (msgs h)
  obtain ⟨b, l, r, -, -, hl, hr, hw⟩ := hs x hx hxF
  rcases hw with hw | hw <;> rw [hw] <;> assumption

end IterB

lemma iterB_count {X : Type} [DecidableEq X] {n : ℕ} (A : Finset (Fin n)) (P : List X)
    (MM : ℕ → X → List BisectMessage) (hP : P.Nodup) (h : ℕ) :
    ∀ x ∈ P, x ∉ (iterB A P MM h).F →
      (P.toFinset.filter (fun y => y ∉ (iterB A P MM h).F ∧
        (iterB A P MM h).node y = (iterB A P MM h).node x)).card +
        ((interval ((iterB A P MM h).node x)) ∩ A).card ≤
        (iterB A P MM h).weight x := by
  induction h with
  | zero =>
    intro x _ _
    rw [iterB_zero]
    simp only [initialReceiver, interval_nil, Finset.univ_inter]
    refine le_trans (Nat.add_le_add_right
      ((Finset.card_filter_le _ _).trans (List.toFinset_card_le P)) _) ?_
    omega
  | succ h ih =>
    intro x hx hxF
    rw [iterB_succ] at hxF ⊢
    set msgs := MM h with hmsgs
    set S := iterB A P MM h with hS
    set F' := rejectCounts n (h + 1) P S msgs with hF'
    set cnt : X → ℕ × ℕ := fun x => (firstCount (msgs x)).getD (0, 0) with hcnt
    set z₀ : List Bool → ℕ := fun σ => ((interval (σ ++ [false])) ∩ A).card with hz₀
    set O := rmOrder P F' cnt with hO
    have hR := receiverMove_eq (h + 1) A P S msgs
    have hI := foldInv_foldl S F' cnt z₀ O (⟨F', S.node, S.weight⟩, z₀) []
      ⟨rfl, fun _ _ => rfl, by simp, by simp [leftCount], by simp, by simp⟩
      (by simpa using rmOrder_nodup P F' cnt hP) (by simp) (rmOrder_pairwise P F' cnt)
    rw [List.nil_append] at hI
    rw [hR] at hxF ⊢
    set fin := List.foldl (rmStep S F' cnt) (⟨F', S.node, S.weight⟩, z₀) O with hfin
    obtain ⟨hFF, -, hW, -, hL, hRt⟩ := hI
    rw [hFF] at hxF ⊢
    have hSF : S.F ⊆ F' := by
      intro y hy; rw [hF']; unfold rejectCounts; exact Finset.mem_union_left _ hy
    have hxS : x ∉ S.F := fun h => hxF (hSF h)
    have hxO : x ∈ O := (rmOrder_mem P F' cnt x).mpr ⟨hx, hxF⟩
    -- the rejection test
    have hrej := hxF
    rw [hF'] at hrej
    simp only [rejectCounts, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or,
      not_and] at hrej
    have hc := hrej.2 hx
    obtain ⟨l, r, hfc, hsum⟩ : ∃ l r, firstCount (msgs x) = some (l, r) ∧ S.weight x ≤ l + r := by
      rcases hfc : firstCount (msgs x) with _ | ⟨l, r⟩
      · simp [hfc] at hc
      · simp only [hfc, not_or, not_lt] at hc
        exact ⟨l, r, rfl, hc.2.2⟩
    have hcx : cnt x = (l, r) := by simp [hcnt, hfc]
    set σ := S.node x with hσ
    -- target sets
    have hT : ∀ b : Bool, P.toFinset.filter (fun y => y ∉ F' ∧ fin.1.node y = σ ++ [b]) =
        O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [b]) := by
      intro b
      ext y
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hyP, hyF, hyn⟩
        have hyO : y ∈ O := (rmOrder_mem P F' cnt y).mpr ⟨hyP, hyF⟩
        refine ⟨hyO, ?_, hyn⟩
        rcases hW y hyO with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
          exact List.append_inj_left' (h1.symm.trans hyn) rfl
      · rintro ⟨hyO, -, hyn⟩
        exact ⟨((rmOrder_mem P F' cnt y).mp hyO).1, ((rmOrder_mem P F' cnt y).mp hyO).2, hyn⟩
    have hsplit := interval_split_card σ A
    rcases hW x hxO with ⟨hn, hw⟩ | ⟨hn, hw⟩
    · rw [hn, hw, hT false]
      have := hL x hxO hn
      simp only [leftCount, hcx, hz₀, ← hσ] at this ⊢
      omega
    · rw [hn, hw, hT true]
      have h1 := hRt x hxO hn
      rw [hcx] at h1 hw ⊢
      simp only at h1 ⊢
      set G := O.toFinset.filter (fun y => S.node y = σ) with hG
      have hpart := Finset.card_filter_add_card_filter_not
        (s := G) (fun y => fin.1.node y = σ ++ [false])
      have e1 : G.filter (fun y => fin.1.node y = σ ++ [false]) =
          O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [false]) := by
        rw [hG, Finset.filter_filter]
      have e2 : G.filter (fun y => ¬ fin.1.node y = σ ++ [false]) =
          O.toFinset.filter (fun y => S.node y = σ ∧ fin.1.node y = σ ++ [true]) := by
        rw [hG, Finset.filter_filter]
        apply Finset.filter_congr
        intro y hy
        have hyO := List.mem_toFinset.mp hy
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases hW y hyO with ⟨h3, -⟩ | ⟨h3, -⟩
          · exact absurd (h3.trans (by rw [h1])) h2
          · rw [h3, h1]
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rw [h2]; simp
      rw [e1, e2] at hpart
      have hGsub : G.card ≤ (P.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card := by
        apply Finset.card_le_card
        intro y hy
        rw [hG, Finset.mem_filter, List.mem_toFinset] at hy
        have := (rmOrder_mem P F' cnt y).mp hy.1
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨this.1, fun h => this.2 (hSF h), hy.2⟩
      have hih := ih x hx hxS
      simp only [leftCount, hz₀] at h1
      simp only [← hσ] at h1 hpart hih hGsub hsplit ⊢
      omega

/-- Claim 17 for Bisect run on arbitrary counts, `k ≥ 1`. -/
lemma iterB_leaf {X : Type} [DecidableEq X] (k : ℕ) (hk : 1 ≤ k) (A : Finset (Fin (2 ^ k)))
    (V : List X) (msgs : ℕ → X → List BisectMessage) (hV : V.Nodup) (x y : X) (v : Fin (2 ^ k))
    (hx : leafOutput V (iterB A V msgs k) x = some v)
    (hy : leafOutput V (iterB A V msgs k) y = some v) : x = y ∧ v ∉ A := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set S := iterB A V msgs (m + 1) with hS
  have hj : ∀ p, leafOutput V S p = some v → p ∈ V ∧ p ∉ S.F ∧ v ∈ interval (S.node p) := by
    intro p hv
    simp only [leafOutput] at hv
    split_ifs at hv with hc
    exact ⟨hc.1, hc.2, Finset.mem_toList.mp (List.mem_of_mem_head? hv)⟩
  have hkey : ∀ x ∈ V, x ∉ S.F → ((interval (S.node x)) ∩ A).card = 0 ∧
      (V.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card ≤ 1 := by
    intro x hx hxF
    have h1 := iterB_count A V msgs hV (m + 1) x hx hxF
    have h2 := iterB_weight A V msgs m x hx hxF
    rw [Nat.div_self (by positivity)] at h2
    rw [← hS] at h1 h2
    have h3 : 1 ≤ (V.toFinset.filter (fun y => y ∉ S.F ∧ S.node y = S.node x)).card :=
      Finset.card_pos.mpr ⟨x, by simp [hx, hxF]⟩
    omega
  obtain ⟨hxV, hxF, hvx⟩ := hj x hx
  obtain ⟨hyV, hyF, hvy⟩ := hj y hy
  refine ⟨?_, ?_⟩
  · by_contra hne
    by_cases hn : S.node x = S.node y
    · have h1 := (hkey x hxV hxF).2
      have h2 : 1 < (V.toFinset.filter (fun z => z ∉ S.F ∧ S.node z = S.node x)).card :=
        Finset.one_lt_card.mpr ⟨x, by simp [hxV, hxF], y, by simp [hyV, hyF, hn], hne⟩
      omega
    · have hd := interval_disjoint (n := 2 ^ (m + 1)) (S.node x) (S.node y)
        (by rw [iterB_len A V msgs _ x hxV hxF, iterB_len A V msgs _ y hyV hyF]) hn
      exact Finset.disjoint_left.mp hd hvx hvy
  · intro hvA
    have h0 := (hkey x hxV hxF).1
    rw [Finset.card_eq_zero] at h0
    have : v ∈ (interval (S.node x)) ∩ A := Finset.mem_inter.mpr ⟨hvx, hvA⟩
    rw [h0] at this
    simp at this

/-! `toChunks` concatenates back to the list. -/

lemma toChunks_go_flatten {α : Type} (n : ℕ) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)),
    (List.toChunks.go n xs acc₁ acc₂).flatten = acc₂.toList.flatten ++ acc₁.toList ++ xs
  | [], acc₁, acc₂ => by simp [List.toChunks.go]
  | x :: xs, acc₁, acc₂ => by
    unfold List.toChunks.go
    split_ifs
    · rw [toChunks_go_flatten n xs]; simp
    · rw [toChunks_go_flatten n xs]; simp

lemma flatten_toChunks {α : Type} (n : ℕ) (l : List α) : (l.toChunks n).flatten = l := by
  rcases l with _ | ⟨x, xs⟩
  · simp [List.toChunks]
  · rcases n with _ | n
    · simp [List.toChunks]
    · simp only [List.toChunks]
      rw [toChunks_go_flatten]; simp

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Mono
variable {n k : ℕ}

/-- Monotonicity facts for the receiver: the initial values stay, and blamed or current senders
are original senders. -/
def RecvMono (A₀ : Finset (Fin (2 ^ k))) (P₀ : List (Party n)) (S : LadderReceiver n k) : Prop :=
  A₀ ⊆ S.A ∧ (∀ p ∈ S.F, p ∈ P₀) ∧ (∀ p ∈ S.P, p ∈ P₀)

variable (A₀ : Finset (Fin (2 ^ k))) (P₀ : List (Party n))

lemma recvMono_startAttempt (M s : ℕ) (S : LadderReceiver n k) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (startAttempt M s S) := by
  unfold startAttempt; split_ifs <;> exact h

lemma recvMono_moveGroups (h' : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : RecvMono A₀ P₀ S) : RecvMono A₀ P₀ (moveGroups h' S inbox) := by
  unfold moveGroups; exact h

lemma recvMono_finishBisect (S : LadderReceiver n k) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (finishBisect S) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold finishBisect
  refine ⟨h1, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact h2 p hp
    · exact h3 p hp.1
  · intro p hp
    exact h3 p (List.mem_of_mem_filter hp)

lemma recvMono_collectData (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : RecvMono A₀ P₀ S) : RecvMono A₀ P₀ (collectData S inbox) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold collectData
  refine ⟨h1.trans Finset.subset_union_left, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hp
    rcases hp with hp | hp
    · exact h2 p hp
    · exact h3 p hp.1
  · intro p hp
    exact h3 p (List.mem_of_mem_filter hp)

lemma recvMono_recv (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (h : RecvMono A₀ P₀ S) :
    RecvMono A₀ P₀ (ladderReceiverRecv cfg r S inbox) := by
  unfold ladderReceiverRecv
  simp only
  split_ifs
  · exact h
  all_goals first
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_finishBisect A₀ P₀ _ (recvMono_moveGroups A₀ P₀ _ _ _ h)))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_finishBisect A₀ P₀ _ h))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _
        (recvMono_moveGroups A₀ P₀ _ _ _ h))
    | exact recvMono_startAttempt A₀ P₀ _ _ _ (recvMono_collectData A₀ P₀ _ _ h)
    | exact recvMono_finishBisect A₀ P₀ _ (recvMono_moveGroups A₀ P₀ _ _ _ h)
    | exact recvMono_finishBisect A₀ P₀ _ h
    | exact recvMono_moveGroups A₀ P₀ _ _ _ h
    | exact h

end Mono

lemma ladderRecvState_zero {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) :
    ladderRecvState I adv 0 = startAttempt I.M 0 ⟨I.A, I.P, ∅, false, 0, [], [], fun _ => ∅⟩ := by
  simp [ladderRecvState, globalState, ladderMachine, ladderLocalInit]

lemma ladderRecvState_succ {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) : ∃ inbox, ladderRecvState I adv (r + 1) =
      ladderReceiverRecv I.toLadderConfig r (ladderRecvState I adv r) inbox := by
  exact ⟨_, rfl⟩

lemma ladder_recvMono {n k : ℕ} (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k))
    (r : ℕ) : RecvMono I.A I.P (ladderRecvState I adv r) := by
  induction r with
  | zero =>
    rw [ladderRecvState_zero]
    apply recvMono_startAttempt
    exact ⟨subset_rfl, by simp, fun p hp => hp⟩
  | succ r ih =>
    obtain ⟨inbox, he⟩ := ladderRecvState_succ I adv r
    rw [he]
    exact recvMono_recv I.A I.P _ _ _ _ ih

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Attempt
variable {n k : ℕ}

/-- The receiver state with its Bisect receivers replaced. -/
def withBisect (S : LadderReceiver n k) (b : List (BisectReceiver (Party n × ℕ))) :
    LadderReceiver n k := { S with bisect := b }

@[simp] lemma withBisect_A (S : LadderReceiver n k) (b) : (withBisect S b).A = S.A := rfl
@[simp] lemma withBisect_P (S : LadderReceiver n k) (b) : (withBisect S b).P = S.P := rfl
@[simp] lemma withBisect_F (S : LadderReceiver n k) (b) : (withBisect S b).F = S.F := rfl
@[simp] lemma withBisect_done (S : LadderReceiver n k) (b) : (withBisect S b).done = S.done := rfl
@[simp] lemma withBisect_d (S : LadderReceiver n k) (b) : (withBisect S b).d = S.d := rfl
@[simp] lemma withBisect_groups (S : LadderReceiver n k) (b) :
    (withBisect S b).groups = S.groups := rfl
@[simp] lemma withBisect_bisect (S : LadderReceiver n k) (b) : (withBisect S b).bisect = b := rfl
@[simp] lemma withBisect_query (S : LadderReceiver n k) (b) :
    (withBisect S b).query = S.query := rfl
@[simp] lemma withBisect_withBisect (S : LadderReceiver n k) (b b') :
    withBisect (withBisect S b) b' = withBisect S b' := rfl

lemma recv_unfold (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (hE : ¬ ladderE k ≤ r) (hd : S.done = false) :
    ladderReceiverRecv cfg r S inbox =
      (if roundOffset k r = 2 * k + 3 then startAttempt cfg.M (roundScale k (r + 1))
        (collectData (if roundOffset k r = 2 * k + 1 then finishBisect
          (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧ (roundOffset k r - 1) / 2 ≤ k
            then moveGroups ((roundOffset k r - 1) / 2) S inbox else S)
          else (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧
            (roundOffset k r - 1) / 2 ≤ k then moveGroups ((roundOffset k r - 1) / 2) S inbox else S))
          inbox)
      else (if roundOffset k r = 2 * k + 1 then finishBisect
          (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧ (roundOffset k r - 1) / 2 ≤ k
            then moveGroups ((roundOffset k r - 1) / 2) S inbox else S)
          else (if roundOffset k r % 2 = 1 ∧ 1 ≤ (roundOffset k r - 1) / 2 ∧
            (roundOffset k r - 1) / 2 ≤ k then moveGroups ((roundOffset k r - 1) / 2) S inbox else S))) := by
  unfold ladderReceiverRecv
  rw [if_neg (by rw [hd]; simp [hE])]

lemma recv_done (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) (hd : S.done = true) :
    ladderReceiverRecv cfg r S inbox = S := by
  unfold ladderReceiverRecv
  rw [if_pos (Or.inr hd)]

lemma roundOffset_attempt (a i : ℕ) (hi : i < attemptLength k) :
    roundOffset k (a * attemptLength k + i) = i + 1 := by
  have : (a * attemptLength k + i) % attemptLength k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hi
  simp only [roundOffset, this]

lemma zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map (fun g => (g, f g))
  | [] => rfl
  | x :: l => by simp [zip_map_self f l]

lemma moveGroups_map (h : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (f : List (Party n) → BisectReceiver (Party n × ℕ)) (hb : S.bisect = S.groups.map f) :
    ∃ c, moveGroups h S inbox = withBisect S (S.groups.map (fun g =>
      receiverMove h S.A (virtualSenders g S.d) (f g) c)) := by
  refine ⟨?c, ?_⟩
  rotate_left
  unfold moveGroups
  rw [hb, zip_map_self]
  simp only [List.map_map]
  rfl

lemma ladderRecvState_succ' (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∃ inbox, ladderRecvState I adv (r + 1) =
      ladderReceiverRecv I.toLadderConfig r (ladderRecvState I adv r) inbox := ⟨_, rfl⟩

/-- Within an attempt, before line 10: only the Bisect receivers change, by `iterB`. -/
lemma attempt_pre (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ)
    (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d))) :
    ∀ j ≤ 2 * k, ∃ msgs : ℕ → Party n × ℕ → List BisectMessage,
      ladderRecvState I adv (a * attemptLength k + j) =
        withBisect (ladderRecvState I adv (a * attemptLength k))
          ((ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
            iterB (ladderRecvState I adv (a * attemptLength k)).A
              (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d) msgs ((j - 1) / 2))) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ _ => [], ?_⟩
    simp only [Nat.add_zero, Nat.zero_sub, Nat.zero_div, iterB_zero]
    rw [← hb]
    rfl
  | succ j ih =>
    intro hj
    obtain ⟨msgs, he⟩ := ih (by omega)
    obtain ⟨inbox, hs⟩ := ladderRecvState_succ' I adv (a * attemptLength k + j)
    rw [Nat.add_succ, hs, he]
    have hL : attemptLength k = 2 * k + 3 := rfl
    have hE : ¬ ladderE k ≤ a * attemptLength k + j := by
      have : a * attemptLength k + attemptLength k ≤ ladderE k := by
        rw [← Nat.succ_mul]; exact hsched
      omega
    rw [recv_unfold _ _ _ _ hE (by simpa using hd), roundOffset_attempt a j (by rw [hL]; omega)]
    rw [if_neg (by omega), if_neg (by omega)]
    try simp only [Nat.add_sub_cancel]
    by_cases hm : (j + 1) % 2 = 1 ∧ 1 ≤ j / 2 ∧ j / 2 ≤ k
    · rw [if_pos hm]
      obtain ⟨c, hc⟩ := moveGroups_map (j / 2)
        (withBisect S₀ (S₀.groups.map (fun g =>
            iterB S₀.A (virtualSenders g S₀.d) msgs ((j - 1) / 2)))) inbox
        (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs ((j - 1) / 2)) (by simp)
      rw [hc]
      simp only [withBisect_withBisect, withBisect_groups, withBisect_A, withBisect_d]
      refine ⟨Function.update msgs ((j - 1) / 2) c, ?_⟩
      have hj2 : j / 2 = (j - 1) / 2 + 1 := by omega
      try simp only [Nat.add_sub_cancel]
      congr 1
      apply List.map_congr_left
      intro g _
      rw [hj2, iterB_succ, Function.update_self]
      congr 1
      exact iterB_agree _ _ _ _ _ (fun i hi => by rw [Function.update_of_ne (by omega)])
    · rw [if_neg hm]
      refine ⟨msgs, ?_⟩
      try simp only [Nat.add_sub_cancel]
      have : j / 2 = (j - 1) / 2 := by omega
      rw [this]

/-- The end of an attempt: lines 10--14 and the next attempt's start. -/
lemma attempt_end (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (a : ℕ)
    (hsched : (a + 1) * attemptLength k ≤ ladderE k)
    (hd : (ladderRecvState I adv (a * attemptLength k)).done = false)
    (hb : (ladderRecvState I adv (a * attemptLength k)).bisect =
      (ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
        initialReceiver (ladderRecvState I adv (a * attemptLength k)).A
          (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d))) :
    ∃ (msgs : ℕ → Party n × ℕ → List BisectMessage) (inbox : List (Party n × LadderMsg n k)),
      ladderRecvState I adv ((a + 1) * attemptLength k) =
        startAttempt I.M (roundScale k ((a + 1) * attemptLength k))
          (collectData (finishBisect (withBisect (ladderRecvState I adv (a * attemptLength k))
            ((ladderRecvState I adv (a * attemptLength k)).groups.map (fun g =>
              iterB (ladderRecvState I adv (a * attemptLength k)).A
                (virtualSenders g (ladderRecvState I adv (a * attemptLength k)).d) msgs k))))
            inbox) := by
  set S₀ := ladderRecvState I adv (a * attemptLength k) with hS₀
  have hL : attemptLength k = 2 * k + 3 := rfl
  have hE : ∀ j < attemptLength k, ¬ ladderE k ≤ a * attemptLength k + j := by
    intro j hj
    have : a * attemptLength k + attemptLength k ≤ ladderE k := by
      rw [← Nat.succ_mul]; exact hsched
    omega
  obtain ⟨msgs, he⟩ := attempt_pre I adv a hsched hd hb (2 * k) le_rfl
  -- round 2k: the last Bisect move, then line 10
  obtain ⟨in1, hs1⟩ := ladderRecvState_succ' I adv (a * attemptLength k + 2 * k)
  rw [he] at hs1
  rw [recv_unfold _ _ _ _ (hE _ (by omega)) (by simpa using hd),
    roundOffset_attempt a _ (by omega), if_neg (by omega), if_pos rfl] at hs1
  obtain ⟨msgs', hU⟩ : ∃ msgs' : ℕ → Party n × ℕ → List BisectMessage,
      (if (2 * k + 1) % 2 = 1 ∧ 1 ≤ (2 * k + 1 - 1) / 2 ∧ (2 * k + 1 - 1) / 2 ≤ k then
        moveGroups ((2 * k + 1 - 1) / 2) (withBisect S₀ (S₀.groups.map (fun g =>
          iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)))) in1
        else withBisect S₀ (S₀.groups.map (fun g =>
          iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)))) =
      withBisect S₀ (S₀.groups.map (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs' k)) := by
    by_cases hk : 1 ≤ k
    · rw [if_pos ⟨by omega, by omega, by omega⟩]
      obtain ⟨c, hc⟩ := moveGroups_map ((2 * k + 1 - 1) / 2)
        (withBisect S₀ (S₀.groups.map (fun g =>
            iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)))) in1
        (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs ((2 * k - 1) / 2)) (by simp)
      rw [hc]
      simp only [withBisect_withBisect, withBisect_groups, withBisect_A, withBisect_d]
      refine ⟨Function.update msgs ((2 * k - 1) / 2) c, ?_⟩
      have h1 : (2 * k + 1 - 1) / 2 = (2 * k - 1) / 2 + 1 := by omega
      have h2 : k = (2 * k - 1) / 2 + 1 := by omega
      congr 1
      apply List.map_congr_left
      intro g _
      rw [h1, congrArg (iterB S₀.A (virtualSenders g S₀.d)
        (Function.update msgs ((2 * k - 1) / 2) c)) h2]
      rw [iterB_succ, Function.update_self]
      congr 1
      exact iterB_agree _ _ _ _ _ (fun i hi => by rw [Function.update_of_ne (by omega)])
    · rw [if_neg (by omega)]
      refine ⟨msgs, ?_⟩
      have : k = 0 := by omega
      subst this
      rfl
  rw [hU] at hs1
  -- round 2k + 1: nothing happens
  obtain ⟨in2, hs2⟩ := ladderRecvState_succ' I adv (a * attemptLength k + 2 * k + 1)
  rw [show a * attemptLength k + 2 * k + 1 = a * attemptLength k + (2 * k + 1) by ring] at hs2
  rw [show a * attemptLength k + (2 * k + 1) + 1 = a * attemptLength k + (2 * k + 2) by ring] at hs2
  rw [show a * attemptLength k + (2 * k + 1) = a * attemptLength k + 2 * k + 1 by ring] at hs2
  rw [hs1] at hs2
  have hdf : (finishBisect (withBisect S₀ (S₀.groups.map (fun g =>
      iterB S₀.A (virtualSenders g S₀.d) msgs' k)))).done = false := by
    simpa [finishBisect] using hd
  rw [show a * attemptLength k + 2 * k + 1 = a * attemptLength k + (2 * k + 1) by ring] at hs2
  rw [recv_unfold _ _ _ _ (hE _ (by omega)) hdf, roundOffset_attempt a _ (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs2
  -- round 2k + 2: lines 13--14 and the next attempt's start
  obtain ⟨in3, hs3⟩ := ladderRecvState_succ' I adv (a * attemptLength k + (2 * k + 2))
  rw [hs2, recv_unfold _ _ _ _ (hE _ (by omega)) hdf, roundOffset_attempt a _ (by omega),
    if_pos rfl, if_neg (by omega), if_neg (by omega)] at hs3
  refine ⟨msgs', in3, ?_⟩
  have e : (a + 1) * attemptLength k = a * attemptLength k + (2 * k + 2) + 1 := by
    rw [Nat.succ_mul, hL]; ring
  rw [e, hs3]

lemma attempt_frozen (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ)
    (hd : (ladderRecvState I adv r).done = true) :
    ∀ i, ladderRecvState I adv (r + i) = ladderRecvState I adv r
  | 0 => rfl
  | i + 1 => by
    obtain ⟨inbox, hs⟩ := ladderRecvState_succ' I adv (r + i)
    rw [← Nat.add_assoc, hs, attempt_frozen I adv r hd i, recv_done _ _ _ _ hd]

end Attempt

end EfronBroadcast.Main


namespace EfronBroadcast.Main

section Bnd
variable {n k : ℕ}

/-- The receiver's state at an attempt boundary. -/
def Bnd (M : ℕ) (S : LadderReceiver n k) : Prop :=
  S.P.Nodup ∧ (S.done = true → S.groups = []) ∧
  (S.done = false → S.groups.flatten = S.P ∧
    S.bisect = S.groups.map (fun g => initialReceiver S.A (virtualSenders g S.d)) ∧
    S.A.card < M ∧ S.d ≤ M - S.A.card)

lemma bnd_startAttempt (M s : ℕ) (X : LadderReceiver n k) (hP : X.P.Nodup) (hd : X.done = false) :
    Bnd M (startAttempt M s X) := by
  unfold startAttempt
  split_ifs with h
  · exact ⟨hP, fun _ => rfl, fun h' => by simp at h'⟩
  · refine ⟨hP, fun h' => by simp [hd] at h', fun _ => ⟨flatten_toChunks _ _, rfl, by dsimp only; omega, ?_⟩⟩
    exact min_le_right _ _

lemma startAttempt_F (M s : ℕ) (X : LadderReceiver n k) : (startAttempt M s X).F = X.F := by
  unfold startAttempt; split_ifs <;> rfl
lemma startAttempt_A (M s : ℕ) (X : LadderReceiver n k) : (startAttempt M s X).A = X.A := by
  unfold startAttempt; split_ifs <;> rfl
lemma startAttempt_query (M s : ℕ) (X : LadderReceiver n k) :
    (startAttempt M s X).query = X.query := by
  unfold startAttempt; split_ifs <;> rfl

lemma finishBisect_P_nodup (S : LadderReceiver n k) (h : S.P.Nodup) : (finishBisect S).P.Nodup := by
  unfold finishBisect; exact h.filter _
lemma finishBisect_done (S : LadderReceiver n k) : (finishBisect S).done = S.done := rfl
lemma collectData_P_nodup (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k))
    (h : S.P.Nodup) : (collectData S inbox).P.Nodup := by
  unfold collectData; exact h.filter _
lemma collectData_done (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    (collectData S inbox).done = S.done := rfl

lemma bnd_all (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (hP : I.P.Nodup) :
    ∀ a, a * attemptLength k ≤ ladderE k → Bnd I.M (ladderRecvState I adv (a * attemptLength k))
  | 0, _ => by
    rw [Nat.zero_mul, ladderRecvState_zero]
    exact bnd_startAttempt _ _ _ hP rfl
  | a + 1, ha => by
    have ih := bnd_all I adv hP a (by rw [Nat.succ_mul] at ha; omega)
    by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
    · have := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
      rw [Nat.succ_mul, this]; exact ih
    · have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
      obtain ⟨-, hb, -⟩ := ih.2.2 hd'
      obtain ⟨msgs, inbox, he⟩ := attempt_end I adv a ha hd' hb
      rw [he]
      apply bnd_startAttempt
      · exact collectData_P_nodup _ _ (finishBisect_P_nodup _ (by simpa using ih.1))
      · rw [collectData_done, finishBisect_done]; simpa using hd'

end Bnd

end EfronBroadcast.Main


namespace EfronBroadcast.Main

lemma findSome_group {β γ : Type} [DecidableEq β] (G : List β → Option γ) (y : β) :
    ∀ l : List (List β), l.flatten.Nodup → ∀ g ∈ l, y ∈ g →
      l.findSome? (fun h => if y ∈ h then G h else none) = G g
  | [], _, g, hg, _ => by simp at hg
  | h :: t, hnd, g, hg, hy => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    rw [List.findSome?_cons]
    rcases List.mem_cons.mp hg with rfl | hgt
    · rw [if_pos hy]
      rcases hG : G g with _ | c
      · simp only
        rw [List.findSome?_eq_none_iff]
        intro h' hh'
        have : y ∉ h' := by
          intro hy'
          exact hnd.2.2 y hy y (List.mem_flatten.mpr ⟨h', hh', hy'⟩) rfl
        simp [this]
      · rfl
    · have hyh : y ∉ h := by
        intro hy'
        exact hnd.2.2 y hy' y (List.mem_flatten.mpr ⟨g, hgt, hy⟩) rfl
      rw [if_neg hyh]
      exact findSome_group G y t hnd.2.1 g hgt hy

lemma groupLeaf_eq {n k : ℕ} (S : LadderReceiver n k) (f : List (Party n) → BisectReceiver (Party n × ℕ))
    (hb : S.bisect = S.groups.map f) (hnd : S.groups.flatten.Nodup) (g : List (Party n))
    (hg : g ∈ S.groups) (x : Party n × ℕ) (hx : x.1 ∈ g) :
    groupLeaf S x = (leafOutput (virtualSenders g S.d) (f g) x : Option (Fin (2 ^ k))).filter
      (fun v => decide (v.val < n)) := by
  unfold groupLeaf
  rw [hb, zip_map_self, List.findSome?_map]
  exact findSome_group (fun g => (leafOutput (virtualSenders g S.d) (f g) x :
    Option (Fin (2 ^ k))).filter (fun v => decide (v.val < n))) x.1 S.groups hnd g hg hx

lemma mem_virtualSenders {n : ℕ} (g : List (Party n)) (d : ℕ) (x : Party n × ℕ) :
    x ∈ virtualSenders g d ↔ x.1 ∈ g ∧ x.2 < d := by
  obtain ⟨p, e⟩ := x
  simp [virtualSenders]

lemma virtualSenders_nodup {n : ℕ} (g : List (Party n)) (d : ℕ) (hg : g.Nodup) :
    (virtualSenders g d).Nodup := by
  unfold virtualSenders
  rw [List.nodup_flatMap]
  refine ⟨fun p _ => (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
  refine hg.imp ?_
  intro p p' hne
  rw [Function.onFun, List.disjoint_left]
  intro x h1 h2
  simp only [List.mem_map, List.mem_range] at h1 h2
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, h⟩ := h2
  exact hne (congrArg Prod.fst h).symm

lemma eq_of_length_le_one {α : Type} {l : List α} (hl : l.length ≤ 1) {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) : x = y := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hx
  · simp at hx hy; rw [hx, hy]
  · simp at hl

/-- Leaf facts in one group: Claim 17 for `k ≥ 1`, and trivially for `k = 0`. -/
lemma group_leaf_facts {k : ℕ} (A : Finset (Fin (2 ^ k))) (V : List (Party (2 ^ k) × ℕ))
    (msgs : ℕ → Party (2 ^ k) × ℕ → List BisectMessage) (hV : V.Nodup)
    (hk : 1 ≤ k ∨ (V.length ≤ 1 ∧ A = ∅)) (x y : Party (2 ^ k) × ℕ) (v : Fin (2 ^ k))
    (hx : leafOutput V (iterB A V msgs k) x = some v)
    (hy : leafOutput V (iterB A V msgs k) y = some v) : x = y ∧ v ∉ A := by
  rcases hk with hk | ⟨hl, hA⟩
  · exact iterB_leaf k hk A V msgs hV x y v hx hy
  · have mx : x ∈ V := by
      simp only [leafOutput] at hx; split_ifs at hx with hc; exact hc.1
    have my : y ∈ V := by
      simp only [leafOutput] at hy; split_ifs at hy with hc; exact hc.1
    exact ⟨eq_of_length_le_one hl mx my, by simp [hA]⟩

section Finish
variable {n k : ℕ}

lemma finishBisect_spec (S : LadderReceiver n k) (p : Party n) (hp : p ∈ S.P)
    (hpF : p ∉ (finishBisect S).F) :
    p ∈ (finishBisect S).P ∧ ∀ e < S.d, groupLeaf S (p, e) ≠ none := by
  have key : ¬ ∃ e < S.d, groupLeaf S (p, e) = none := by
    intro hc; apply hpF
    unfold finishBisect
    simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
    exact Or.inr ⟨hp, hc⟩
  refine ⟨?_, fun e he hn => key ⟨e, he, hn⟩⟩
  unfold finishBisect at hpF ⊢
  refine List.mem_filter.mpr ⟨hp, ?_⟩
  simp only [decide_eq_true_eq]
  exact hpF

lemma finishBisect_F_sup (S : LadderReceiver n k) : S.F ⊆ (finishBisect S).F := by
  unfold finishBisect; exact Finset.subset_union_left

lemma finishBisect_query (S : LadderReceiver n k) (p : Party n) :
    (finishBisect S).query p = (Finset.range S.d).biUnion (fun e => (groupLeaf S (p, e)).toFinset) :=
  rfl

lemma finishBisect_A (S : LadderReceiver n k) : (finishBisect S).A = S.A := rfl

lemma collectData_spec (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    S.F ⊆ (collectData S inbox).F ∧
    ∀ p ∈ S.P, p ∉ (collectData S inbox).F →
      (S.query p).filter (fun v => v.val < n) ⊆ (collectData S inbox).A := by
  refine ⟨by unfold collectData; exact Finset.subset_union_left, ?_⟩
  intro p hp hpF v hv
  unfold collectData at hpF ⊢
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, not_or, not_and,
    not_not] at hpF
  have hrec := hpF.2 hp
  simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨p, hp, S.query p, hrec, hv⟩

end Finish

end EfronBroadcast.Main

open EfronBroadcast.Main in
/-- Claim 9, p. 8 (PDF p. 9). `S₀`, `S₁` are the receiver's states at the start and the end of the
zero-based attempt `a`. -/
theorem claim9_disjoint (k t : ℕ) (ht : t < 2 ^ k) (κ : ℕ) (I : LadderInstance (2 ^ k) k)
    (hG : ComparisonFamily κ k I.G) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (hadv : I.Admissible adv t) (hv : I.Valid adv.corruptions)
    (hq : IsCorrect adv.corruptions I.q) (a : ℕ) (ha : a < (k + 1) * attemptsPerScale k) :
    let S₀ := ladderRecvState I adv (a * attemptLength k)
    let S₁ := ladderRecvState I adv ((a + 1) * attemptLength k)
    ∀ g ∈ S₀.groups, ∀ p ∈ g, p ∉ S₁.F →
      (S₁.query p).card = S₀.d ∧ Disjoint (S₁.query p) S₀.A ∧ S₁.query p ⊆ S₁.A ∧
      ∀ p' ∈ g, p' ∉ S₁.F → p ≠ p' → Disjoint (S₁.query p) (S₁.query p') := by
  intro S₀ S₁ g hg p hp hpF
  have hP : I.P.Nodup := (hv.2.2.2 hq).1
  have hsched : (a + 1) * attemptLength k ≤ ladderE k := by
    unfold ladderE
    exact Nat.mul_le_mul_right _ (by omega)
  have hB := bnd_all I adv hP a (le_trans (Nat.mul_le_mul_right _ (by omega)) hsched)
  have hS₀ : S₀ = ladderRecvState I adv (a * attemptLength k) := rfl
  rw [← hS₀] at hB
  by_cases hd : S₀.done = true
  · have : S₀.groups = [] := hB.2.1 hd
    rw [this] at hg; simp at hg
  have hd' : S₀.done = false := by simpa using hd
  obtain ⟨hfl, hb, hAM, hdM⟩ := hB.2.2 hd'
  obtain ⟨msgs, inbox, he⟩ := attempt_end I adv a hsched hd' hb
  set U := withBisect S₀ (S₀.groups.map (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs k))
    with hU
  set Φ := finishBisect U with hΦ
  set Ψ := collectData Φ inbox with hΨ
  have e1 : S₁ = startAttempt I.M (roundScale k ((a + 1) * attemptLength k)) Ψ := he
  have hS1F : S₁.F = Ψ.F := by rw [e1, startAttempt_F]
  have hS1A : S₁.A = Ψ.A := by rw [e1, startAttempt_A]
  have hS1q : S₁.query = Φ.query := by rw [e1, startAttempt_query]; rfl
  have hgP : S₀.groups.flatten.Nodup := by rw [hfl]; simpa using hB.1
  have hgnd : g.Nodup := hgP.sublist (List.sublist_flatten_of_mem hg)
  have hVnd : (virtualSenders g S₀.d).Nodup := virtualSenders_nodup g S₀.d hgnd
  -- the k = 0 side condition
  have hk : 1 ≤ k ∨ ((virtualSenders g S₀.d).length ≤ 1 ∧ S₀.A = ∅) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · right
      subst hk0
      have hM : I.M ≤ 1 := by simpa using hv.1
      have hgl : g.length ≤ 1 := by
        have := hgnd.length_le_card; simpa using this
      have hdl : S₀.d ≤ 1 := by omega
      refine ⟨?_, ?_⟩
      · simp [virtualSenders]
        nlinarith
      · rw [← Finset.card_eq_zero]; omega
    · exact Or.inl hk0
  -- group leaves
  have hUb : U.bisect = U.groups.map (fun g => iterB S₀.A (virtualSenders g S₀.d) msgs k) := rfl
  have hleaf : ∀ x : Party (2 ^ k) × ℕ, x.1 ∈ g → groupLeaf U x =
      (leafOutput (virtualSenders g S₀.d) (iterB S₀.A (virtualSenders g S₀.d) msgs k) x :
        Option (Fin (2 ^ k))).filter (fun v => decide (v.val < 2 ^ k)) :=
    fun x hx => groupLeaf_eq U _ hUb hgP g hg x hx
  have hmemq : ∀ p' ∈ g, ∀ w, w ∈ Φ.query p' → ∃ e < S₀.d,
      leafOutput (virtualSenders g S₀.d) (iterB S₀.A (virtualSenders g S₀.d) msgs k) (p', e) =
        some w := by
    intro p' hp' w hw
    rw [finishBisect_query, Finset.mem_biUnion] at hw
    obtain ⟨e, he, hw⟩ := hw
    rw [Option.mem_toFinset, hleaf (p', e) hp'] at hw
    exact ⟨e, Finset.mem_range.mp he, (Option.mem_filter_iff.mp hw).1⟩
  have hpP : p ∈ U.P := by
    show p ∈ S₀.P
    rw [← hfl]; exact List.mem_flatten.mpr ⟨g, hg, hp⟩
  have hspec : ∀ p' ∈ g, p' ∉ S₁.F → p' ∈ Φ.P ∧ ∀ e < S₀.d, groupLeaf U (p', e) ≠ none := by
    intro p' hp' hp'F
    have hp'P : p' ∈ U.P := by
      show p' ∈ S₀.P
      rw [← hfl]; exact List.mem_flatten.mpr ⟨g, hg, hp'⟩
    refine finishBisect_spec U p' hp'P ?_
    intro hc; apply hp'F; rw [hS1F]; exact (collectData_spec Φ inbox).1 hc
  obtain ⟨hpΦ, hpleaf⟩ := hspec p hp hpF
  rw [hS1q]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the card
    rw [finishBisect_query, Finset.card_biUnion]
    · have hUd : U.d = S₀.d := rfl
      rw [hUd]
      have : ∀ e ∈ Finset.range S₀.d, ((groupLeaf U (p, e)).toFinset).card = 1 := by
        intro e he
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (hpleaf e (Finset.mem_range.mp he))
        rw [hw]; simp
      rw [Finset.sum_congr rfl this]; simp
    · intro e he e' he' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      rw [Option.mem_toFinset, hleaf (p, e) hp] at h1
      rw [Option.mem_toFinset, hleaf (p, e') hp] at h2
      have := (group_leaf_facts S₀.A _ msgs hVnd hk (p, e) (p, e') w
        (Option.mem_filter_iff.mp h1).1 (Option.mem_filter_iff.mp h2).1).1
      exact hne (congrArg Prod.snd this)
  · rw [Finset.disjoint_left]
    intro w hw hwA
    obtain ⟨e, -, hl⟩ := hmemq p hp w hw
    exact (group_leaf_facts S₀.A _ msgs hVnd hk (p, e) (p, e) w hl hl).2 hwA
  · intro w hw
    rw [hS1A]
    apply (collectData_spec Φ inbox).2 p hpΦ (by rw [← hS1F]; exact hpF)
    rw [Finset.mem_filter]
    refine ⟨hw, ?_⟩
    rw [finishBisect_query, Finset.mem_biUnion] at hw
    obtain ⟨e, -, hw⟩ := hw
    rw [Option.mem_toFinset, hleaf (p, e) hp] at hw
    simpa using (Option.mem_filter_iff.mp hw).2
  · intro p' hp' _ hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨e, -, hl⟩ := hmemq p hp w h1
    obtain ⟨e', -, hl'⟩ := hmemq p' hp' w h2
    have := (group_leaf_facts S₀.A _ msgs hVnd hk (p, e) (p', e') w hl hl').1
    exact hne (congrArg Prod.fst this)


namespace EfronBroadcast.Main

section Bnd2
variable {n k : ℕ}

/-- Attempt-boundary facts, with the scale of the attempt. -/
def Bnd2 (M s : ℕ) (S : LadderReceiver n k) : Prop :=
  S.P.Nodup ∧ (S.done = true → M ≤ S.A.card) ∧
  (S.done = false → S.bisect = S.groups.map (fun g => initialReceiver S.A (virtualSenders g S.d)) ∧
    S.d = min (2 ^ s) (M - S.A.card))

lemma bnd2_startAttempt (M s : ℕ) (X : LadderReceiver n k) (hP : X.P.Nodup) (hd : X.done = false) :
    Bnd2 M s (startAttempt M s X) := by
  unfold startAttempt
  split_ifs with h
  · exact ⟨hP, fun _ => h, fun h' => by simp at h'⟩
  · exact ⟨hP, fun h' => by simp [hd] at h', fun _ => ⟨rfl, rfl⟩⟩

lemma roundScale_boundary (a : ℕ) : roundScale k (a * attemptLength k) = a / attemptsPerScale k := by
  unfold roundScale roundAttempt
  rw [Nat.mul_div_cancel _ (by unfold attemptLength; omega)]

lemma bnd2_all (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (hP : I.P.Nodup) :
    ∀ a, a * attemptLength k ≤ ladderE k →
      Bnd2 I.M (a / attemptsPerScale k) (ladderRecvState I adv (a * attemptLength k))
  | 0, _ => by
    rw [Nat.zero_mul, ladderRecvState_zero, Nat.zero_div]
    exact bnd2_startAttempt _ _ _ hP rfl
  | a + 1, ha => by
    have ih := bnd2_all I adv hP a (by rw [Nat.succ_mul] at ha; omega)
    by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
    · have := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
      rw [Nat.succ_mul, this]
      exact ⟨ih.1, ih.2.1, fun h' => by simp [hd] at h'⟩
    · have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
      obtain ⟨hb, -⟩ := ih.2.2 hd'
      obtain ⟨msgs, inbox, he⟩ := attempt_end I adv a ha hd' hb
      rw [he, roundScale_boundary]
      apply bnd2_startAttempt
      · exact collectData_P_nodup _ _ (finishBisect_P_nodup _ ih.1)
      · rw [collectData_done, finishBisect_done]; exact hd'

/-- One receiver step only grows `A` and `F`, and a sender leaves `P` only into `F`. -/
def StepMono (S S' : LadderReceiver n k) : Prop :=
  S.A ⊆ S'.A ∧ S.F ⊆ S'.F ∧ ∀ p ∈ S.P, p ∈ S'.P ∨ p ∈ S'.F

lemma stepMono_refl (S : LadderReceiver n k) : StepMono S S :=
  ⟨subset_rfl, subset_rfl, fun _ h => Or.inl h⟩

lemma stepMono_trans {S S' S'' : LadderReceiver n k} (h1 : StepMono S S') (h2 : StepMono S' S'') :
    StepMono S S'' := by
  refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun p hp => ?_⟩
  rcases h1.2.2 p hp with h | h
  · exact h2.2.2 p h
  · exact Or.inr (h2.2.1 h)

lemma stepMono_startAttempt (M s : ℕ) (S : LadderReceiver n k) : StepMono S (startAttempt M s S) := by
  unfold startAttempt; split_ifs <;> exact stepMono_refl _

lemma stepMono_moveGroups (h : ℕ) (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    StepMono S (moveGroups h S inbox) := by
  unfold moveGroups; exact stepMono_refl _

lemma stepMono_finishBisect (S : LadderReceiver n k) : StepMono S (finishBisect S) := by
  refine ⟨subset_rfl, finishBisect_F_sup S, fun p hp => ?_⟩
  by_cases hF : p ∈ (finishBisect S).F
  · exact Or.inr hF
  · left
    unfold finishBisect at hF ⊢
    refine List.mem_filter.mpr ⟨hp, ?_⟩
    simp only [decide_eq_true_eq]; exact hF

lemma stepMono_collectData (S : LadderReceiver n k) (inbox : List (Party n × LadderMsg n k)) :
    StepMono S (collectData S inbox) := by
  refine ⟨by unfold collectData; exact Finset.subset_union_left, (collectData_spec S inbox).1,
    fun p hp => ?_⟩
  by_cases hF : p ∈ (collectData S inbox).F
  · exact Or.inr hF
  · left
    unfold collectData at hF ⊢
    refine List.mem_filter.mpr ⟨hp, ?_⟩
    simp only [decide_eq_true_eq]; exact hF

lemma stepMono_ite {c : Prop} {_ : Decidable c} {S A B : LadderReceiver n k}
    (ha : StepMono S A) (hb : StepMono S B) : StepMono S (if c then A else B) := by
  split <;> assumption

lemma stepMono_recv (cfg : LadderConfig n k) (r : ℕ) (S : LadderReceiver n k)
    (inbox : List (Party n × LadderMsg n k)) : StepMono S (ladderReceiverRecv cfg r S inbox) := by
  unfold ladderReceiverRecv
  have h1 : ∀ (c : Prop) (_ : Decidable c) (h : ℕ),
      StepMono S (if c then moveGroups h S inbox else S) := fun c _ h =>
    stepMono_ite (stepMono_moveGroups _ _ _) (stepMono_refl _)
  have h2 : ∀ (S₁ : LadderReceiver n k), StepMono S S₁ → ∀ (c : Prop) (_ : Decidable c),
      StepMono S (if c then finishBisect S₁ else S₁) := fun S₁ hS c _ =>
    stepMono_ite (stepMono_trans hS (stepMono_finishBisect _)) hS
  apply stepMono_ite (stepMono_refl _)
  apply stepMono_ite
  · exact stepMono_trans (stepMono_trans (h2 _ (h1 _ _ _) _ _) (stepMono_collectData _ _))
      (stepMono_startAttempt _ _ _)
  · exact h2 _ (h1 _ _ _) _ _

lemma stepMono_rounds (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∀ i, StepMono (ladderRecvState I adv r) (ladderRecvState I adv (r + i))
  | 0 => stepMono_refl _
  | i + 1 => by
    obtain ⟨inbox, hs⟩ := ladderRecvState_succ' I adv (r + i)
    rw [← Nat.add_assoc, hs]
    exact stepMono_trans (stepMono_rounds I adv r i) (stepMono_recv _ _ _ _)

lemma cover_rounds (I : LadderInstance n k) (adv : NetAdversary n (LadderMsg n k)) (r : ℕ) :
    ∀ p ∈ I.P, p ∈ (ladderRecvState I adv r).P ∨ p ∈ (ladderRecvState I adv r).F := by
  intro p hp
  have h0 : p ∈ (ladderRecvState I adv 0).P := by
    rw [ladderRecvState_zero]; unfold startAttempt; split_ifs <;> exact hp
  have := (stepMono_rounds I adv 0 r).2.2 p h0
  simpa using this

end Bnd2

end EfronBroadcast.Main



open EfronBroadcast.Main in
theorem solution (k t : ℕ) (ht : t < 2 ^ k) (κ : ℕ) (I : LadderInstance (2 ^ k) k)
    (hG : ComparisonFamily κ k I.G) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (hadv : I.Admissible adv t) (hv : I.Valid adv.corruptions)
    (hq : IsCorrect adv.corruptions I.q) :
    let S := ladderRecvState I adv (ladderE k)
    S.A.card < I.M → ∀ p ∈ I.P, p ∈ S.F := by
  intro S hlt p hp
  have hP : I.P.Nodup := (hv.2.2.2 hq).1
  have hR : 0 < attemptsPerScale k := by unfold attemptsPerScale; omega
  obtain ⟨a, hadef⟩ : ∃ a, a = (k + 1) * attemptsPerScale k - 1 := ⟨_, rfl⟩
  have ha : a < (k + 1) * attemptsPerScale k := by
    have : 0 < (k + 1) * attemptsPerScale k := Nat.mul_pos (by omega) hR
    omega
  have haE : (a + 1) * attemptLength k = ladderE k := by
    have : a + 1 = (k + 1) * attemptsPerScale k := by
      have : 0 < (k + 1) * attemptsPerScale k := Nat.mul_pos (by omega) hR
      omega
    rw [this]; rfl
  have haE' : a * attemptLength k ≤ ladderE k := by rw [← haE]; exact Nat.mul_le_mul_right _ (by omega)
  have hdiv : a / attemptsPerScale k = k := by
    apply Nat.div_eq_of_lt_le
    · have : k * attemptsPerScale k + attemptsPerScale k = (k + 1) * attemptsPerScale k := by ring
      omega
    · omega
  have hS : S = ladderRecvState I adv ((a + 1) * attemptLength k) := by rw [haE]
  have hmono : StepMono (ladderRecvState I adv (a * attemptLength k)) S := by
    rw [hS, Nat.succ_mul]; exact stepMono_rounds I adv _ (attemptLength k)
  have hb2 := bnd2_all I adv hP a haE'
  rw [hdiv] at hb2
  by_cases hd : (ladderRecvState I adv (a * attemptLength k)).done = true
  · exfalso
    have hfz := attempt_frozen I adv (a * attemptLength k) hd (attemptLength k)
    have h1 := hb2.2.1 hd
    have : S = ladderRecvState I adv (a * attemptLength k) := by rw [hS, Nat.succ_mul, hfz]
    rw [this] at hlt; omega
  have hd' : (ladderRecvState I adv (a * attemptLength k)).done = false := by simpa using hd
  obtain ⟨hflat, -, hAlt, -⟩ := (bnd_all I adv hP a haE').2.2 hd'
  have hdd := (hb2.2.2 hd').2
  have hM : I.M ≤ 2 ^ k := hv.1
  have hdval : (ladderRecvState I adv (a * attemptLength k)).d = I.M - (ladderRecvState I adv (a * attemptLength k)).A.card := by
    rw [hdd]; apply min_eq_right; omega
  rcases cover_rounds I adv (a * attemptLength k) p hp with hp0 | hp0
  · by_contra hpF
    rw [← hflat] at hp0
    obtain ⟨g, hg, hpg⟩ := List.mem_flatten.mp hp0
    have h9 := claim9_disjoint k t ht κ I hG adv hadv hv hq a ha
    simp only at h9
    have hpF' : p ∉ (ladderRecvState I adv ((a + 1) * attemptLength k)).F := by
      rw [← hS]; exact hpF
    obtain ⟨hcard, hdisj, hsub, -⟩ := h9 g hg p hpg hpF'
    rw [← hS] at hcard hdisj hsub
    have hun : (ladderRecvState I adv (a * attemptLength k)).A ∪ S.query p ⊆ S.A :=
      Finset.union_subset hmono.1 hsub
    have := Finset.card_le_card hun
    rw [Finset.card_union_of_disjoint hdisj.symm, hcard, hdval] at this
    omega
  · exact hmono.2.1 hp0
