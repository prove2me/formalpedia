-- Prove2me | solution 1 for DynStrings.Supplement.table_queue_wordram
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:55:26.914119+00:00
-- url     : https://prove2.me/submissions/61da7cd0-8284-44fb-864f-cb6cbb0a66dd

import Definitions.hex_01.hex_3b.Def_DynStrings_Supplement_TableQueue

namespace DynStrings.Supplement.TableQueue

variable {w : ℕ}

@[simp] theorem regs_write (m : Mem w) (p i q : ℕ) :
    (writeLink m p i q).regs = m.regs := rfl

@[simp] theorem next_write (m : Mem w) (p i q : ℕ) :
    (writeLink m p i q).next = m.next := rfl

@[simp] theorem coin_write (m : Mem w) (p i q : ℕ) :
    (writeLink m p i q).coin = m.coin := rfl

theorem hasLinks_write (m : Mem w) (p i q x : ℕ) (h : hasLinks m x) :
    hasLinks (writeLink m p i q) x := by
  obtain ⟨B, hB, hs, ho⟩ := h
  by_cases hx : x = p
  · subst x
    exact ⟨{ B with data := Function.update B.data i (.ptr q) },
      by simp [writeLink, hB], hs, ho⟩
  · exact ⟨B, by simp [writeLink, hx, hB], hs, ho⟩

theorem linkedCell_self (m : Mem w) (x i y : ℕ) (h : hasLinks m x) :
    linkedCell (writeLink m x i y) x i = some (.ptr y) := by
  obtain ⟨B, hB, _, _⟩ := h
  simp [linkedCell, writeLink, hB]

theorem linkedCell_other (m : Mem w) (x i y p j : ℕ) (h : p ≠ x ∨ j ≠ i) :
    linkedCell (writeLink m x i y) p j = linkedCell m p j := by
  by_cases hp : p = x
  · subst p
    have hj := h.resolve_left (fun hne => hne rfl)
    cases hblock : m.heap x <;> simp [linkedCell, writeLink, hblock, hj]
  · simp [linkedCell, writeLink, hp]

theorem edge_of_write (m : Mem w) (p i q a b : ℕ)
    (ha : a ≠ p ∨ 1 ≠ i) (hb : b ≠ p ∨ 0 ≠ i)
    (e : edge m a b) : edge (writeLink m p i q) a b := by
  exact ⟨(linkedCell_other m p i q a 1 ha).trans e.1,
    (linkedCell_other m p i q b 0 hb).trans e.2⟩

theorem path_edges {m m' : Mem w} {p q : ℕ} {xs : List ℕ} (h : path m p xs q)
    (frame : ∀ a ∈ p :: xs, ∀ b ∈ q :: xs, edge m a b → edge m' a b) :
    path m' p xs q := by
  induction xs generalizing p with
  | nil => exact frame p (by simp) q (by simp) h
  | cons a as ih =>
    refine ⟨frame p (by simp) a (by simp) h.1, ?_⟩
    apply ih h.2
    intro x hx y hy he
    apply frame x (List.mem_cons_of_mem _ hx) y _ he
    exact (List.mem_cons.mp hy).elim (fun hy => List.mem_cons.mpr (Or.inl hy))
      (fun hy => List.mem_cons.mpr (Or.inr (List.mem_cons_of_mem _ hy)))

theorem path_first {m : Mem w} {p q : ℕ} {xs : List ℕ} (h : path m p xs q) :
    edge m p (xs.headD q) := by
  cases xs with
  | nil => exact h
  | cons a as => exact h.1

theorem path_last {m : Mem w} {p q : ℕ} {xs : List ℕ} (h : path m p xs q) :
    edge m (xs.getLastD p) q := by
  induction xs generalizing p with
  | nil => exact h
  | cons a as ih =>
    rw [List.getLastD_cons]
    exact ih h.2

theorem path_mend {m m' : Mem w} {p q q' : ℕ} {xs : List ℕ} (h : path m p xs q)
    (keep : ∀ a ∈ p :: xs, ∀ b ∈ xs, edge m a b → edge m' a b)
    (last : edge m' (xs.getLastD p) q') : path m' p xs q' := by
  induction xs generalizing p with
  | nil => exact last
  | cons a as ih =>
    refine ⟨keep p (by simp) a (by simp) h.1, ?_⟩
    apply ih h.2 _ (by simpa only [List.getLastD_cons] using last)
    intro x hx y hy he
    exact keep x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) he

theorem path_cut {m : Mem w} (p q x : ℕ) (xs ys : List ℕ) :
    path m p (xs ++ x :: ys) q ↔ path m p xs x ∧ path m x ys q := by
  induction xs generalizing p with
  | nil => rfl
  | cons a as ih =>
    change (edge m p a ∧ path m a (as ++ x :: ys) q) ↔
      (edge m p a ∧ path m a as x) ∧ path m x ys q
    rw [ih]
    exact and_assoc.symm

theorem tail_mem (p : ℕ) (xs : List ℕ) : xs.getLastD p ∈ p :: xs := by
  induction xs generalizing p with
  | nil => simp
  | cons a as ih =>
    rw [List.getLastD_cons]
    exact List.mem_cons_of_mem _ (ih a)

theorem tail_last_of_nonempty {p : ℕ} {xs : List ℕ} (h : xs ≠ []) :
    xs.getLastD p ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    rw [List.getLastD_cons]
    exact tail_mem a as

theorem cell_nonlink_write (m : Mem w) (p i q x j : ℕ) (hj : j ≠ i) :
    linkedCell (writeLink m p i q) x j = linkedCell m x j :=
  linkedCell_other m p i q x j (Or.inr hj)

theorem hasLinks_insertTail (m : Mem w) (root tail node x : ℕ) (h : hasLinks m x) :
    hasLinks (insertTail m root tail node) x := by
  unfold insertTail
  repeat apply hasLinks_write
  exact h

theorem hasLinks_bypass (m : Mem w) (l r x : ℕ) (h : hasLinks m x) :
    hasLinks (bypass m l r) x := by
  exact hasLinks_write _ _ _ _ _ (hasLinks_write _ _ _ _ _ h)

theorem bypass_edge (m : Mem w) (left right : ℕ)
    (hl : hasLinks m left) (hr : hasLinks m right) :
    edge (bypass m left right) left right := by
  unfold edge bypass
  rw [linkedCell_other _ right 0 left left 1 (Or.inr (by decide)),
    linkedCell_self m left 1 right hl,
    linkedCell_self _ right 0 left (hasLinks_write _ _ _ _ _ hr)]
  exact ⟨rfl, rfl⟩

theorem bypass_keep (m : Mem w) (left right a b : ℕ) (ha : a ≠ left) (hb : b ≠ right)
    (e : edge m a b) : edge (bypass m left right) a b :=
  edge_of_write _ _ _ _ _ _ (Or.inr (by decide)) (Or.inl hb)
    (edge_of_write _ _ _ _ _ _ (Or.inl ha) (Or.inr (by decide)) e)

private theorem inserted_edges (m : Mem w) (root tail node : ℕ)
    (ht : hasLinks m tail) (hr : hasLinks m root) (hn : hasLinks m node)
    (hnt : node ≠ tail) (hnr : node ≠ root) :
    edge (insertTail m root tail node) tail node ∧ edge (insertTail m root tail node) node root := by
  let m₁ := writeLink m node 0 tail
  let m₂ := writeLink m₁ node 1 root
  let m₃ := writeLink m₂ tail 1 node
  change edge (writeLink m₃ root 0 node) tail node ∧ edge (writeLink m₃ root 0 node) node root
  have h₁ := linkedCell_self m node 0 tail hn
  have h₂ := linkedCell_self m₁ node 1 root (hasLinks_write _ _ _ _ _ hn)
  have h₃ := linkedCell_self m₂ tail 1 node (hasLinks_write _ _ _ _ _
    (hasLinks_write _ _ _ _ _ ht))
  have h₄ := linkedCell_self m₃ root 0 node (hasLinks_write _ _ _ _ _
    (hasLinks_write _ _ _ _ _ (hasLinks_write _ _ _ _ _ hr)))
  refine ⟨⟨?_, ?_⟩, ⟨?_, h₄⟩⟩
  · exact (linkedCell_other _ _ _ _ _ _ (Or.inr (by decide))).trans h₃
  · rw [linkedCell_other _ _ _ _ _ _ (Or.inl hnr)]
    rw [linkedCell_other _ _ _ _ _ _ (Or.inr (by decide : 0 ≠ 1))]
    exact (linkedCell_other _ _ _ _ _ _ (Or.inr (by decide))).trans h₁
  · rw [linkedCell_other _ _ _ _ _ _ (Or.inr (by decide : 1 ≠ 0))]
    exact (linkedCell_other _ _ _ _ _ _ (Or.inl hnt)).trans h₂

theorem insertTail_keep (m : Mem w) (root tail node a b : ℕ)
    (haN : a ≠ node) (hbN : b ≠ node) (haT : a ≠ tail) (hbR : b ≠ root) (e : edge m a b) :
    edge (insertTail m root tail node) a b :=
  edge_of_write _ _ _ _ _ _ (Or.inr (by decide)) (Or.inl hbR)
    (edge_of_write _ _ _ _ _ _ (Or.inl haT) (Or.inr (by decide))
    (edge_of_write _ _ _ _ _ _ (Or.inl haN) (Or.inr (by decide))
    (edge_of_write _ _ _ _ _ _ (Or.inr (by decide)) (Or.inl hbN) e)))

theorem edge_right_unique {m : Mem w} {a b c : ℕ} (h₁ : edge m a b) (h₂ : edge m a c) :
    b = c := by
  have hi := h₁.1.symm.trans h₂.1
  exact Val.ptr.inj (Option.some.inj hi)

theorem valid_insertTail {m : Mem w} {root node : ℕ} {xs : List ℕ}
    (h : valid m root xs) (hnode : hasLinks m node) (hfresh : node ∉ root :: xs) :
    valid (insertTail m root (xs.getLastD root) node) root (xs ++ [node]) := by
  rcases h with ⟨huniq, hmem, hpath⟩
  let tail := xs.getLastD root
  have htmem : tail ∈ root :: xs := tail_mem root xs
  have he₀ : edge m tail root := path_last hpath
  obtain ⟨he₁, he₂⟩ := inserted_edges m root tail node (hmem _ htmem)
    (hmem _ (by simp)) hnode (fun e => hfresh (e.symm ▸ htmem))
    (fun e => hfresh (e.symm ▸ List.mem_cons_self))
  have hn : (root :: (xs ++ [node])).Nodup := by
    rw [← List.cons_append, List.nodup_append]
    refine ⟨huniq, by simp, ?_⟩
    intro a hmem b hlast eq
    have ha := List.mem_singleton.mp hlast
    exact hfresh ((eq.trans ha) ▸ hmem)
  refine ⟨hn, ?_, (path_cut root root node xs []).2 ⟨?_, he₂⟩⟩
  · intro p hp
    apply hasLinks_insertTail
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hmem _ hp
    · exact hnode
  · apply path_mend hpath _ he₁
    intro a ha b hb he
    have hroot : b ≠ root := fun heq =>
      (List.nodup_cons.mp huniq).1 (heq ▸ hb)
    have ht : a ≠ tail := by
      intro ht
      subst a
      exact hroot (edge_right_unique he he₀)
    exact insertTail_keep _ _ _ _ _ _ (fun e => hfresh (e ▸ ha))
      (fun e => hfresh (e ▸ List.mem_cons_of_mem _ hb)) ht hroot he

theorem valid_write_away {m : Mem w} {root p i q : ℕ} {xs : List ℕ}
    (h : valid m root xs) (haway : p ∉ root :: xs) :
    valid (writeLink m p i q) root xs := by
  rcases h with ⟨hn, hlinks, hp⟩
  refine ⟨hn, fun x hx => hasLinks_write _ _ _ _ _ (hlinks x hx), ?_⟩
  apply path_edges hp
  intro a ha b hb
  exact edge_of_write _ _ _ _ _ _ (Or.inl (fun e => haway (e ▸ ha)))
    (Or.inl (fun e => haway (e ▸ hb)))

theorem valid_bypass {m : Mem w} {root node : ℕ} {xs ys : List ℕ}
    (h : valid m root (xs ++ node :: ys)) :
    valid (bypass m (xs.getLastD root) (ys.headD root)) root (xs ++ ys) := by
  rcases h with ⟨huniq, hmem, hpath⟩
  let left := xs.getLastD root
  let right := ys.headD root
  have hleft : left ∈ root :: xs := tail_mem root xs
  have hleft' : left ∈ root :: (xs ++ node :: ys) :=
    List.Sublist.subset ((List.sublist_append_left xs _).cons_cons root) hleft
  have hright' : right ∈ root :: (xs ++ node :: ys) := by
    cases ys <;> simp [right]
  have hs : (root :: (xs ++ ys)).Sublist (root :: (xs ++ node :: ys)) :=
    ((List.sublist_cons_self node ys).append_left xs).cons_cons root
  have hsep : List.Disjoint (root :: xs) (node :: ys) := by
    intro a ha hb
    exact ((List.nodup_append.mp
      (show ((root :: xs) ++ node :: ys).Nodup from huniq)).2.2 a ha a hb) rfl
  obtain ⟨hpref, hsuff⟩ := (path_cut root root node xs ys).1 hpath
  have he₀ : edge m left node := path_last hpref
  have he₁ : edge (bypass m left right) left right :=
    bypass_edge m left right (hmem _ hleft') (hmem _ hright')
  have hprefix : path (bypass m left right) root xs right := by
    apply path_mend hpref _ he₁
    intro a ha b hb he
    have hl : a ≠ left := by
      intro hl
      subst a
      have heq := edge_right_unique he he₀
      exact hsep (List.mem_cons_of_mem root hb) (by simp [← heq])
    have hr : b ≠ right := by
      intro heq
      subst b
      cases ys with
      | nil =>
        exact (List.nodup_cons.mp huniq).1
          (List.mem_append.mpr (Or.inl hb))
      | cons y ys =>
        exact hsep (List.mem_cons_of_mem root hb) (by simp [right])
    exact bypass_keep _ _ _ _ _ hl hr he
  refine ⟨huniq.sublist hs, fun p hp => hasLinks_bypass _ _ _ _ (hmem _ (hs.subset hp)), ?_⟩
  cases ys with
  | nil => simpa only [List.append_nil, right, List.headD_nil] using hprefix
  | cons y ys =>
    refine (path_cut root root y xs ys).2 ⟨hprefix, ?_⟩
    have htail : path m y ys root := hsuff.2
    apply path_edges htail
    intro a ha b hb he
    have hya : a ≠ left := fun e => hsep hleft (List.mem_cons_of_mem node (e ▸ ha))
    have hyb : b ≠ y := by
      have hn' : (root :: y :: ys).Nodup := by
        exact List.Nodup.sublist
          (((List.sublist_cons_self node (y :: ys)).trans
            (List.sublist_append_right xs (node :: y :: ys))).cons_cons root) huniq
      have htr : root ≠ y := fun e => (List.nodup_cons.mp hn').1 (by simp [e])
      have htl : y ∉ ys := (List.nodup_cons.mp (List.nodup_cons.mp hn').2).1
      intro e
      subst b
      exact (List.mem_cons.mp hb).elim (fun h => htr h.symm) htl
    exact bypass_keep _ _ _ _ _ hya hyb he

private theorem slot_one (hw : 2 ≤ w) : 1 % 2 ^ w = 1 := by
  have h : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw
  exact Nat.mod_eq_of_lt (by omega)

private theorem slot_two (hw : 2 ≤ w) : 2 % 2 ^ w = 2 := by
  have h : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw
  exact Nat.mod_eq_of_lt (by omega)

private theorem linkFields {m : Mem w} {p i q : ℕ}
    (h : hasLinks m p) (hc : linkedCell m p i = some (.ptr q)) :
    ∃ B, m.heap p = some B ∧ 1 < B.size ∧ B.callerOwned = false ∧ B.data i = .ptr q := by
  obtain ⟨B, hb, hs, hv⟩ := h
  exact ⟨B, hb, hs, hv, by simpa only [linkedCell, hb, Option.map_some, Option.some.injEq] using hc⟩

private theorem queue_run_add (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  simp only [run, Function.iterate_add_apply, Nat.add_comm a b]

private theorem queue_run_one (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) :
    run junk P ω c 1 = step junk P ω c := by simp [run]

private structure LinkStore where
  addressReg : ℕ
  slotReg : ℕ
  valueReg : ℕ
  address : ℕ
  slot : ℕ
  value : ℕ

private def LinkStore.instr (s : LinkStore) : Instr := .store s.addressReg s.slotReg s.valueReg

private def LinkStore.ready (s : LinkStore) (m : Mem w) : Prop :=
  m.regs s.addressReg = .ptr s.address ∧ m.regs s.slotReg = .word (BitVec.ofNat w s.slot) ∧
    m.regs s.valueReg = .ptr s.value ∧ s.slot ≤ 1 ∧ hasLinks m s.address

private def LinkStore.apply (m : Mem w) (s : LinkStore) : Mem w :=
  writeLink m s.address s.slot s.value

private theorem LinkStore.ready_apply (s b : LinkStore) (m : Mem w) (h : s.ready m) :
    s.ready (b.apply m) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, hasLinks_write _ _ _ _ _ h₅⟩

private theorem LinkStore.step {P : Program} {m : Mem w} {pc : ℕ} (hw : 2 ≤ w)
    (junk : ℕ → ℕ → BitVec w) (ω : Coins) (s : LinkStore)
    (hinst : P[pc]? = some s.instr) (hready : s.ready m) :
    Supplement.step junk P ω ⟨pc, m, .running⟩ = ⟨pc + 1, s.apply m, .running⟩ := by
  obtain ⟨ha, hi, hv, hs, B, hB, hsize, hown⟩ := hready
  have hfit : s.slot % 2 ^ w = s.slot := by
    have hw' : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw
    exact Nat.mod_eq_of_lt (by omega)
  have hbound : s.slot < B.size := by omega
  rw [LinkStore.instr] at hinst
  simp [Supplement.step, hinst, ha, hi, hv, hB, hbound, hown, hfit, LinkStore.apply, writeLink]

private theorem run_stores (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (P : Program) (xs : List LinkStore) (pc : ℕ) (m : Mem w)
    (hcode : ∀ j (hj : j < xs.length), P[pc + j]? = some xs[j].instr)
    (hready : ∀ s ∈ xs, s.ready m) :
    run junk P ω ⟨pc, m, .running⟩ xs.length =
      ⟨pc + xs.length, xs.foldl LinkStore.apply m, .running⟩ := by
  induction xs generalizing pc m with
  | nil => simp [run]
  | cons s ss ih =>
    have hzero : P[pc]? = some s.instr := hcode 0 (by simp)
    have hsucc (j : ℕ) (hj : j < ss.length) :
        P[pc + 1 + j]? = some ss[j].instr := by
      have hc := hcode (j + 1) (by simpa using hj)
      have idx : pc + 1 + j = pc + (j + 1) := by omega
      simpa only [idx, List.getElem_cons_succ] using hc
    rw [List.length_cons, Nat.add_comm ss.length 1, queue_run_add, queue_run_one,
      s.step hw junk ω hzero (hready _ (by simp))]
    rw [ih (pc + 1) (s.apply m) hsucc]
    · simp [Nat.add_assoc, Nat.add_comm 1]
    · intro x hx
      exact x.ready_apply s m (hready x (List.mem_cons_of_mem _ hx))

private theorem run_halt (junk : ℕ → ℕ → BitVec w) (ω : Coins) (P : Program)
    (pc : ℕ) (m : Mem w) (h : P[pc]? = some .halt) :
    run junk P ω ⟨pc, m, .running⟩ 1 = ⟨pc, m, .halted⟩ := by
  simp [queue_run_one, step, h]

private theorem run_stays (junk : ℕ → ℕ → BitVec w) (ω : Coins) (P : Program)
    (pc : ℕ) (m : Mem w) (k : ℕ) : run junk P ω ⟨pc, m, .halted⟩ k = ⟨pc, m, .halted⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [queue_run_add, ih, queue_run_one]; simp [step]

private theorem load_link (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (P : Program) (pc rd ra ri a i q : ℕ) (m : Mem w)
    (hcode : P[pc]? = some (.load rd ra ri))
    (ha : m.regs ra = .ptr a) (hi : m.regs ri = .word (BitVec.ofNat w i))
    (hs : i ≤ 1) (hblock : hasLinks m a) (hc : linkedCell m a i = some (.ptr q)) :
    run junk P ω ⟨pc, m, .running⟩ 1 = ⟨pc + 1, m.setReg rd (.ptr q), .running⟩ := by
  obtain ⟨B, hb, hsize, _, hdata⟩ := linkFields hblock hc
  have hfit : i % 2 ^ w = i := by
    have hw' : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw
    exact Nat.mod_eq_of_lt (by omega)
  simp [queue_run_one, step, hcode, ha, hi, hb, hfit, hdata, show i < B.size by omega]

theorem create_correct (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w) :
    let f := run junk create ω ⟨0, m, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧ f.mem.next = m.next + 1 ∧
      f.mem.coin = m.coin ∧ valid f.mem m.next [] ∧
      (∀ b ≠ m.next, f.mem.heap b = m.heap b) ∧
      ∃ B, f.mem.heap m.next = some B ∧ B.size = 2 := by
  simp [run, Function.iterate_succ_apply', step, create, Mem.setReg, Function.update,
    slot_one hw, slot_two hw, valid, path, edge, hasLinks, linkedCell]
  intro b hb
  simp [hb]

set_option maxHeartbeats 700000 in
theorem append_execution (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root tail node : ℕ)
    (hr : hasLinks m root) (ht : hasLinks m tail) (hn : hasLinks m node)
    (hprev : linkedCell m root 0 = some (.ptr tail)) :
    let start := ((m.setReg 0 (.ptr root)).setReg 1 (.ptr node))
    let f := run junk append ω ⟨0, start, .running⟩ 8
    f.status = .halted ∧ f.mem.heap = (insertTail m root tail node).heap ∧
      f.mem.coin = m.coin ∧ f.mem.next = m.next := by
  let start := ((m.setReg 0 (.ptr root)).setReg 1 (.ptr node))
  let ready := (((start.setReg 2 (.word 0)).setReg 3 (.word 1)).setReg 4 (.ptr tail))
  let stores : List LinkStore :=
    [⟨1, 2, 4, node, 0, tail⟩, ⟨1, 3, 0, node, 1, root⟩,
      ⟨4, 3, 1, tail, 1, node⟩, ⟨0, 2, 1, root, 0, node⟩]
  have hbefore : run junk append ω ⟨0, start, .running⟩ 3 = ⟨3, ready, .running⟩ := by
    obtain ⟨B, hb, hsize, _, hd⟩ := linkFields hr hprev
    simp [run, Function.iterate_succ_apply', step, append, ready, start, Mem.setReg,
      Function.update, slot_one hw, hb, hd, show 0 < B.size by omega]
  have hcode (j : ℕ) (hj : j < stores.length) : append[3 + j]? = some stores[j].instr := by
    change j < 4 at hj
    interval_cases j <;> rfl
  have hready : ∀ s ∈ stores, s.ready ready := by
    intro s hs
    simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      simp [ready, start, LinkStore.ready, Mem.setReg, Function.update, slot_one hw]
    all_goals first | exact hr | exact ht | exact hn
  have hstores := run_stores hw junk ω append stores 3 ready hcode hready
  have hfinish := run_halt junk ω append 7 (stores.foldl LinkStore.apply ready) rfl
  have htrace : run junk append ω ⟨0, start, .running⟩ 8 =
      ⟨7, stores.foldl LinkStore.apply ready, .halted⟩ := by
    rw [show 8 = (3 + 4) + 1 by decide, queue_run_add, queue_run_add, hbefore]
    rw [show 4 = stores.length by rfl, hstores]
    exact hfinish
  change (run junk append ω ⟨0, start, .running⟩ 8).status = .halted ∧ _
  rw [htrace]
  exact ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
theorem unlink_execution (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (left right node : ℕ) (hl : hasLinks m left) (hr : hasLinks m right)
    (hn : hasLinks m node) (hprev : linkedCell m node 0 = some (.ptr left))
    (hnext : linkedCell m node 1 = some (.ptr right)) :
    let f := run junk unlink ω ⟨0, m.setReg 0 (.ptr node), .running⟩ 7
    f.status = .halted ∧ f.mem.heap = (bypass m left right).heap ∧
      f.mem.coin = m.coin ∧ f.mem.next = m.next := by
  let start := m.setReg 0 (.ptr node)
  let ready := (((start.setReg 1 (.word 0)).setReg 2 (.word 1)).setReg 3 (.ptr left)).setReg 4 (.ptr right)
  let stores : List LinkStore := [⟨3, 2, 4, left, 1, right⟩, ⟨4, 1, 3, right, 0, left⟩]
  have hbefore : run junk unlink ω ⟨0, start, .running⟩ 4 = ⟨4, ready, .running⟩ := by
    obtain ⟨B, hb, hsize, _, hleft⟩ := linkFields hn hprev
    obtain ⟨B', hb', _, _, hright⟩ := linkFields hn hnext
    have hB : B' = B := Option.some.inj (hb'.symm.trans hb)
    subst B'
    simp [run, Function.iterate_succ_apply', step, unlink, ready, start, Mem.setReg,
      Function.update, slot_one hw, hb, hleft, hright, hsize, show 0 < B.size by omega]
  have hcode (j : ℕ) (hj : j < stores.length) : unlink[4 + j]? = some stores[j].instr := by
    change j < 2 at hj
    interval_cases j <;> rfl
  have hready : ∀ s ∈ stores, s.ready ready := by
    intro s hs
    simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;>
      simp [ready, start, LinkStore.ready, Mem.setReg, Function.update, slot_one hw]
    all_goals first | exact hl | exact hr
  have hstores := run_stores hw junk ω unlink stores 4 ready hcode hready
  have hfinish := run_halt junk ω unlink 6 (stores.foldl LinkStore.apply ready) rfl
  have htrace : run junk unlink ω ⟨0, start, .running⟩ 7 =
      ⟨6, stores.foldl LinkStore.apply ready, .halted⟩ := by
    rw [show 7 = (4 + 2) + 1 by decide, queue_run_add, queue_run_add, hbefore]
    rw [show 2 = stores.length by rfl, hstores]
    exact hfinish
  change (run junk unlink ω ⟨0, start, .running⟩ 7).status = .halted ∧ _
  rw [htrace]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem heap_eq_valid {m m' : Mem w} {root : ℕ} {xs : List ℕ}
    (hheap : m.heap = m'.heap) (h : valid m root xs) : valid m' root xs := by
  have hc (p i : ℕ) : linkedCell m p i = linkedCell m' p i := by
    simp only [linkedCell, hheap]
  refine ⟨h.1, ?_, ?_⟩
  · intro p hp
    obtain ⟨B, hb, hs, ho⟩ := h.2.1 p hp
    exact ⟨B, congrArg (fun heap => heap p) hheap.symm |>.trans hb, hs, ho⟩
  · apply path_edges h.2.2
    intro a _ b _ he
    exact ⟨(hc _ _).symm.trans he.1, (hc _ _).symm.trans he.2⟩

theorem append_correct (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root node : ℕ) (entries : List ℕ) (h : valid m root entries)
    (hn : hasLinks m node) (hnew : node ∉ root :: entries) :
    let start := ((m.setReg 0 (.ptr root)).setReg 1 (.ptr node))
    let f := run junk append ω ⟨0, start, .running⟩ 8
    f.status = .halted ∧ valid f.mem root (entries ++ [node]) ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.heap = (insertTail m root (entries.getLastD root) node).heap := by
  obtain ⟨hstop, hheap, hcoin, hcursor⟩ := append_execution hw junk ω m root
    (entries.getLastD root) node (h.2.1 _ (by simp)) (h.2.1 _ (tail_mem _ _)) hn
    (path_last h.2.2).2
  exact ⟨hstop, heap_eq_valid hheap.symm (valid_insertTail h hn hnew), hcursor, hcoin, hheap⟩

theorem unlink_correct (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root node : ℕ) (xs ys : List ℕ) (h : valid m root (xs ++ node :: ys)) :
    let f := run junk unlink ω ⟨0, m.setReg 0 (.ptr node), .running⟩ 7
    f.status = .halted ∧ valid f.mem root (xs ++ ys) ∧ f.mem.next = m.next ∧
      f.mem.coin = m.coin ∧ f.mem.heap = (bypass m (xs.getLastD root) (ys.headD root)).heap := by
  let left := xs.getLastD root
  let right := ys.headD root
  obtain ⟨hpref, hsuff⟩ := (path_cut root root node xs ys).1 h.2.2
  have hleft : left ∈ root :: (xs ++ node :: ys) :=
    ((List.sublist_append_left xs _).cons_cons root).subset (tail_mem root xs)
  have hright : right ∈ root :: (xs ++ node :: ys) := by cases ys <;> simp [right]
  obtain ⟨hstop, hheap, hcoin, hcursor⟩ := unlink_execution hw junk ω m left right node
    (h.2.1 _ hleft) (h.2.1 _ hright) (h.2.1 _ (by simp))
    (path_last hpref).2 (path_first hsuff).1
  exact ⟨hstop, heap_eq_valid hheap.symm (valid_bypass h), hcursor, hcoin, hheap⟩

private theorem move_empty_execution (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (src dst : ℕ) (hsrc : hasLinks m src)
    (hnext : linkedCell m src 1 = some (.ptr src)) :
    let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
    let f := run junk moveFirst ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.regs 0 = .word 0 ∧ f.mem.heap = m.heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
  obtain ⟨B, hb, hsize, _, hdata⟩ := linkFields hsrc hnext
  have hwzero : w ≠ 0 := by omega
  let finish := (((((start.setReg 2 (.word 0)).setReg 3 (.word 1)).setReg 4 (.ptr src))
    |>.setReg 5 (.word 1))).setReg 0 (.word 0)
  have htrace : run junk moveFirst ω ⟨0, start, .running⟩ 7 = ⟨16, finish, .halted⟩ := by
    simp [run, Function.iterate_succ_apply', step, moveFirst, finish, start, Mem.setReg,
      Function.update, slot_one hw, hb, hdata, hsize, hwzero]
  change (run junk moveFirst ω ⟨0, start, .running⟩ 15).status = .halted ∧ _
  rw [show 15 = 7 + 8 by decide, queue_run_add, htrace, run_stays]
  exact ⟨rfl, by simp [finish, Mem.setReg], rfl, rfl, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem move_nonempty_execution (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (src dst node right tail : ℕ)
    (hs : hasLinks m src) (hd : hasLinks m dst) (hn : hasLinks m node)
    (hr : hasLinks m right) (ht : hasLinks m tail)
    (hnew : node ≠ src) (hdiff : dst ≠ right)
    (hfirst : linkedCell m src 1 = some (.ptr node))
    (hfollow : linkedCell m node 1 = some (.ptr right))
    (hlast : linkedCell m dst 0 = some (.ptr tail)) :
    let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
    let f := run junk moveFirst ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.regs 0 = .ptr node ∧
      f.mem.heap = (insertTail (bypass m src right) dst tail node).heap ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin := by
  let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
  let ready := (((((start.setReg 2 (.word 0)).setReg 3 (.word 1)).setReg 4 (.ptr node))
    |>.setReg 5 (.word 0))).setReg 6 (.ptr right)
  let cut := bypass ready src right
  let ready' := cut.setReg 7 (.ptr tail)
  let cutStores : List LinkStore := [⟨0, 3, 6, src, 1, right⟩, ⟨6, 2, 0, right, 0, src⟩]
  let joinStores : List LinkStore :=
    [⟨4, 2, 7, node, 0, tail⟩, ⟨4, 3, 1, node, 1, dst⟩,
      ⟨7, 3, 4, tail, 1, node⟩, ⟨1, 2, 4, dst, 0, node⟩]
  have hpref : run junk moveFirst ω ⟨0, start, .running⟩ 6 = ⟨6, ready, .running⟩ := by
    obtain ⟨B, hb, hsz, _, hv⟩ := linkFields hs hfirst
    obtain ⟨C, hc, hcz, _, hd⟩ := linkFields hn hfollow
    simp [run, Function.iterate_succ_apply', step, moveFirst, ready, start, Mem.setReg,
      Function.update, slot_one hw, hb, hv, hc, hd, hsz, hcz, hnew]
  have hcutCode (j : ℕ) (hj : j < cutStores.length) :
      moveFirst[6 + j]? = some cutStores[j].instr := by
    change j < 2 at hj
    interval_cases j <;> rfl
  have hcutReady : ∀ s ∈ cutStores, s.ready ready := by
    intro s hx
    simp only [cutStores, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      simp [ready, start, LinkStore.ready, Mem.setReg, Function.update, slot_one hw]
    all_goals first | exact hs | exact hr
  have hcutTrace : run junk moveFirst ω ⟨6, ready, .running⟩ 2 = ⟨8, cut, .running⟩ :=
    run_stores hw junk ω moveFirst cutStores 6 ready hcutCode hcutReady
  have hread : run junk moveFirst ω ⟨8, cut, .running⟩ 1 = ⟨9, ready', .running⟩ := by
    apply load_link hw junk ω moveFirst 8 7 1 2 dst 0 tail cut rfl
    · simp [cut, bypass, ready, start, Mem.setReg, Function.update]
    · simp [cut, bypass, ready, start, Mem.setReg, Function.update]
    · decide
    · exact hasLinks_bypass _ _ _ _ hd
    · unfold cut bypass
      rw [linkedCell_other _ _ _ _ _ _ (Or.inl hdiff),
        linkedCell_other _ _ _ _ _ _ (Or.inr (by decide : 0 ≠ 1))]
      exact hlast
  have hjoinCode (j : ℕ) (hj : j < joinStores.length) :
      moveFirst[9 + j]? = some joinStores[j].instr := by
    change j < 4 at hj
    interval_cases j <;> rfl
  have hjoinReady : ∀ s ∈ joinStores, s.ready ready' := by
    intro s hx
    simp only [joinStores, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [ready', cut, bypass, ready, start, LinkStore.ready, Mem.setReg, Function.update,
        slot_one hw]
    all_goals
      change hasLinks cut _
      apply hasLinks_bypass
      first | exact hn | exact ht | exact hd
  let joined := joinStores.foldl LinkStore.apply ready'
  have hjoinTrace : run junk moveFirst ω ⟨9, ready', .running⟩ 4 = ⟨13, joined, .running⟩ :=
    run_stores hw junk ω moveFirst joinStores 9 ready' hjoinCode hjoinReady
  have hjoined : joined.regs 4 = .ptr node := by
    simp [joined, joinStores, LinkStore.apply, ready', cut, bypass, ready, start, Mem.setReg,
      Function.update]
  have hfinal : run junk moveFirst ω ⟨13, joined, .running⟩ 2 =
      ⟨14, joined.setReg 0 (.ptr node), .halted⟩ := by
    simp [run, Function.iterate_succ_apply', step, moveFirst, hjoined]
  have htrace : run junk moveFirst ω ⟨0, start, .running⟩ 15 =
      ⟨14, joined.setReg 0 (.ptr node), .halted⟩ := by
    rw [show 15 = (((6 + 2) + 1) + 4) + 2 by decide, queue_run_add, queue_run_add,
      queue_run_add, queue_run_add, hpref, hcutTrace, hread, hjoinTrace, hfinal]
  change (run junk moveFirst ω ⟨0, start, .running⟩ 15).status = .halted ∧ _
  rw [htrace]
  exact ⟨rfl, by simp [Mem.setReg], rfl, rfl, rfl⟩

private theorem writeLink_space (m : Mem w) (p i q : ℕ) : (writeLink m p i q).space = m.space := by
  unfold Mem.space
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b = p
  · subst b
    cases h : m.heap p <;> simp [writeLink, h]
  · simp [writeLink, hb]

theorem write_transferred_links_payload (m : Mem w) (src dst node next tail p i : ℕ) (hi : 2 ≤ i) :
    linkedCell (insertTail (bypass m src next) dst tail node) p i = linkedCell m p i := by
  simp only [insertTail, bypass]
  repeat rw [cell_nonlink_write _ _ _ _ _ _ (by omega)]

theorem write_transferred_links_space (m : Mem w) (src dst node next tail : ℕ) :
    (insertTail (bypass m src next) dst tail node).space = m.space := by
  simp only [insertTail, bypass, writeLink_space]

private theorem heap_space_eq {m m' : Mem w} (hn : m.next = m'.next) (hh : m.heap = m'.heap) :
    m.space = m'.space := by
  simp only [Mem.space, hn, hh]

/-- Move the oldest entry in constant time, preserving both ordered
queues, every entry payload, and space. On an empty source the program
leaves the heap alone and returns word zero. -/
theorem moveFirst_correct (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (src dst : ℕ) (old target : List ℕ)
    (hs : valid m src old) (hd : valid m dst target)
    (hdisj : List.Disjoint (src :: old) (dst :: target)) :
    let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
    let f := run junk moveFirst ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧ f.mem.space = m.space ∧
      (∀ p i, 2 ≤ i → linkedCell f.mem p i = linkedCell m p i) ∧
      (match old with
      | [] => f.mem.regs 0 = .word 0 ∧ f.mem.heap = m.heap
      | node :: rest => f.mem.regs 0 = .ptr node ∧ valid f.mem src rest ∧
          valid f.mem dst (target ++ [node]) ∧
          List.Disjoint (src :: rest) (dst :: (target ++ [node]))) := by
  cases old with
  | nil =>
    obtain ⟨hstop, hres, hheap, hnext, hcoin⟩ :=
      move_empty_execution hw junk ω m src dst (hs.2.1 _ (by simp)) hs.2.2.1
    refine ⟨hstop, hnext, hcoin, heap_space_eq hnext hheap, ?_, hres, hheap⟩
    intro p i _
    simp only [linkedCell, hheap]
  | cons node rest =>
    let next := rest.headD src
    let tail := target.getLastD dst
    let cut := bypass m src next
    let joined := insertTail cut dst tail node
    have hsrc : src ∈ src :: node :: rest := by simp
    have hnode : node ∈ src :: node :: rest := by simp
    have hnext : next ∈ src :: node :: rest := by cases rest <;> simp [next]
    have hdst : dst ∈ dst :: target := by simp
    have htail : tail ∈ dst :: target := tail_mem dst target
    have hnotsrc : node ≠ src := fun e =>
      (List.nodup_cons.mp hs.1).1 (e ▸ List.mem_cons_self)
    have hnodeOld : node ∉ src :: rest := by
      intro hm
      rcases List.mem_cons.mp hm with eq | hm
      · exact hnotsrc eq
      · exact (List.nodup_cons.mp (List.nodup_cons.mp hs.1).2).1 hm
    have hdNext : dst ≠ next := fun e => hdisj hnext (e ▸ hdst)
    have hcutSrc : valid cut src rest := valid_bypass (xs := []) (ys := rest) hs
    have hcutDst : valid cut dst target :=
      valid_write_away (valid_write_away hd (hdisj hsrc)) (hdisj hnext)
    have hjoinedDst : valid joined dst (target ++ [node]) :=
      valid_insertTail hcutDst (hasLinks_bypass _ _ _ _ (hs.2.1 _ hnode)) (hdisj hnode)
    have haway (p : ℕ) (hp : p ∈ dst :: target) : p ∉ src :: rest := by
      intro hh
      exact hdisj ((List.sublist_cons_self node rest |>.cons_cons src).subset hh) hp
    have hjoinedSrc : valid joined src rest :=
      valid_write_away (valid_write_away (valid_write_away (valid_write_away hcutSrc hnodeOld)
        hnodeOld) (haway tail htail)) (haway dst hdst)
    have hjoinedDisj : List.Disjoint (src :: rest) (dst :: (target ++ [node])) := by
      intro p hp hq
      rw [← List.cons_append, List.mem_append, List.mem_singleton] at hq
      exact hq.elim (fun ht => haway p ht hp) (fun he => hnodeOld (he ▸ hp))
    obtain ⟨hstop, hres, hheap, hcursor, hcoin⟩ :=
      move_nonempty_execution hw junk ω m src dst node next tail (hs.2.1 _ hsrc) (hd.2.1 _ hdst)
        (hs.2.1 _ hnode) (hs.2.1 _ hnext) (hd.2.1 _ htail) hnotsrc hdNext
        hs.2.2.1.1 (path_first hs.2.2.2).1 (path_last hd.2.2).2
    have heq : joined.next = m.next := rfl
    refine ⟨hstop, hcursor, hcoin, (heap_space_eq (hcursor.trans heq.symm) hheap).trans
      (write_transferred_links_space m src dst node next tail), ?_, hres, ?_, ?_, hjoinedDisj⟩
    · intro p i hi
      have hcell := write_transferred_links_payload m src dst node next tail p i hi
      simpa only [linkedCell, hheap] using hcell
    · exact heap_eq_valid hheap.symm hjoinedSrc
    · exact heap_eq_valid hheap.symm hjoinedDst

end DynStrings.Supplement.TableQueue

open DynStrings.Supplement DynStrings.Supplement.TableQueue

theorem solution {w : ℕ} :
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w),
    let f := run junk create ω ⟨0, m, .running⟩ 7
    f.status = .halted ∧ f.mem.regs 0 = .ptr m.next ∧ f.mem.next = m.next + 1 ∧
      f.mem.coin = m.coin ∧ valid f.mem m.next [] ∧
      (∀ b ≠ m.next, f.mem.heap b = m.heap b) ∧
      ∃ B, f.mem.heap m.next = some B ∧ B.size = 2) ∧
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root node : ℕ) (entries : List ℕ) (h : valid m root entries)
    (hn : hasLinks m node) (hnew : node ∉ root :: entries),
    let start := ((m.setReg 0 (.ptr root)).setReg 1 (.ptr node))
    let f := run junk append ω ⟨0, start, .running⟩ 8
    f.status = .halted ∧ valid f.mem root (entries ++ [node]) ∧
      f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      f.mem.heap = (insertTail m root (entries.getLastD root) node).heap) ∧
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (root node : ℕ) (xs ys : List ℕ) (h : valid m root (xs ++ node :: ys)),
    let f := run junk unlink ω ⟨0, m.setReg 0 (.ptr node), .running⟩ 7
    f.status = .halted ∧ valid f.mem root (xs ++ ys) ∧ f.mem.next = m.next ∧
      f.mem.coin = m.coin ∧ f.mem.heap = (bypass m (xs.getLastD root) (ys.headD root)).heap) ∧
    (∀ (hw : 2 ≤ w) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (src dst : ℕ) (old target : List ℕ)
    (hs : valid m src old) (hd : valid m dst target)
    (hdisj : List.Disjoint (src :: old) (dst :: target)),
    let start := (m.setReg 0 (.ptr src)).setReg 1 (.ptr dst)
    let f := run junk moveFirst ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧ f.mem.space = m.space ∧
      (∀ p i, 2 ≤ i → linkedCell f.mem p i = linkedCell m p i) ∧
      (match old with
      | [] => f.mem.regs 0 = .word 0 ∧ f.mem.heap = m.heap
      | node :: rest => f.mem.regs 0 = .ptr node ∧ valid f.mem src rest ∧
          valid f.mem dst (target ++ [node]) ∧
          List.Disjoint (src :: rest) (dst :: (target ++ [node])))) := by
  exact ⟨create_correct, append_correct, unlink_correct, moveFirst_correct⟩
