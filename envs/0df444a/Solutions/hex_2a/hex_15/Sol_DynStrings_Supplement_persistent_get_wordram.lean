-- Prove2me | solution 1 for DynStrings.Supplement.persistent_get_wordram
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:13:16.708458+00:00
-- url     : https://prove2.me/submissions/6848ef14-7a61-4f9c-a007-7619e2f96732

import Theorems.hex_9f.hex_5a.Thm_DynStrings_Supplement_tree_retrieval_wordram

open DynStrings DynStrings.Supplement

private theorem fixed_after_halt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) {a b : ℕ} (hab : a ≤ b)
    (ha : (run junk P ω c a).status = .halted) :
    run junk P ω c b = run junk P ω c a := by
  have hstay (q : ℕ) : run junk P ω (run junk P ω c a) q = run junk P ω c a := by
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [run, Function.iterate_succ_apply']
      change step junk P ω (run junk P ω (run junk P ω c a) q) = _
      rw [ih]
      simp [step, ha]
  have hadd : run junk P ω c (a + (b - a)) =
      run junk P ω (run junk P ω c a) (b - a) := by
    simp only [run, Function.iterate_add_apply, Nat.add_comm a (b - a)]
  calc
    _ = run junk P ω c (a + (b - a)) := by rw [Nat.add_sub_of_le hab]
    _ = _ := hadd.trans (hstay _)

set_option maxHeartbeats 1200000 in
theorem solution {w : ℕ} (hw : 2 ≤ w) (D : DataStructure)
    (hD : D.get = treeRead D.emptyHandle) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (st : HState w) (σ : List Op) (x : HRef) (depth : ℕ)
    (layout :
      (str σ x = [] ∧ handleVal D st x = .word (BitVec.ofNat w D.emptyHandle)) ∨
      ∃ (root node : ℕ) (R : Block w) (nodes height : ℕ),
        handleVal D st x = .ptr root ∧ st.mem.heap root = some R ∧ 0 < R.size ∧
        R.data 0 = .ptr node ∧
        ReadableTree st.mem node ((str σ x).map (BitVec.ofNat w)) nodes height ∧ height ≤ depth)
    (hfront : ∀ b, st.mem.next ≤ b → st.mem.heap b = none)
    (hfit : (str σ x).length < 2 ^ w) :
    ∃ st' r, doOp D junk ω st (.get x) = some (st', r) ∧
      AnswerOK D σ r (.get x) ∧ r.time ≤ 96 * (1 + (str σ x).length) ∧ r.transient ≤ 4 * depth := by
  let c : Config w := ⟨0, startMem D st (.get x), .running⟩
  let word (a : ℕ) := BitVec.ofNat w a
  have hW :
      ∃ ticks : ℕ,
        let fin := run junk (treeRead D.emptyHandle) ω c ticks
        ticks ≤ 96 * (1 + (str σ x).length) ∧ fin.status = .halted ∧
        fin.mem.regs 0 = .ptr st.mem.next ∧
        (∃ B, fin.mem.heap st.mem.next = some B ∧ B.size = (str σ x).length ∧
          ∀ i (hi : i < (str σ x).length), B.data i = .word (word (str σ x)[i])) ∧
        (∀ i ≤ ticks, transientAt st.mem.next fin.mem (run junk (treeRead D.emptyHandle) ω c i).mem ≤ 4 * depth) := by
    rcases layout with ⟨he, hv⟩ | ⟨root, node, R, nodes, height, hv, hR, hsize, hroot, hcert, hheight⟩
    · have hc : c = ⟨0, st.mem.setReg 0 (.word (BitVec.ofNat w D.emptyHandle)), .running⟩ := by
        simp [c, startMem, hv]
      have hp := tree_retrieval_wordram.1 hw junk ω D.emptyHandle st.mem
      refine ⟨11, ?_⟩
      simp only [hc]
      obtain ⟨hs, hres, ⟨B, hb, hbsize, hown⟩, hspace⟩ := hp
      refine ⟨Nat.le_trans (by decide : 11 ≤ 96) (by omega), ?_, ?_, ⟨B, ?_,
        by simpa [he] using hbsize, ?_⟩, ?_⟩
      · exact hs
      · exact hres
      · exact hb
      · intro i hi
        simp [he] at hi
      · intro i hi
        exact (hspace hfront i hi).le.trans (Nat.zero_le _)
    · have hc : c = ⟨0, st.mem.setReg 0 (.ptr root), .running⟩ := by
        simp [c, startMem, hv]
      obtain ⟨ticks, ht, hs, hres, _, _, ⟨B, hb, hBsize, hown, htext⟩, hwork⟩ :=
        tree_retrieval_wordram.2 hw junk ω D.emptyHandle st.mem root node R
          ((str σ x).map word) nodes height hcert (by simpa using hfit) hR hsize hroot
      refine ⟨ticks, ?_⟩
      simp only [hc]
      refine ⟨?_, hs, hres, ⟨B, hb, by simpa using hBsize, ?_⟩, ?_⟩
      · simp only [List.length_map] at ht
        exact ht.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      · intro j hj
        have hj' : j < ((str σ x).map word).length := by rwa [List.length_map]
        exact (htext j hj').trans (congrArg Val.word (List.getElem_map word))
      · intro j hj
        exact (hwork hfront j hj).trans (Nat.mul_le_mul_left _ hheight)
  obtain ⟨ticks, htime, hhalts, hout, ⟨B, hB, hsize, htext⟩, hspace⟩ := hW
  have hhalting : Halts junk (treeRead D.emptyHandle) ω c := ⟨ticks, hhalts⟩
  let time := haltTime junk (treeRead D.emptyHandle) ω c
  let fin := (run junk (treeRead D.emptyHandle) ω c time).mem
  have htime' : time ≤ ticks := by
    unfold time haltTime
    rw [dif_pos hhalting]
    exact Nat.find_min' hhalting hhalts
  have hh' : (run junk (treeRead D.emptyHandle) ω c time).status = .halted := by
    unfold time haltTime
    rw [dif_pos hhalting]
    exact Nat.find_spec hhalting
  have hfin : (run junk (treeRead D.emptyHandle) ω c ticks).mem = fin :=
    congrArg Config.mem (fixed_after_halt junk (treeRead D.emptyHandle) ω c htime' hh')
  have hprog : D.prog (.get x) = treeRead D.emptyHandle := hD
  unfold doOp
  rw [hprog]
  rw [if_pos hhalting]
  refine ⟨_, _, rfl, ?_, htime'.trans htime, ?_⟩
  · change ∃ B', pointee fin (fin.regs 0) = some B' ∧ B'.size = _ ∧ _
    rw [hfin] at hout hB
    refine ⟨B, ?_, hsize, ?_⟩
    · simpa [hout, pointee] using hB
    · intro i hi
      rw [← List.getElem_eq_getD (h := hi)]
      exact htext i hi
  · change (Finset.range (time + 1)).sup
      (fun k => transientAt st.mem.next fin (run junk (treeRead D.emptyHandle) ω c k).mem) ≤ 4 * depth
    apply Finset.sup_le
    intro j hj
    rw [← hfin]
    exact hspace j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans htime')

