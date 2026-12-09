-- Prove2me | solution 1 for DynBrooks.banked_source_data_correct
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:44:45.106646+00:00
-- url     : https://prove2.me/submissions/80efd4af-dd1d-494b-9b62-8881c573eda1

import Definitions.hex_ce.hex_6e.Def_DynBrooks_BankedSourceData

open DynBrooks

private theorem nextBank {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (n : ℕ) :
    bankRun L ω c (n+1) = bankStep L ω (bankRun L ω c n) :=
  Function.iterate_succ_apply' _ _ _

private theorem coreOne {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (h : L[c.cpu.pc]? = some (.core (.one 0))) :
    bankStep L ω c = {c with cpu:=c.cpu.assign 0 1} := by
  simp [bankStep, h, step, List.getElem?_map, BankInstr.coreOpcode]

private theorem coreBinary {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (o : BankALU) (h : L[c.cpu.pc]? = some (.core (o.code 0 0 1))) :
    bankStep L ω c = {c with cpu:=c.cpu.assign 0 (o.eval (c.cpu.mem 0) (c.cpu.mem 1))} := by
  cases o <;> simp_all [bankStep, step, List.getElem?_map, BankInstr.coreOpcode, BankALU.code, BankALU.eval]

private theorem sourceBinary {w : ℕ} {R : Program} {η : ℕ → BitVec w} {s : Config w}
    (o : BankALU) (i j k : ℕ) (h : R[s.pc]? = some (o.code i j k)) :
    step R η s = s.assign i (o.eval (s.mem j) (s.mem k)) := by
  cases o <;> simp_all [step, BankALU.code, BankALU.eval]

private theorem fetchStep {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (b : ℕ) (key : BankKey) (dst : ℕ) (h : L[c.cpu.pc]? = some (.fetch b key dst)) :
    bankStep L ω c = {c with cpu:=c.cpu.assign dst (c.cells (b,key.eval c.cpu))} := by
  simp [bankStep,h]

private theorem putStep {w : ℕ} {L : BankProgram} {ω : ℕ → BitVec w} {c : BankConfig w}
    (b : ℕ) (key : BankKey) (src : ℕ) (h : L[c.cpu.pc]? = some (.put b key src)) :
    bankStep L ω c = ⟨{c.cpu with pc:=c.cpu.pc+1},c.cells.update (b,key.eval c.cpu) (c.cpu.mem src)⟩ := by
  simp [bankStep,h]

private theorem bankWrite {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (g : ℕ → BitVec w)
    (b i : ℕ) (v : BitVec w) (hg : ∀ a, f (b,a) = g a) (a : ℕ) :
    (f.update (b,i) v) (b,a) = Function.update g i v a := by
  by_cases h : a = i <;> simp_all [Finsupp.update_apply,Function.update]

private theorem bankFrame {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (b i : ℕ) (v : BitVec w) :
    ∀ b' ≠ b, ∀ a, (f.update (b,i) v) (b',a) = f (b',a) := by
  intro b' h a
  simp [Finsupp.update_apply, h]

private theorem bankSpace {w : ℕ} (f : (ℕ × ℕ) →₀ BitVec w) (key : ℕ × ℕ) (v : BitVec w) :
    (f.update key v).support.card ≤ f.support.card+1 :=
  (Finset.card_le_card (Finsupp.support_update_subset f key (b := v))).trans (Finset.card_insert_le _ _)

theorem solution : BankDataBlockSpec := by
  intro o b L entry link w ω η c R s hpc hsource hmem
  dsimp only
  cases o with
  | one i =>
    have vstep : step R η s = s.assign i (1) := by
      simp only [step, hsource, BankDataOp.source]
    rw [vstep]
    have l0 : L[entry+0]? = some (.core (.one 0)) := link 0 (by simp [BankDataOp.block])
    let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 1}
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      apply coreOne
      change L[c.cpu.pc+0]? = _
      rw [hpc]
      exact l0
    have l1 : L[entry+1]? = some (.put b (BankKey.lit i) 0) := link 1 (by simp [BankDataOp.block])
    let c2 : BankConfig w := ⟨{c1.cpu with pc:=c1.cpu.pc+1},c1.cells.update (b,(BankKey.lit i).eval c1.cpu) (c1.cpu.mem 0)⟩
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      apply putStep b (BankKey.lit i) 0
      change L[c.cpu.pc+1]? = _
      rw [hpc]
      exact l1
    simp only [BankDataOp.block, List.length_cons, List.length_nil] at *
    change 2 ≤ 4 ∧ _ ∧ (bankRun L ω c 2).cpu.pc = entry+2 ∧ _
    rw [r2]
    refine ⟨by decide,rfl,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
    · change c.cpu.pc+2 = entry+2
      rw [hpc]
    · intro a
      simpa [c2, c1, Config.assign, BankKey.eval, hmem] using bankWrite c.cells s.mem b i (1) hmem a
    · intro b' hb a
      simpa [c2, c1, Config.assign, BankKey.eval, hmem] using bankFrame c.cells b i (1) b' hb a
    · intro a ha
      have hn : a ≠ 0 := by omega
      have hn' : a ≠ 1 := by omega
      simp [c2, c1, Config.assign, hn]
    · intro t ht
      change t ≤ 2 at ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
      · rw [r2]
        exact bankSpace _ _ _
  | binary op i j k =>
    have vstep : step R η s = s.assign i (op.eval (s.mem j) (s.mem k)) := by
      exact sourceBinary op i j k hsource
    rw [vstep]
    have l0 : L[entry+0]? = some (.fetch b (BankKey.lit j) 0) := link 0 (by simp [BankDataOp.block])
    let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (c.cells (b, (BankKey.lit j).eval c.cpu))}
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      apply fetchStep b (BankKey.lit j) 0
      change L[c.cpu.pc+0]? = _
      rw [hpc]
      exact l0
    have l1 : L[entry+1]? = some (.fetch b (BankKey.lit k) 1) := link 1 (by simp [BankDataOp.block])
    let c2 : BankConfig w := {c1 with cpu:=c1.cpu.assign 1 (c1.cells (b, (BankKey.lit k).eval c1.cpu))}
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      apply fetchStep b (BankKey.lit k) 1
      change L[c.cpu.pc+1]? = _
      rw [hpc]
      exact l1
    have l2 : L[entry+2]? = some (.core (op.code 0 0 1)) := link 2 (by simp [BankDataOp.block])
    let c3 : BankConfig w := {c2 with cpu:=c2.cpu.assign 0 (op.eval (c2.cpu.mem 0) (c2.cpu.mem 1))}
    have r3 : bankRun L ω c 3 = c3 := by
      rw [show 3 = 2+1 from rfl, nextBank, r2]
      apply coreBinary op
      change L[c.cpu.pc+2]? = _
      rw [hpc]
      exact l2
    have l3 : L[entry+3]? = some (.put b (BankKey.lit i) 0) := link 3 (by simp [BankDataOp.block])
    let c4 : BankConfig w := ⟨{c3.cpu with pc:=c3.cpu.pc+1},c3.cells.update (b,(BankKey.lit i).eval c3.cpu) (c3.cpu.mem 0)⟩
    have r4 : bankRun L ω c 4 = c4 := by
      rw [show 4 = 3+1 from rfl, nextBank, r3]
      apply putStep b (BankKey.lit i) 0
      change L[c.cpu.pc+3]? = _
      rw [hpc]
      exact l3
    simp only [BankDataOp.block, List.length_cons, List.length_nil] at *
    change 4 ≤ 4 ∧ _ ∧ (bankRun L ω c 4).cpu.pc = entry+4 ∧ _
    rw [r4]
    refine ⟨by decide,rfl,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
    · change c.cpu.pc+4 = entry+4
      rw [hpc]
    · intro a
      simpa [c4, c3, c2, c1, Config.assign, BankKey.eval, hmem] using bankWrite c.cells s.mem b i (op.eval (s.mem j) (s.mem k)) hmem a
    · intro b' hb a
      simpa [c4, c3, c2, c1, Config.assign, BankKey.eval, hmem] using bankFrame c.cells b i (op.eval (s.mem j) (s.mem k)) b' hb a
    · intro a ha
      have hn : a ≠ 0 := by omega
      have hn' : a ≠ 1 := by omega
      simp [c4, c3, c2, c1, Config.assign, hn, hn']
    · intro t ht
      change t ≤ 4 at ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
      · rw [r2]
        exact Nat.le_succ _
      · rw [r3]
        exact Nat.le_succ _
      · rw [r4]
        exact bankSpace _ _ _
  | load i j =>
    have vstep : step R η s = s.assign i (s.mem (s.mem j).toNat) := by
      simp only [step, hsource, BankDataOp.source]
    rw [vstep]
    have l0 : L[entry+0]? = some (.fetch b (BankKey.lit j) 0) := link 0 (by simp [BankDataOp.block])
    let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (c.cells (b, (BankKey.lit j).eval c.cpu))}
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      apply fetchStep b (BankKey.lit j) 0
      change L[c.cpu.pc+0]? = _
      rw [hpc]
      exact l0
    have l1 : L[entry+1]? = some (.fetch b (BankKey.reg 0) 0) := link 1 (by simp [BankDataOp.block])
    let c2 : BankConfig w := {c1 with cpu:=c1.cpu.assign 0 (c1.cells (b, (BankKey.reg 0).eval c1.cpu))}
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      apply fetchStep b (BankKey.reg 0) 0
      change L[c.cpu.pc+1]? = _
      rw [hpc]
      exact l1
    have l2 : L[entry+2]? = some (.put b (BankKey.lit i) 0) := link 2 (by simp [BankDataOp.block])
    let c3 : BankConfig w := ⟨{c2.cpu with pc:=c2.cpu.pc+1},c2.cells.update (b,(BankKey.lit i).eval c2.cpu) (c2.cpu.mem 0)⟩
    have r3 : bankRun L ω c 3 = c3 := by
      rw [show 3 = 2+1 from rfl, nextBank, r2]
      apply putStep b (BankKey.lit i) 0
      change L[c.cpu.pc+2]? = _
      rw [hpc]
      exact l2
    simp only [BankDataOp.block, List.length_cons, List.length_nil] at *
    change 3 ≤ 4 ∧ _ ∧ (bankRun L ω c 3).cpu.pc = entry+3 ∧ _
    rw [r3]
    refine ⟨by decide,rfl,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
    · change c.cpu.pc+3 = entry+3
      rw [hpc]
    · intro a
      simpa [c3, c2, c1, Config.assign, BankKey.eval, hmem] using bankWrite c.cells s.mem b i (s.mem (s.mem j).toNat) hmem a
    · intro b' hb a
      simpa [c3, c2, c1, Config.assign, BankKey.eval, hmem] using bankFrame c.cells b i (s.mem (s.mem j).toNat) b' hb a
    · intro a ha
      have hn : a ≠ 0 := by omega
      have hn' : a ≠ 1 := by omega
      simp [c3, c2, c1, Config.assign, hn]
    · intro t ht
      change t ≤ 3 at ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
      · rw [r2]
        exact Nat.le_succ _
      · rw [r3]
        exact bankSpace _ _ _
  | store i j =>
    have vstep : step R η s = s.assign (s.mem i).toNat (s.mem j) := by
      simp only [step, hsource, BankDataOp.source]
    rw [vstep]
    have l0 : L[entry+0]? = some (.fetch b (BankKey.lit i) 0) := link 0 (by simp [BankDataOp.block])
    let c1 : BankConfig w := {c with cpu:=c.cpu.assign 0 (c.cells (b, (BankKey.lit i).eval c.cpu))}
    have r1 : bankRun L ω c 1 = c1 := by
      rw [show 1 = 0+1 from rfl, nextBank]
      change bankStep L ω c = _
      apply fetchStep b (BankKey.lit i) 0
      change L[c.cpu.pc+0]? = _
      rw [hpc]
      exact l0
    have l1 : L[entry+1]? = some (.fetch b (BankKey.lit j) 1) := link 1 (by simp [BankDataOp.block])
    let c2 : BankConfig w := {c1 with cpu:=c1.cpu.assign 1 (c1.cells (b, (BankKey.lit j).eval c1.cpu))}
    have r2 : bankRun L ω c 2 = c2 := by
      rw [show 2 = 1+1 from rfl, nextBank, r1]
      apply fetchStep b (BankKey.lit j) 1
      change L[c.cpu.pc+1]? = _
      rw [hpc]
      exact l1
    have l2 : L[entry+2]? = some (.put b (BankKey.reg 0) 1) := link 2 (by simp [BankDataOp.block])
    let c3 : BankConfig w := ⟨{c2.cpu with pc:=c2.cpu.pc+1},c2.cells.update (b,(BankKey.reg 0).eval c2.cpu) (c2.cpu.mem 1)⟩
    have r3 : bankRun L ω c 3 = c3 := by
      rw [show 3 = 2+1 from rfl, nextBank, r2]
      apply putStep b (BankKey.reg 0) 1
      change L[c.cpu.pc+2]? = _
      rw [hpc]
      exact l2
    simp only [BankDataOp.block, List.length_cons, List.length_nil] at *
    change 3 ≤ 4 ∧ _ ∧ (bankRun L ω c 3).cpu.pc = entry+3 ∧ _
    rw [r3]
    refine ⟨by decide,rfl,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
    · change c.cpu.pc+3 = entry+3
      rw [hpc]
    · intro a
      simpa [c3, c2, c1, Config.assign, BankKey.eval, hmem] using bankWrite c.cells s.mem b (s.mem i).toNat (s.mem j) hmem a
    · intro b' hb a
      simpa [c3, c2, c1, Config.assign, BankKey.eval, hmem] using bankFrame c.cells b (s.mem i).toNat (s.mem j) b' hb a
    · intro a ha
      have hn : a ≠ 0 := by omega
      have hn' : a ≠ 1 := by omega
      simp [c3, c2, c1, Config.assign, hn, hn']
    · intro t ht
      change t ≤ 3 at ht
      interval_cases t
      · exact Nat.le_succ _
      · rw [r1]
        exact Nat.le_succ _
      · rw [r2]
        exact Nat.le_succ _
      · rw [r3]
        exact bankSpace _ _ _
