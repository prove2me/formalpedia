-- Prove2me | Definitions.hex_0d.hex_1f.Def_HCLS_C2
-- name    : HCLS_C2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:38:54.604509+00:00
-- url     : https://prove2.me/theorems/0d1f9cfe-a1fe-5ea5-b1fa-51432ddf4c43
-- title:
--   HCLS library C2: top-level program and main theorem from specifications
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): the top-level program (parameter loading, initialization, pin checks, root sampler) and the proof of the local perfect sampling theorem from the specifications of the initialization and root routines.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2
import Definitions.hex_74.hex_9c.Def_HCLS_B3

section
namespace HCLS
open HardCoreLocalSampling.Local

def enc : Instr → InstrCode
  | .lcopy a b => (0, a, b, 0, 0)
  | .lload a b => (1, a, b, 0, 0)
  | .lstore a b => (2, a, b, 0, 0)
  | .ljeq a b c => (3, a, b, c, 0)
  | .ljlt a b c => (4, a, b, c, 0)
  | .azero a => (5, a, 0, 0, 0)
  | .ainc a => (6, a, 0, 0, 0)
  | .adec a => (7, a, 0, 0, 0)
  | .acopy a b => (8, a, b, 0, 0)
  | .aload a b => (9, a, b, 0, 0)
  | .astore a b => (10, a, b, 0, 0)
  | .ajz a b => (11, a, b, 0, 0)
  | .ajeq a b c => (12, a, b, c, 0)
  | .ajlt a b c => (13, a, b, c, 0)
  | .a2n a b => (14, a, b, 0, 0)
  | .n2a a b => (15, a, b, 0, 0)
  | .nconst a b => (16, a, b, 0, 0)
  | .ncopy a b => (17, a, b, 0, 0)
  | .nload a b => (18, a, b, 0, 0)
  | .nstore a b => (19, a, b, 0, 0)
  | .add a b c => (20, a, b, c, 0)
  | .sub a b c => (21, a, b, c, 0)
  | .mul a b c => (22, a, b, c, 0)
  | .div a b c => (23, a, b, c, 0)
  | .mod a b c => (24, a, b, c, 0)
  | .njz a b => (25, a, b, 0, 0)
  | .njlt a b c => (26, a, b, c, 0)
  | .flip a => (27, a, 0, 0, 0)
  | .neighbor a b c e => (28, a, b, c, e)
  | .pinq a b => (29, a, b, 0, 0)
  | .ext a b => (30, a, b, 0, 0)
  | .jmp a => (31, a, 0, 0, 0)
  | .halt true => (32, 0, 0, 0, 0)
  | .halt false => (33, 0, 0, 0, 0)

theorem ofCode_enc (i : Instr) : Instr.ofCode (enc i) = i := by
  cases i <;> try rfl
  rename_i b; cases b <;> rfl

theorem decode_map_enc (P : Program) : decodeProgram (P.map enc) = P := by
  simp [decodeProgram, List.map_map, Function.comp_def, ofCode_enc]

abbrev mP0 : ℕ := blk bMain 0
abbrev mTWO : ℕ := blk bMain 2
abbrev mCODE : ℕ := blk bMain 3
abbrev mSTOP : ℕ := blk bMain 4
abbrev mPU : ℕ := blk bMain 5
abbrev mLU : ℕ := blk bMain 0
abbrev mAI : ℕ := blk bMain 0
abbrev mAZ : ℕ := blk bMain 1

def scanBody : Stmt :=
  .nbr mLU 0 mAI
    (.seq (.ins (.pinq mPU mLU))
      (.seq (.ite (.njz mPU) .skip
          (.ite (.njlt mPU mTWO) (.seq (.ins (.nconst mCODE 1)) (.ins (.nconst mSTOP 1))) .skip))
        (.ins (.ainc mAI))))
    (.ins (.nconst mSTOP 1))

def scanLoop : Stmt := .loop (.njz mSTOP) scanBody

def checkStmt : Stmt :=
  .seq (.ins (.nconst mTWO 2))
    (.seq (.ins (.pinq mP0 0))
      (.ite (.njz mP0) (.ins (.nconst mCODE 1))
        (.ite (.njlt mP0 mTWO) (.ins (.nconst mCODE 2))
          (.seq (.ins (.nconst mCODE 0))
            (.seq (.ins (.nconst mSTOP 0)) (.seq (.ins (.azero mAI)) scanLoop))))))

def rootPart (root : Stmt) : Stmt :=
  .seq (.ins (.azero mAZ)) (.seq (.ins (.lstore mAZ 0)) (.seq root (.ins (.ncopy rOUT (blk bRoot 1)))))

def finStmt (root : Stmt) : Stmt :=
  .ite (.njz mCODE) (rootPart root) (.ins (.sub rOUT mTWO mCODE))

def restStmt (init root : Stmt) : Stmt := .seq init (.seq checkStmt (finStmt root))

def topStmt (init root : Stmt) (Δ a b : ℕ) : Stmt :=
  .seq (.ins (.nconst rD Δ)) (.seq (.ins (.nconst rA a)) (.seq (.ins (.nconst rB b))
    (restStmt init root)))

def topCode (init root : Stmt) (x : ℕ × ℕ × ℕ) : List InstrCode :=
  (mkProg (topStmt init root x.1 x.2.1 x.2.2) rOUT).map enc

def topTail (init root : Stmt) : List InstrCode :=
  ((restStmt init root).compile 3 ++
    [Instr.njz rOUT ((restStmt init root).size + 3 + 2), Instr.halt true, Instr.halt false]).map enc

theorem topCode_eq (init root : Stmt) (x : ℕ × ℕ × ℕ) :
    topCode init root x = (16, rD, x.1, 0, 0) :: (16, rA, x.2.1, 0, 0) :: (16, rB, x.2.2, 0, 0) ::
      topTail init root := by
  simp only [topCode, topTail, mkProg, topStmt, Stmt.compile, Stmt.size]
  simp [enc]
  ring_nf

theorem topCode_computable (init root : Stmt) : Computable (topCode init root) := by
  have h : topCode init root = fun x => (16, rD, x.1, 0, 0) :: (16, rA, x.2.1, 0, 0) ::
      (16, rB, x.2.2, 0, 0) :: topTail init root := funext (topCode_eq init root)
  rw [h]
  apply Primrec.to_comp
  have c5 : ∀ (k a : ℕ), Primrec (fun x : ℕ × ℕ × ℕ => ((k, a, 0, 0, 0) : InstrCode)) := by
    intro k a; exact Primrec.const _
  have e1 : Primrec (fun x : ℕ × ℕ × ℕ => ((16, rD, x.1, 0, 0) : InstrCode)) :=
    Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
      (Primrec.pair Primrec.fst (Primrec.const _)))
  have e2 : Primrec (fun x : ℕ × ℕ × ℕ => ((16, rA, x.2.1, 0, 0) : InstrCode)) :=
    Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const _)))
  have e3 : Primrec (fun x : ℕ × ℕ × ℕ => ((16, rB, x.2.2, 0, 0) : InstrCode)) :=
    Primrec.pair (Primrec.const _) (Primrec.pair (Primrec.const _)
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const _)))
  exact Primrec.list_cons.comp e1 (Primrec.list_cons.comp e2
    (Primrec.list_cons.comp e3 (Primrec.const _)))

section Det
variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem top_sz_le (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem top_sz_le_of_le {n m : ℕ} (h : n ≤ m) : Nat.size n ≤ Nat.size m := Nat.size_le_size h

theorem RegFrame_refl (bs g : List ℕ) (c : Config) : RegFrame bs g c c :=
  ⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

theorem RegFrame_trans {bs g : List ℕ} {c₁ c₂ c₃ : Config} (h1 : RegFrame bs g c₁ c₂)
    (h2 : RegFrame bs g c₂ c₃) : RegFrame bs g c₁ c₃ :=
  ⟨fun i hi hg => (h2.1 i hi hg).trans (h1.1 i hi hg),
    fun i hi => ⟨(h2.2.1 i hi).1.trans (h1.2.1 i hi).1, (h2.2.1 i hi).2.trans (h1.2.1 i hi).2⟩,
    h2.2.2.trans h1.2.2⟩

theorem MemEq_refl (c : Config) : MemEq c c := ⟨rfl, rfl, rfl⟩

theorem MemEq_trans {c₁ c₂ c₃ : Config} (h1 : MemEq c₁ c₂) (h2 : MemEq c₂ c₃) : MemEq c₁ c₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

def Loc (c c' : Config) : Prop := RegFrame [bMain] [] c c' ∧ MemEq c c'

theorem Loc_trans {c₁ c₂ c₃ : Config} (h1 : Loc c₁ c₂) (h2 : Loc c₂ c₃) : Loc c₁ c₃ :=
  ⟨RegFrame_trans h1.1 h2.1, MemEq_trans h1.2 h2.2⟩

theorem Loc.trans {c₁ c₂ c₃ : Config} (h1 : Loc c₁ c₂) (h2 : Loc c₂ c₃) : Loc c₁ c₃ :=
  Loc_trans h1 h2

theorem Loc_charge (c : Config) (w b : ℕ) : Loc c (c.charge w b) :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem Loc_setN (c : Config) (k v : ℕ) (hk : k < 100) (pc w b : ℕ) :
    Loc c ({ c with N := Function.update c.N (blk bMain k) v, pc := pc }.charge w b) := by
  refine ⟨⟨fun i hi _ => ?_, fun _ _ => ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  simp only [Config.charge, Function.update_apply]
  rw [if_neg]
  intro h; subst h; simp [blk, bMain] at hi; omega

theorem Loc_setA (c : Config) (k v : ℕ) (hk : k < 100) (pc w b : ℕ) :
    Loc c ({ c with A := Function.update c.A (blk bMain k) v, pc := pc }.charge w b) := by
  refine ⟨⟨fun i _ _ => rfl, fun i hi => ⟨rfl, ?_⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  simp only [Config.charge, Function.update_apply]
  rw [if_neg]
  intro h; subst h; simp [blk, bMain] at hi; omega

theorem Loc_setL (c : Config) (k v q : ℕ) (hk : k < 100) (w b : ℕ) :
    Loc c ({ c with L := Function.update c.L (blk bMain k) v, query := q }.charge w b) := by
  refine ⟨⟨fun i _ _ => rfl, fun i hi => ⟨?_, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  simp only [Config.charge, Function.update_apply]
  rw [if_neg]
  intro h; subst h; simp [blk, bMain] at hi; omega

theorem Loc_nconst (ω : ℕ → Bool) (c : Config) (k v : ℕ) (hk : k < 100) :
    Loc c (exec O ω ξ c (.nconst (blk bMain k) v)) := Loc_setN c k v hk _ _ _

theorem Loc_pinq (ω : ℕ → Bool) (c : Config) (k x : ℕ) (hk : k < 100) :
    Loc c (exec O ω ξ c (.pinq (blk bMain k) x)) := by
  refine ⟨⟨fun i hi _ => ?_, fun _ _ => ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  simp only [exec, Config.charge, Config.next, Function.update_apply]
  rw [if_neg]
  intro h; subst h; simp [blk, bMain] at hi; omega

theorem Loc_azero (ω : ℕ → Bool) (c : Config) (k : ℕ) (hk : k < 100) :
    Loc c (exec O ω ξ c (.azero (blk bMain k))) := Loc_setA c k 0 hk _ _ _

theorem Loc_ainc (ω : ℕ → Bool) (c : Config) (k : ℕ) (hk : k < 100) :
    Loc c (exec O ω ξ c (.ainc (blk bMain k))) := Loc_setA c k _ hk _ _ _

theorem Loc_after (C : Cond) (c : Config) : Loc c (C.after c) := Loc_charge c _ _

theorem Loc_jmpC (c : Config) : Loc c (jmpC c) := Loc_charge c _ _

theorem Loc_nbrSome (k x i u : ℕ) (hk : k < 100) (c : Config) :
    Loc c (nbrSome (blk bMain k) x i u c) := Loc_setL c k u _ hk _ _

theorem Loc_nbrNone (x i : ℕ) (c : Config) : Loc c (nbrNone x i c) :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

end Det

section Check

theorem top_nbr (I : LocalInstance) (v : I.vertices) (i : ℕ) :
    I.oracle.neighbor v.val i = ((I.adj v)[i]?).map Subtype.val := by
  simp [LocalInstance.oracle, v.2]

theorem top_pin (I : LocalInstance) (u : I.vertices) :
    I.oracle.pin u.val = LocalInstance.pinCode (I.pin u) := by
  simp [LocalInstance.oracle, u.2]

theorem top_sz2 : Nat.size 2 = 2 := by decide
theorem top_sz1 : Nat.size 1 = 1 := by decide

theorem top_scan (I : LocalInstance) (v : I.vertices) (lb : ℕ)
    (hlb : ∀ u ∈ I.adj v, Nat.size u.val ≤ lb) (hv : Nat.size v.val ≤ lb) :
    ∀ m (c : Config) (i : ℕ), i + m = (I.adj v).length → c.L 0 = v.val → c.N mTWO = 2 →
      c.N mSTOP = 0 → c.N mCODE = 0 → c.A mAI = i →
      ∃ c', DExec I.oracle noExt scanLoop c c' ∧ Loc c c' ∧ c'.N mTWO = 2 ∧
        c'.N mCODE = (if ((I.adj v).drop i).any (fun u => decide (I.pin u = .occupied))
          then 1 else 0) ∧
        c'.word ≤ c.word + 30 * (m + 1) ∧ c'.bit ≤ c.bit + (30 + 3 * lb + 2 * (i + m)) * (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro c i hi hL hT hS hC hA
    have hnone : I.oracle.neighbor (((Cond.njz mSTOP).after c).L 0)
        (((Cond.njz mSTOP).after c).A mAI) = none := by
      have e1 : ((Cond.njz mSTOP).after c).L 0 = v.val := hL
      have e2 : ((Cond.njz mSTOP).after c).A mAI = i := hA
      rw [e1, e2, top_nbr]
      simp [← hi]
    set ca := (Cond.njz mSTOP).after c with hca
    set c1 := exec I.oracle (fun _ => false) noExt (nbrNone 0 mAI ca) (.nconst mSTOP 1) with hc1
    have hbody : DExec I.oracle noExt scanBody ca c1 :=
      DExec.nbrN _ _ _ _ _ _ _ hnone (DExec.ins _ _ (by intro d; simp))
    have hS1 : (jmpC c1).N mSTOP = 1 := by simp [hc1, jmpC, Config.charge, exec, Config.next]
    refine ⟨_, DExec.loopT _ _ _ _ _ (by simp [Cond.holds, hS]) hbody
      (DExec.loopF _ _ _ (by simp [Cond.holds, hS1])), ?_, ?_, ?_, ?_, ?_⟩
    · exact Loc_trans (Loc_after _ _) (Loc_trans (Loc_trans (Loc_nbrNone _ _ _)
        (Loc_nconst _ _ _ _ (by norm_num))) (Loc_trans (Loc_jmpC _)
          (Loc_trans (Loc_after _ _) (Loc_jmpC _))))
    · simp [hc1, hca, jmpC, Config.charge, exec, Config.next, Cond.after, nbrNone, hT]
    · have hd : (I.adj v).drop i = [] := List.drop_eq_nil_of_le (by omega)
      simp [hc1, hca, jmpC, Config.charge, exec, Config.next, Cond.after, nbrNone, hC, hd]
    · simp [hc1, hca, jmpC, Config.charge, exec, Config.next, Cond.after, nbrNone, Cond.cw, hS]
    · simp [hc1, hca, jmpC, Config.charge, exec, Config.next, Cond.after, nbrNone, Cond.cb, hS, hL, hA]
      have h1 : sz (c.A (100 * bMain)) ≤ i := by
        have : c.A (100 * bMain) = i := hA
        rw [this]; exact top_sz_le i
      have h2 : sz v.val ≤ lb := hv
      omega
  | succ m ih =>
    intro c i hi hL hT hS hC hA
    have hlt : i < (I.adj v).length := by omega
    set u := (I.adj v)[i] with hu
    set ca := (Cond.njz mSTOP).after c with hca
    have hsome : I.oracle.neighbor (ca.L 0) (ca.A mAI) = some u.val := by
      have e1 : ca.L 0 = v.val := hL
      have e2 : ca.A mAI = i := hA
      rw [e1, e2, top_nbr]; simp [hlt, hu]
    have hub : Nat.size u.val ≤ lb := hlb u (List.getElem_mem hlt)
    have hdrop : (I.adj v).drop i = u :: (I.adj v).drop (i + 1) := by
      rw [hu]; exact List.drop_eq_getElem_cons hlt
    set cb := nbrSome mLU 0 mAI u.val ca with hcb
    set cc := exec I.oracle (fun _ => false) noExt cb (.pinq mPU mLU) with hcc
    have hpq : DExec I.oracle noExt (.ins (.pinq mPU mLU)) cb cc := DExec.ins _ _ (by intro d; simp)
    have hpc : cc.N mPU = LocalInstance.pinCode (I.pin u) := by
      simp [hcc, hcb, exec, Config.next, Config.charge, nbrSome, top_pin]
    have hA' : c.A (100 * bMain) = i := hA
    have hsA : sz (c.A (100 * bMain)) ≤ i := by
      have : c.A (100 * bMain) = i := hA
      rw [this]; exact top_sz_le i
    have hsv : sz v.val ≤ lb := hv
    have hsu : sz u.val ≤ lb := hub
    have hpc2 : ∀ p : Pin, sz (LocalInstance.pinCode p) ≤ 2 := by
      intro p; cases p <;> decide
    rcases hp : I.pin u with _ | _ | _
    ·
      set cd := (Cond.njz mPU).after cc with hcd
      set ce := exec I.oracle (fun _ => false) noExt cd (.ainc mAI) with hce
      have hs : DExec I.oracle noExt (.seq (.ins (.pinq mPU mLU))
          (.seq (.ite (.njz mPU) .skip
            (.ite (.njlt mPU mTWO) (.seq (.ins (.nconst mCODE 1)) (.ins (.nconst mSTOP 1))) .skip))
          (.ins (.ainc mAI)))) cb ce :=
        DExec.seq _ _ _ _ _ hpq (DExec.seq _ _ _ _ _
          (DExec.iteT _ _ _ _ _ (by simp [Cond.holds, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1])
            (DExec.skip _)) (DExec.ins _ _ (by intro d; simp)))
      have hbody : DExec I.oracle noExt scanBody ca (jmpC ce) :=
        DExec.nbrS _ _ _ _ _ _ _ _ hsome hs
      obtain ⟨c'', hD, hLoc, hT', hC', hw, hb⟩ := ih (jmpC (jmpC ce)) (i + 1) (by omega)
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hL])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hT])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hS])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hC])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hA'])
      refine ⟨c'', DExec.loopT _ _ _ _ _ (by simp [Cond.holds, hS]) hbody hD, ?_, hT', ?_, ?_, ?_⟩
      · exact ((((((Loc_after _ _).trans (Loc_nbrSome 0 _ _ _ (by norm_num) _)).trans
          (Loc_pinq _ _ 5 _ (by norm_num))).trans (Loc_after _ _)).trans
          (Loc_ainc _ _ 0 (by norm_num))).trans ((Loc_jmpC _).trans (Loc_jmpC _))).trans hLoc
      · rw [hC', hdrop]; simp [hp]
      · have : (jmpC (jmpC ce)).word ≤ c.word + 30 := by
          simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after, nbrSome,
            Cond.cw, hca, hS, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1]
        omega
      · have : (jmpC (jmpC ce)).bit ≤ c.bit + (30 + 3 * lb + 2 * (i + (m + 1))) := by
          simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after, nbrSome,
            Cond.cb, hca, hS, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1, hL, hT]
          omega
        have e : i + 1 + m = i + (m + 1) := by omega
        rw [e] at hb
        have e2 : (30 + 3 * lb + 2 * (i + (m + 1))) * (m + 1 + 1) =
            (30 + 3 * lb + 2 * (i + (m + 1))) * (m + 1) + (30 + 3 * lb + 2 * (i + (m + 1))) := by ring
        rw [e2]; omega
    ·
      set cd := (Cond.njz mPU).after cc with hcd
      set cf := exec I.oracle (fun _ => false) noExt
        (exec I.oracle (fun _ => false) noExt ((Cond.njlt mPU mTWO).after cd) (.nconst mCODE 1))
        (.nconst mSTOP 1) with hcf
      set ce := exec I.oracle (fun _ => false) noExt (jmpC cf) (.ainc mAI) with hce
      have hTcc : cc.N mTWO = 2 := by
        simp [hcc, hcb, exec, Config.next, Config.charge, nbrSome, hca, Cond.after, hT]
      have hs : DExec I.oracle noExt (.seq (.ins (.pinq mPU mLU))
          (.seq (.ite (.njz mPU) .skip
            (.ite (.njlt mPU mTWO) (.seq (.ins (.nconst mCODE 1)) (.ins (.nconst mSTOP 1))) .skip))
          (.ins (.ainc mAI)))) cb ce :=
        DExec.seq _ _ _ _ _ hpq (DExec.seq _ _ _ _ _
          (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1])
            (DExec.iteT _ _ _ _ _ (by
                simp [Cond.holds, hcd, Cond.after, Config.charge, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1,
                  hTcc])
              (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d; simp))
                (DExec.ins _ _ (by intro d; simp)))))
          (DExec.ins _ _ (by intro d; simp)))
      have hbody : DExec I.oracle noExt scanBody ca (jmpC ce) :=
        DExec.nbrS _ _ _ _ _ _ _ _ hsome hs
      have hS1 : (jmpC (jmpC ce)).N mSTOP = 1 := by
        simp [hce, hcf, jmpC, Config.charge, exec, Config.next]
      refine ⟨_, DExec.loopT _ _ _ _ _ (by simp [Cond.holds, hS]) hbody
        (DExec.loopF _ _ _ (by simp [Cond.holds, hS1])), ?_, ?_, ?_, ?_, ?_⟩
      · exact ((((((((Loc_after _ _).trans (Loc_nbrSome 0 _ _ _ (by norm_num) _)).trans
          (Loc_pinq _ _ 5 _ (by norm_num))).trans (Loc_after _ _)).trans (Loc_after _ _)).trans
          ((Loc_nconst _ _ 3 _ (by norm_num)).trans (Loc_nconst _ _ 4 _ (by norm_num)))).trans
          (Loc_jmpC _)).trans (Loc_ainc _ _ 0 (by norm_num))).trans
          ((Loc_jmpC _).trans ((Loc_jmpC _).trans ((Loc_after _ _).trans (Loc_jmpC _))))
      · simp [hce, hcf, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
          nbrSome, hca, hT]
      · rw [hdrop]; simp [hp, hce, hcf, jmpC, Config.charge, exec, Config.next, Cond.after]
      · simp [hce, hcf, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after, nbrSome,
          Cond.cw, hca, hS, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1, hTcc, hT]
        omega
      · simp [hce, hcf, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after, nbrSome,
          Cond.cb, hca, hS, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1, hL, hTcc, hT]
        have e2 : (30 + 3 * lb + 2 * (i + (m + 1))) * (m + 1 + 1) =
            (30 + 3 * lb + 2 * (i + (m + 1))) * (m + 1) + (30 + 3 * lb + 2 * (i + (m + 1))) := by ring
        rw [e2]; omega
    ·
      set cd := (Cond.njz mPU).after cc with hcd
      set ce := exec I.oracle (fun _ => false) noExt (jmpC (jmpC ((Cond.njlt mPU mTWO).after cd)))
        (.ainc mAI) with hce
      have hTcc : cc.N mTWO = 2 := by
        simp [hcc, hcb, exec, Config.next, Config.charge, nbrSome, hca, Cond.after, hT]
      have hs : DExec I.oracle noExt (.seq (.ins (.pinq mPU mLU))
          (.seq (.ite (.njz mPU) .skip
            (.ite (.njlt mPU mTWO) (.seq (.ins (.nconst mCODE 1)) (.ins (.nconst mSTOP 1))) .skip))
          (.ins (.ainc mAI)))) cb ce :=
        DExec.seq _ _ _ _ _ hpq (DExec.seq _ _ _ _ _
          (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1])
            (DExec.iteF _ _ _ _ _ (by
                simp [Cond.holds, hcd, Cond.after, Config.charge, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1,
                  hTcc])
              (DExec.skip _)))
          (DExec.ins _ _ (by intro d; simp)))
      have hbody : DExec I.oracle noExt scanBody ca (jmpC ce) :=
        DExec.nbrS _ _ _ _ _ _ _ _ hsome hs
      obtain ⟨c'', hD, hLoc, hT', hC', hw, hb⟩ := ih (jmpC (jmpC ce)) (i + 1) (by omega)
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hL])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hT])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hS])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hC])
        (by simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after,
              nbrSome, hca, hA'])
      refine ⟨c'', DExec.loopT _ _ _ _ _ (by simp [Cond.holds, hS]) hbody hD, ?_, hT', ?_, ?_, ?_⟩
      · exact ((((((((Loc_after _ _).trans (Loc_nbrSome 0 _ _ _ (by norm_num) _)).trans
          (Loc_pinq _ _ 5 _ (by norm_num))).trans (Loc_after _ _)).trans (Loc_after _ _)).trans
          ((Loc_jmpC _).trans (Loc_jmpC _))).trans
          (Loc_ainc _ _ 0 (by norm_num))).trans ((Loc_jmpC _).trans (Loc_jmpC _))).trans hLoc
      · rw [hC', hdrop]; simp [hp]
      · have : (jmpC (jmpC ce)).word ≤ c.word + 30 := by
          simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after, nbrSome,
            Cond.cw, hca, hS, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1, hTcc, hT]
        omega
      · have : (jmpC (jmpC ce)).bit ≤ c.bit + (30 + 3 * lb + 2 * (i + (m + 1))) := by
          simp [hce, hcd, hcc, hcb, jmpC, Config.charge, exec, Config.next, Cond.after, nbrSome,
            Cond.cb, hca, hS, hpc, hp, LocalInstance.pinCode, top_pin, top_sz2, top_sz1, hL, hTcc, hT]
          omega
        have e : i + 1 + m = i + (m + 1) := by omega
        rw [e] at hb
        have e2 : (30 + 3 * lb + 2 * (i + (m + 1))) * (m + 1 + 1) =
            (30 + 3 * lb + 2 * (i + (m + 1))) * (m + 1) + (30 + 3 * lb + 2 * (i + (m + 1))) := by ring
        rw [e2]; omega

noncomputable def codeI (I : LocalInstance) (v : I.vertices) : ℕ :=
  if I.pin v = .unoccupied then 1 else if I.pin v = .occupied then 2 else
    if (I.adj v).any (fun u => decide (I.pin u = .occupied)) then 1 else 0

theorem top_check (I : LocalInstance) (v : I.vertices) (lb Δ : ℕ)
    (hlb : ∀ u ∈ I.adj v, Nat.size u.val ≤ lb) (hv : Nat.size v.val ≤ lb)
    (hlen : (I.adj v).length ≤ Δ) (c : Config) (hL : c.L 0 = v.val) :
    ∃ c', DExec I.oracle noExt checkStmt c c' ∧ Loc c c' ∧ c'.N mTWO = 2 ∧
      c'.N mCODE = codeI I v ∧ c'.word ≤ c.word + 40 * (Δ + 2) ∧
      c'.bit ≤ c.bit + (40 + 3 * lb + 2 * Δ) * (Δ + 2) := by
  set c1 := exec I.oracle (fun _ => false) noExt c (.nconst mTWO 2) with hc1
  set c2 := exec I.oracle (fun _ => false) noExt c1 (.pinq mP0 0) with hc2
  have h1 : DExec I.oracle noExt (.ins (.nconst mTWO 2)) c c1 := DExec.ins _ _ (by intro d; simp)
  have h2 : DExec I.oracle noExt (.ins (.pinq mP0 0)) c1 c2 := DExec.ins _ _ (by intro d; simp)
  have hpv : c2.N mP0 = LocalInstance.pinCode (I.pin v) := by
    simp [hc2, hc1, exec, Config.next, Config.charge, hL, top_pin]
  have hpv' : c2.N (100 * bMain) = LocalInstance.pinCode (I.pin v) := hpv
  have hT2 : c2.N mTWO = 2 := by simp [hc2, hc1, exec, Config.next, Config.charge]
  have hL2 : c2.L 0 = v.val := by simp [hc2, hc1, exec, Config.next, Config.charge, hL]
  have hLoc2 : Loc c c2 := (Loc_nconst _ _ 2 _ (by norm_num)).trans (Loc_pinq _ _ 0 _ (by norm_num))
  have hw2 : c2.word ≤ c.word + 4 := by
    simp [hc2, hc1, exec, Config.next, Config.charge, top_sz2]
  have hb2 : c2.bit ≤ c.bit + 6 + lb := by
    have hsv : sz v.val ≤ lb := hv
    have hp2 : sz (LocalInstance.pinCode (I.pin v)) ≤ 2 := by cases I.pin v <;> decide
    simp [hc2, hc1, exec, Config.next, Config.charge, top_sz2, hL, top_pin]
    omega
  have hprod : 40 + 3 * lb + 2 * Δ ≤ (40 + 3 * lb + 2 * Δ) * (Δ + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  rcases hp : I.pin v with _ | _ | _
  · refine ⟨_, DExec.seq _ _ _ _ _ h1 (DExec.seq _ _ _ _ _ h2
      (DExec.iteT _ _ _ _ _ (by simp [Cond.holds, hpv, hpv', hp, LocalInstance.pinCode])
        (DExec.ins _ _ (by intro d; simp)))), ?_, ?_, ?_, ?_, ?_⟩
    · exact (hLoc2.trans (Loc_after _ _)).trans (Loc_nconst _ _ 3 _ (by norm_num))
    · simp [exec, Config.next, Config.charge, Cond.after, hT2]
    · simp [exec, Config.next, Config.charge, Cond.after, codeI, hp]
    · simp [exec, Config.next, Config.charge, Cond.after, Cond.cw, hpv, hpv', hp,
        LocalInstance.pinCode, top_sz1]
      omega
    · simp [exec, Config.next, Config.charge, Cond.after, Cond.cb, hpv, hpv', hp,
        LocalInstance.pinCode, top_sz1]
      omega
  · refine ⟨_, DExec.seq _ _ _ _ _ h1 (DExec.seq _ _ _ _ _ h2
      (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, hpv, hpv', hp, LocalInstance.pinCode])
        (DExec.iteT _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, hpv, hpv', hp,
            LocalInstance.pinCode, hT2])
          (DExec.ins _ _ (by intro d; simp))))), ?_, ?_, ?_, ?_, ?_⟩
    · exact (((hLoc2.trans (Loc_after _ _)).trans (Loc_after _ _)).trans
        (Loc_nconst _ _ 3 _ (by norm_num))).trans (Loc_jmpC _)
    · simp [exec, Config.next, Config.charge, Cond.after, hT2, jmpC]
    · simp [exec, Config.next, Config.charge, Cond.after, codeI, hp, jmpC]
    · simp [exec, Config.next, Config.charge, Cond.after, Cond.cw, hpv, hpv', hp,
        LocalInstance.pinCode, top_sz1, top_sz2, jmpC, hT2]
      omega
    · simp [exec, Config.next, Config.charge, Cond.after, Cond.cb, hpv, hpv', hp,
        LocalInstance.pinCode, top_sz1, top_sz2, jmpC, hT2]
      omega
  · set d0 := (Cond.njlt mP0 mTWO).after ((Cond.njz mP0).after c2) with hd0
    set d3 := exec I.oracle (fun _ => false) noExt (exec I.oracle (fun _ => false) noExt
      (exec I.oracle (fun _ => false) noExt d0 (.nconst mCODE 0)) (.nconst mSTOP 0)) (.azero mAI)
      with hd3
    obtain ⟨Y, hY, hLY, hTY, hCY, hwY, hbY⟩ := top_scan I v lb hlb hv (I.adj v).length d3 0
      (by omega)
      (by simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after, hL2])
      (by simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after, hT2])
      (by simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after])
      (by simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after])
      (by simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after])
    refine ⟨_, DExec.seq _ _ _ _ _ h1 (DExec.seq _ _ _ _ _ h2
      (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, hpv, hpv', hp, LocalInstance.pinCode])
        (DExec.iteF _ _ _ _ _ (by simp [Cond.holds, Cond.after, Config.charge, hpv, hpv', hp,
            LocalInstance.pinCode, hT2])
          (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d; simp))
            (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d; simp))
              (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d; simp)) hY)))))), ?_, ?_, ?_, ?_, ?_⟩
    · exact ((((((hLoc2.trans (Loc_after _ _)).trans (Loc_after _ _)).trans
        (Loc_nconst _ _ 3 _ (by norm_num))).trans (Loc_nconst _ _ 4 _ (by norm_num))).trans
        (Loc_azero _ _ 0 (by norm_num))).trans hLY).trans ((Loc_jmpC _).trans (Loc_jmpC _))
    · simp [jmpC, Config.charge, hTY]
    · simp [jmpC, Config.charge, hCY, codeI, hp]
    · have : d3.word ≤ c2.word + 12 := by
        simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after, Cond.cw, hpv, hpv', hp,
          LocalInstance.pinCode, top_sz2, hT2]
      simp [jmpC, Config.charge]
      omega
    · have : d3.bit ≤ c2.bit + 12 := by
        simp [hd3, hd0, exec, Config.next, Config.charge, Cond.after, Cond.cb, hpv, hpv', hp,
          LocalInstance.pinCode, top_sz2, hT2]
      have hm : (30 + 3 * lb + 2 * (0 + (I.adj v).length)) * ((I.adj v).length + 1) ≤
          (40 + 3 * lb + 2 * Δ) * (Δ + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have e : (40 + 3 * lb + 2 * Δ) * (Δ + 2) = (40 + 3 * lb + 2 * Δ) * (Δ + 1) +
          (40 + 3 * lb + 2 * Δ) := by ring
      simp [jmpC, Config.charge]
      omega

end Check

section Comp
variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem top_E_ins_seq (i : Instr) (hi : ∀ d, i ≠ .flip d) (t : Stmt) (n : ℕ)
    (f g : Config → ENNReal) (c : Config) :
    E O ξ (.seq (.ins i) t) n f g c = E O ξ t n f g (exec O (fun _ => false) ξ c i) := by
  rw [E_seq, E_ins _ hi]

theorem top_Ep_ins_seq (i : Instr) (hi : ∀ d, i ≠ .flip d) (t : Stmt) (f : Config → ENNReal)
    (c : Config) : Ep O ξ (.seq (.ins i) t) f c = Ep O ξ t f (exec O (fun _ => false) ξ c i) := by
  rw [Ep_seq, Ep_ins _ hi]

theorem top_word_le_E (S : Stmt) (n : ℕ) (c x : Config) (F : Config → ENNReal)
    (hF : ∀ y, (y.word : ENNReal) ≤ F y) (hx : x.word ≤ c.word) :
    (x.word : ENNReal) ≤ E O ξ S n F (fun y => (y.word : ENNReal)) c :=
  (Nat.cast_le.2 hx).trans ((E_word_ge S n c).trans (E_mono S n hF (fun _ => le_rfl) c))

theorem top_bit_le_E (S : Stmt) (n : ℕ) (c x : Config) (F : Config → ENNReal)
    (hF : ∀ y, (y.bit : ENNReal) ≤ F y) (hx : x.bit ≤ c.bit) :
    (x.bit : ENNReal) ≤ E O ξ S n F (fun y => (y.bit : ENNReal)) c :=
  (Nat.cast_le.2 hx).trans ((E_bit_ge S n c).trans (E_mono S n hF (fun _ => le_rfl) c))

def finC (O : Oracle) (ξ : ℕ → ℕ → Bool) (c : Config) : Config :=
  jmpC (exec O (fun _ => false) ξ ((Cond.njz mCODE).after c) (.sub rOUT mTWO mCODE))

def rootC (O : Oracle) (ξ : ℕ → ℕ → Bool) (c : Config) : Config :=
  exec O (fun _ => false) ξ (exec O (fun _ => false) ξ ((Cond.njz mCODE).after c) (.azero mAZ))
    (.lstore mAZ 0)

def outC (O : Oracle) (ξ : ℕ → ℕ → Bool) (c : Config) : Config :=
  exec O (fun _ => false) ξ c (.ncopy rOUT (blk bRoot 1))

theorem top_fin_det (root : Stmt) (c : Config) (hc : c.N mCODE ≠ 0) (n : ℕ)
    (f g : Config → ENNReal) :
    E O ξ (finStmt root) n f g c = f (finC O ξ c) ∧ Ep O ξ (finStmt root) f c = f (finC O ξ c) := by
  have hh : (Cond.njz mCODE).holds c = false := by simp [Cond.holds, hc]
  constructor
  · rw [finStmt, E_ite, hh]; simp only [Bool.false_eq_true, if_false]
    rw [E_ins _ (by intro d; simp)]; rfl
  · rw [finStmt, Ep_ite, hh]; simp only [Bool.false_eq_true, if_false]
    rw [Ep_ins _ (by intro d; simp)]; rfl

theorem top_fin_root' (root : Stmt) (c : Config) (hc : c.N mCODE = 0) (n : ℕ)
    (f g : Config → ENNReal) :
    E O ξ (finStmt root) n f g c = E O ξ root n (fun c' => f (outC O ξ c')) g (rootC O ξ c) ∧
      Ep O ξ (finStmt root) f c = Ep O ξ root (fun c' => f (outC O ξ c')) (rootC O ξ c) := by
  have hh : (Cond.njz mCODE).holds c = true := by simp [Cond.holds, hc]
  constructor
  · rw [finStmt, E_ite, hh]; simp only [if_true, rootPart]
    rw [top_E_ins_seq _ (by intro d; simp), top_E_ins_seq _ (by intro d; simp), E_seq]
    congr 1; funext c'; rw [E_ins _ (by intro d; simp)]; rfl
  · rw [finStmt, Ep_ite, hh]; simp only [if_true, rootPart]
    rw [top_Ep_ins_seq _ (by intro d; simp), top_Ep_ins_seq _ (by intro d; simp), Ep_seq]
    congr 1; funext c'; rw [Ep_ins _ (by intro d; simp)]; rfl

theorem ParamsOK_of_N {Δ : ℕ} {lam : ℚ} {c c' : Config} (h : ∀ i < 100, c'.N i = c.N i)
    (hp : ParamsOK Δ lam c) : ParamsOK Δ lam c' := by
  unfold ParamsOK at *
  simp only [h _ (by norm_num : rZ < 100), h _ (by norm_num : rONE < 100), h _ (by norm_num : rD < 100),
    h _ (by norm_num : rA < 100), h _ (by norm_num : rB < 100), h _ (by norm_num : rK < 100),
    h _ (by norm_num : rK2 < 100), h _ (by norm_num : rH < 100), h _ (by norm_num : rHm1 < 100),
    h _ (by norm_num : rEN < 100), h _ (by norm_num : rED < 100), h _ (by norm_num : rFS < 100)]
  exact hp

end Comp

section Asm

def topFw (c : Config) : ENNReal := ((c.word + tailW rOUT c : ℕ) : ENNReal)
def topFb (c : Config) : ENNReal := ((c.bit + tailB rOUT c : ℕ) : ENNReal)
def topOut (b : Bool) (c : Config) : ENNReal := if decide (c.N rOUT ≠ 0) = b then 1 else 0

theorem top_cases (I : LocalInstance) (lam : ℝ) (hl : 0 < lam) (hfeas : Feasible I.graph I.pin)
    (v : I.vertices) :
    (codeI I v = 1 ∧ conditionalUnoccupied I.graph lam I.pin v = 1) ∨
    (codeI I v = 2 ∧ conditionalUnoccupied I.graph lam I.pin v = 0) ∨
    (codeI I v = 0 ∧ v ∉ I.pinDeleted ∧ conditionalUnoccupied I.graph lam I.pin v =
      1 / (1 + deletionOdds I.graph lam I.pinDeleted v)) := by
  unfold codeI
  by_cases h1 : I.pin v = .unoccupied
  · left; exact ⟨by simp [h1], cond_unocc_unoccupied I lam hl hfeas v h1⟩
  by_cases h2 : I.pin v = .occupied
  · right; left; exact ⟨by simp [h2], cond_unocc_occupied I lam hl hfeas v h2⟩
  by_cases h3 : (I.adj v).any (fun u => decide (I.pin u = .occupied)) = true
  · left
    refine ⟨by simp only [h1, h2, h3, if_false, if_true], ?_⟩
    obtain ⟨u, hu, hpu⟩ := List.any_eq_true.1 h3
    exact cond_unocc_forced I lam hl hfeas v u ((I.mem_adj v u).1 hu) (of_decide_eq_true hpu)
  · right; right
    have hnd : v ∉ I.pinDeleted := by
      classical
      simp only [LocalInstance.pinDeleted, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (h | h | ⟨u, hu, hadj⟩)
      · exact h1 h
      · exact h2 h
      · apply h3; exact List.any_eq_true.2 ⟨u, (I.mem_adj v u).2 hadj, by simp [hu]⟩
    refine ⟨by simp only [h1, h2, h3, if_false, Bool.false_eq_true], hnd, ?_⟩
    exact cond_unocc_free I lam hl hfeas v hnd

theorem top_hlen (I : LocalInstance) {Δ lb : ℕ} (hO : OracleOK I.oracle Δ lb) (v : I.vertices) :
    (I.adj v).length ≤ Δ := by
  have h := hO.2.1 v.val
  rw [top_nbr] at h
  simpa using h

variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem top_rootC_N (c : Config) : (rootC O ξ c).N = c.N := by
  simp [rootC, exec, Cond.after, Config.charge, Config.next]

theorem top_rootC_Lm (c : Config) : (rootC O ξ c).Lm 0 = c.L 0 := by
  simp [rootC, exec, Cond.after, Config.charge, Config.next]

theorem top_rootC_word (c : Config) (hc : c.N mCODE = 0) : (rootC O ξ c).word = c.word + 3 := by
  simp [rootC, exec, Cond.after, Cond.cw, Config.charge, Config.next, hc]

theorem top_rootC_bit (c : Config) (hc : c.N mCODE = 0) :
    (rootC O ξ c).bit = c.bit + 3 + Nat.size (c.L 0) := by
  simp [rootC, exec, Cond.after, Cond.cb, Config.charge, Config.next, hc]; ring

theorem top_outC_Fw (c : Config) (h : c.N (blk bRoot 1) ≤ 1) :
    topFw (outC O ξ c) ≤ (c.word : ENNReal) + 5 := by
  have hs : Nat.size (c.N (blk bRoot 1)) ≤ 1 := (top_sz_le _).trans h
  simp only [topFw, outC, tailW, exec, Config.charge, Config.next, Function.update_self, sz]
  norm_cast; omega

theorem top_outC_Fb (c : Config) (h : c.N (blk bRoot 1) ≤ 1) :
    topFb (outC O ξ c) ≤ (c.bit : ENNReal) + 5 := by
  have hs : Nat.size (c.N (blk bRoot 1)) ≤ 1 := (top_sz_le _).trans h
  simp only [topFb, outC, tailB, exec, Config.charge, Config.next, Function.update_self, sz]
  norm_cast; omega

theorem top_outC_out (b : Bool) (c : Config) :
    topOut b (outC O ξ c) = if decide (c.N (blk bRoot 1) ≠ 0) = b then 1 else 0 := by
  simp [topOut, outC, exec, Config.charge, Config.next]

theorem top_finC_Fw (c : Config) (hT : c.N mTWO = 2) (hC : c.N mCODE = 1 ∨ c.N mCODE = 2) :
    topFw (finC O ξ c) ≤ (c.word : ENNReal) + 20 := by
  rcases hC with hC | hC <;>
  · simp [topFw, finC, tailW, jmpC, Cond.after, Cond.cw, exec, Config.charge, Config.next, hT, hC,
      top_sz1, top_sz2]
    norm_cast; omega

theorem top_finC_Fb (c : Config) (hT : c.N mTWO = 2) (hC : c.N mCODE = 1 ∨ c.N mCODE = 2) :
    topFb (finC O ξ c) ≤ (c.bit : ENNReal) + 20 := by
  rcases hC with hC | hC <;>
  · simp [topFb, finC, tailB, jmpC, Cond.after, Cond.cb, exec, Config.charge, Config.next, hT, hC,
      top_sz1, top_sz2]
    norm_cast; omega

theorem top_finC_N (c : Config) : (finC O ξ c).N rOUT = c.N mTWO - c.N mCODE := by
  simp [finC, jmpC, Cond.after, exec, Config.charge, Config.next]

end Asm

section Fin

noncomputable def topKr (root : Stmt) (hr : RootSpec root) (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) : ℕ :=
  Classical.choose (hr.2 Δ lam hs)

noncomputable def topKi (init : Stmt) (hi : InitSpec init) (Δ : ℕ) (lam : ℚ) (hs : Standing Δ lam) : ℕ :=
  Classical.choose (hi.2 Δ lam hs)

theorem top_odds_nonneg {Δ : ℕ} {lam : ℚ} (hs : Standing Δ lam) (I : LocalInstance)
    (hI : ValidInput I Δ) (v : I.vertices) (hv : v ∉ I.pinDeleted) :
    0 ≤ deletionOdds I.graph (lam : ℝ) I.pinDeleted v := by
  have h := (odds_bounds Δ lam hs I.graph hI.1 I.pinDeleted v hv).1
  have h0 : (0 : ℝ) ≤ (RloQ Δ lam : ℝ) := by
    have : (0 : ℚ) ≤ RloQ Δ lam := by
      unfold RloQ; have := hs.2.1; positivity
    exact_mod_cast this
  linarith

theorem top_fin_root (root : Stmt) (hr : RootSpec root) {Δ : ℕ} {lam : ℚ} (hs : Standing Δ lam)
    (I : LocalInstance) (hI : ValidInput I Δ) {lb : ℕ} (hO : OracleOK I.oracle Δ lb)
    (v : I.vertices) (c : Config) (hpar : ParamsOK Δ lam c) (hlab : LabOK lb c)
    (hL : c.L 0 = v.val) (hc0 : c.N mCODE = 0) (hnd : v ∉ I.pinDeleted) :
    (∀ n, E I.oracle noExt (finStmt root) n topFw (fun x => (x.word : ENNReal)) c ≤
      (c.word : ENNReal) + ((topKr root hr Δ lam hs + 20 : ℕ) : ENNReal)) ∧
    (∀ n, E I.oracle noExt (finStmt root) n topFb (fun x => (x.bit : ENNReal)) c ≤
      (c.bit : ENNReal) + ((lb + topKr root hr Δ lam hs * (lb + 1) + 20 : ℕ) : ENNReal)) ∧
    Ep I.oracle noExt (finStmt root) (topOut true) c ≤
      ENNReal.ofReal (1 / (1 + deletionOdds I.graph (lam : ℝ) I.pinDeleted v)) ∧
    Ep I.oracle noExt (finStmt root) (topOut false) c ≤
      ENNReal.ofReal (1 - 1 / (1 + deletionOdds I.graph (lam : ℝ) I.pinDeleted v)) := by
  set r := rootC I.oracle noExt c with hrdef
  have hv : r.Lm 0 ∈ I.vertices := by rw [top_rootC_Lm, hL]; exact v.2
  have hvv : (⟨r.Lm 0, hv⟩ : I.vertices) = v := Subtype.ext (by simp [r, top_rootC_Lm, hL])
  have hparr : ParamsOK Δ lam r := ParamsOK_of_N (fun i _ => by rw [top_rootC_N]) hpar
  have hlabr : LabOK lb r :=
    r2_lab_exec hO _ _ _ (r2_lab_exec hO _ _ _ (r2_lab_after _ _ hlab))
  obtain ⟨hAll, hLaw, hCost⟩ := Classical.choose_spec (hr.2 Δ lam hs) I lb r hv hI hO hlabr hparr
    (by rw [hvv]; exact hnd)
  rw [hvv] at hLaw
  set Kr := topKr root hr Δ lam hs
  set R := deletionOdds I.graph (lam : ℝ) I.pinDeleted v with hR
  have hR0 : 0 ≤ R := top_odds_nonneg hs I hI v hnd
  refine ⟨fun n => ?_, fun n => ?_, ?_, ?_⟩
  · rw [(top_fin_root' root c hc0 n _ _).1]
    have hadd := E_add (O := I.oracle) (ξ := noExt) root n (fun x => (x.word : ENNReal))
      (fun _ => (5 : ENNReal)) (fun x => (x.word : ENNReal)) (fun _ => (5 : ENNReal)) r
    simp only [E_const] at hadd
    calc E I.oracle noExt root n (fun c' => topFw (outC I.oracle noExt c')) (fun x => (x.word : ENNReal)) r
        ≤ E I.oracle noExt root n (fun x => (x.word : ENNReal) + 5) (fun x => (x.word : ENNReal) + 5) r :=
          E_mono_all root n r (hAll n) (fun x hx => top_outC_Fw x hx.2) (fun x => le_self_add)
      _ = E I.oracle noExt root n (fun x => (x.word : ENNReal)) (fun x => (x.word : ENNReal)) r + 5 := hadd
      _ ≤ ((r.word + Kr : ℕ) : ENNReal) + 5 := by gcongr; exact (hCost n).1
      _ ≤ (c.word : ENNReal) + ((Kr + 20 : ℕ) : ENNReal) := by
          rw [top_rootC_word c hc0]; norm_cast; omega
  · rw [(top_fin_root' root c hc0 n _ _).1]
    have hadd := E_add (O := I.oracle) (ξ := noExt) root n (fun x => (x.bit : ENNReal))
      (fun _ => (5 : ENNReal)) (fun x => (x.bit : ENNReal)) (fun _ => (5 : ENNReal)) r
    simp only [E_const] at hadd
    have hsz : Nat.size (c.L 0) ≤ lb := hlab.1 0
    calc E I.oracle noExt root n (fun c' => topFb (outC I.oracle noExt c')) (fun x => (x.bit : ENNReal)) r
        ≤ E I.oracle noExt root n (fun x => (x.bit : ENNReal) + 5) (fun x => (x.bit : ENNReal) + 5) r :=
          E_mono_all root n r (hAll n) (fun x hx => top_outC_Fb x hx.2) (fun x => le_self_add)
      _ = E I.oracle noExt root n (fun x => (x.bit : ENNReal)) (fun x => (x.bit : ENNReal)) r + 5 := hadd
      _ ≤ ((r.bit + Kr * (lb + 1) : ℕ) : ENNReal) + 5 := by gcongr; exact (hCost n).2
      _ ≤ (c.bit : ENNReal) + ((lb + Kr * (lb + 1) + 20 : ℕ) : ENNReal) := by
          rw [top_rootC_bit c hc0]; norm_cast; omega
  · rw [(top_fin_root' root c hc0 0 _ 0).2]
    have hIns : Insens bsRoot [blk bRoot 1] 0 (fun c' => topOut true (outC I.oracle noExt c')) := by
      intro c₁ c₂ hA
      simp only [top_outC_out]
      rw [hA.1 (blk bRoot 1) (Or.inr (by simp))]
    refine (hLaw _ hIns).trans (le_of_eq ?_)
    simp [top_outC_out, setN]
  · rw [(top_fin_root' root c hc0 0 _ 0).2]
    have hIns : Insens bsRoot [blk bRoot 1] 0 (fun c' => topOut false (outC I.oracle noExt c')) := by
      intro c₁ c₂ hA
      simp only [top_outC_out]
      rw [hA.1 (blk bRoot 1) (Or.inr (by simp))]
    refine (hLaw _ hIns).trans (le_of_eq ?_)
    have e : R / (1 + R) = 1 - 1 / (1 + R) := by field_simp; ring
    simp [top_outC_out, setN, e]

end Fin

section Fin2

theorem top_fin (root : Stmt) (hr : RootSpec root) {Δ : ℕ} {lam : ℚ} (hs : Standing Δ lam)
    (I : LocalInstance) (hI : ValidInput I Δ) {lb : ℕ} (hO : OracleOK I.oracle Δ lb)
    (v : I.vertices) (c : Config) (hpar : ParamsOK Δ lam c) (hlab : LabOK lb c)
    (hL : c.L 0 = v.val) (hT : c.N mTWO = 2) (hC : c.N mCODE = codeI I v) :
    (∀ n, E I.oracle noExt (finStmt root) n topFw (fun x => (x.word : ENNReal)) c ≤
      (c.word : ENNReal) + ((topKr root hr Δ lam hs + 20 : ℕ) : ENNReal)) ∧
    (∀ n, E I.oracle noExt (finStmt root) n topFb (fun x => (x.bit : ENNReal)) c ≤
      (c.bit : ENNReal) + ((lb + topKr root hr Δ lam hs * (lb + 1) + 20 : ℕ) : ENNReal)) ∧
    0 ≤ conditionalUnoccupied I.graph (lam : ℝ) I.pin v ∧
    conditionalUnoccupied I.graph (lam : ℝ) I.pin v ≤ 1 ∧
    Ep I.oracle noExt (finStmt root) (topOut true) c ≤
      ENNReal.ofReal (conditionalUnoccupied I.graph (lam : ℝ) I.pin v) ∧
    Ep I.oracle noExt (finStmt root) (topOut false) c ≤
      ENNReal.ofReal (1 - conditionalUnoccupied I.graph (lam : ℝ) I.pin v) := by
  have hl : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hs.2.1
  rcases top_cases I (lam : ℝ) hl hI.2 v with ⟨hc, hu⟩ | ⟨hc, hu⟩ | ⟨hc, hnd, hu⟩
  · have hc' : c.N mCODE ≠ 0 := by omega
    have hN : (finC I.oracle noExt c).N rOUT = 1 := by rw [top_finC_N, hT, hC, hc]
    refine ⟨fun n => ?_, fun n => ?_, by rw [hu]; norm_num, by rw [hu], ?_, ?_⟩
    · rw [(top_fin_det root c hc' n _ _).1]
      refine (top_finC_Fw c hT (Or.inl (hC.trans hc))).trans ?_
      gcongr; exact_mod_cast (by omega : 20 ≤ topKr root hr Δ lam hs + 20)
    · rw [(top_fin_det root c hc' n _ _).1]
      refine (top_finC_Fb c hT (Or.inl (hC.trans hc))).trans ?_
      gcongr; exact_mod_cast Nat.le_add_left _ _
    · rw [(top_fin_det root c hc' 0 _ 0).2]; simp [topOut, hN, hu]
    · rw [(top_fin_det root c hc' 0 _ 0).2]; simp [topOut, hN, hu]
  · have hc' : c.N mCODE ≠ 0 := by omega
    have hN : (finC I.oracle noExt c).N rOUT = 0 := by rw [top_finC_N, hT, hC, hc]
    refine ⟨fun n => ?_, fun n => ?_, by rw [hu], by rw [hu]; norm_num, ?_, ?_⟩
    · rw [(top_fin_det root c hc' n _ _).1]
      refine (top_finC_Fw c hT (Or.inr (hC.trans hc))).trans ?_
      gcongr; exact_mod_cast (by omega : 20 ≤ topKr root hr Δ lam hs + 20)
    · rw [(top_fin_det root c hc' n _ _).1]
      refine (top_finC_Fb c hT (Or.inr (hC.trans hc))).trans ?_
      gcongr; exact_mod_cast Nat.le_add_left _ _
    · rw [(top_fin_det root c hc' 0 _ 0).2]; simp [topOut, hN, hu]
    · rw [(top_fin_det root c hc' 0 _ 0).2]; simp [topOut, hN, hu]
  · obtain ⟨h1, h2, h3, h4⟩ := top_fin_root root hr hs I hI hO v c hpar hlab hL (hC.trans hc) hnd
    have hR0 := top_odds_nonneg hs I hI v hnd
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · rw [hu]; positivity
    · rw [hu, div_le_one (by linarith)]; linarith
    · rw [hu]; exact h3
    · rw [hu]; exact h4

theorem top_rest (init root : Stmt) (hi : InitSpec init) (hr : RootSpec root) {Δ : ℕ} {lam : ℚ}
    (hs : Standing Δ lam) (I : LocalInstance) (hI : ValidInput I Δ) {lb : ℕ}
    (hO : OracleOK I.oracle Δ lb) (hlbv : ∀ x ∈ I.vertices, Nat.size x ≤ lb)
    (v : I.vertices) (c : Config) (hD : c.N rD = Δ) (hA : c.N rA = lam.num.toNat)
    (hB : c.N rB = lam.den) (hlab : LabOK lb c) (hL : c.L 0 = v.val) :
    (∀ n, E I.oracle noExt (restStmt init root) n topFw (fun x => (x.word : ENNReal)) c ≤
      (c.word : ENNReal) + ((topKi init hi Δ lam hs + 40 * (Δ + 2) +
        (topKr root hr Δ lam hs + 20) : ℕ) : ENNReal)) ∧
    (∀ n, E I.oracle noExt (restStmt init root) n topFb (fun x => (x.bit : ENNReal)) c ≤
      (c.bit : ENNReal) + ((topKi init hi Δ lam hs + (40 + 3 * lb + 2 * Δ) * (Δ + 2) +
        (lb + topKr root hr Δ lam hs * (lb + 1) + 20) : ℕ) : ENNReal)) ∧
    0 ≤ conditionalUnoccupied I.graph (lam : ℝ) I.pin v ∧
    conditionalUnoccupied I.graph (lam : ℝ) I.pin v ≤ 1 ∧
    Ep I.oracle noExt (restStmt init root) (topOut true) c ≤
      ENNReal.ofReal (conditionalUnoccupied I.graph (lam : ℝ) I.pin v) ∧
    Ep I.oracle noExt (restStmt init root) (topOut false) c ≤
      ENNReal.ofReal (1 - conditionalUnoccupied I.graph (lam : ℝ) I.pin v) := by
  obtain ⟨c1, hd1, hp1, hrf1, -, hco1⟩ := Classical.choose_spec (hi.2 Δ lam hs) I.oracle c hD hA hB
  have hL1 : c1.L 0 = v.val := ((hrf1.2.1 0 (by simp)).1).trans hL
  have hlab1 : LabOK lb c1 := LabOK_DExec hO hd1 hlab
  obtain ⟨c2, hd2, hloc, hT, hC, hw2, hb2⟩ := top_check I v lb Δ
    (fun u _ => hlbv u.val u.2) (hlbv v.val v.2) (top_hlen I hO v) c1 hL1
  have hp2 : ParamsOK Δ lam c2 :=
    ParamsOK_of_N (fun i hi' => hloc.1.1 i (by rw [List.mem_singleton]; show ¬ i / 100 = 12; omega) (by simp)) hp1
  have hlab2 : LabOK lb c2 := LabOK_DExec hO hd2 hlab1
  have hL2 : c2.L 0 = v.val := ((hloc.1.2.1 0 (by simp)).1).trans hL1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := top_fin root hr hs I hI hO v c2 hp2 hlab2 hL2 hT hC
  have hw1 : c1.word ≤ c.word + topKi init hi Δ lam hs := hco1.1
  have hb1 : c1.bit ≤ c.bit + topKi init hi Δ lam hs := hco1.2
  refine ⟨fun n => ?_, fun n => ?_, f3, f4, ?_, ?_⟩
  · rw [restStmt]
    refine (E_dexec_seq hd1 n _ _ (fun x hx _ =>
      top_word_le_E _ n c1 x topFw (fun y => by simp [topFw]) hx)).trans ?_
    refine (E_dexec_seq hd2 n _ _ (fun x hx _ =>
      top_word_le_E _ n c2 x topFw (fun y => by simp [topFw]) hx)).trans ?_
    refine (f1 n).trans ?_
    norm_cast; omega
  · rw [restStmt]
    refine (E_dexec_seq hd1 n _ _ (fun x _ hx =>
      top_bit_le_E _ n c1 x topFb (fun y => by simp [topFb]) hx)).trans ?_
    refine (E_dexec_seq hd2 n _ _ (fun x _ hx =>
      top_bit_le_E _ n c2 x topFb (fun y => by simp [topFb]) hx)).trans ?_
    refine (f2 n).trans ?_
    norm_cast
    generalize (40 + 3 * lb + 2 * Δ) * (Δ + 2) = X at hb2 ⊢
    generalize topKr root hr Δ lam hs * (lb + 1) = Y
    omega
  · rw [restStmt, Ep_dexec_seq hd1, Ep_dexec_seq hd2]; exact f5
  · rw [restStmt, Ep_dexec_seq hd1, Ep_dexec_seq hd2]; exact f6

end Fin2

section Main

theorem top_clog_le (m : ℕ) (hm : 2 ≤ m) : (Nat.clog 2 m : ℝ) ≤ 2 * (1 + Real.log m) := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) one_lt_two (x := m) (by omega)
  set k := Nat.clog 2 m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hr : ((2 : ℝ) ^ k.pred) < m := by exact_mod_cast h
  have hl : (k.pred : ℝ) * Real.log 2 < Real.log m := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) hr
  have h2 := Real.log_two_gt_d9
  have hk : (k : ℝ) ≤ k.pred + 1 := by exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : k ≤ k.pred + 1)
  have hp0 : (0 : ℝ) ≤ k.pred := Nat.cast_nonneg _
  nlinarith

theorem top_polylog (K κ n lb T : ℕ) (hT : T ≤ K * (lb + 1)) (hlb : lb = κ * Nat.clog 2 (n + 2)) :
    (T : ENNReal) ≤ polylogBound ((K * (2 * κ + 1) : ℕ) : NNReal) 1 n := by
  unfold polylogBound
  rw [pow_one]
  have hc := top_clog_le (n + 2) (by omega)
  push_cast at hc
  have hL : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
  have key : (T : ℝ) ≤ ((K * (2 * κ + 1) : ℕ) : ℝ) * (1 + Real.log ((n : ℝ) + 2)) := by
    have h0 : (T : ℝ) ≤ K * (lb + 1) := by exact_mod_cast hT
    subst hlb
    push_cast at h0 ⊢
    have h1 : (κ : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤ κ * (2 * (1 + Real.log ((n : ℝ) + 2))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have h2 : (κ : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ (2 * κ + 1) * (1 + Real.log ((n : ℝ) + 2)) := by
      nlinarith [(κ.cast_nonneg : (0:ℝ) ≤ κ)]
    have h3 := mul_le_mul_of_nonneg_left h2 (K.cast_nonneg : (0:ℝ) ≤ K)
    calc (T : ℝ) ≤ K * (κ * (Nat.clog 2 (n + 2) : ℝ) + 1) := h0
      _ ≤ K * ((2 * κ + 1) * (1 + Real.log ((n : ℝ) + 2))) := h3
      _ = K * (2 * κ + 1) * (1 + Real.log ((n : ℝ) + 2)) := by ring
  calc (T : ENNReal) = ENNReal.ofReal (T : ℝ) := (ENNReal.ofReal_natCast T).symm
    _ ≤ ENNReal.ofReal (((K * (2 * κ + 1) : ℕ) : ℝ) * (1 + Real.log ((n : ℝ) + 2))) :=
        ENNReal.ofReal_le_ofReal key
    _ = (((K * (2 * κ + 1) : ℕ) : NNReal) : ENNReal) * ENNReal.ofReal (1 + Real.log ((n : ℝ) + 2)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; simp

theorem top_hsum (x : Config) : topOut true x + topOut false x = 1 := by
  unfold topOut; by_cases h : x.N rOUT = 0 <;> simp [h]

theorem main_of_specs (init root : Stmt) (hi : InitSpec init) (hr : RootSpec root) :
    ∃ code : ℕ × ℕ × ℕ → List InstrCode, Computable code ∧
      ∀ (Delta : ℕ) (lam : ℚ), Standing Delta lam →
        let P := decodeProgram (code (Delta, lam.num.toNat, lam.den))
        ∃ Cw : NNReal, ∀ κ : ℕ, ∃ (Cb : NNReal) (e : ℕ),
          ∀ (I : LocalInstance), ValidInput I Delta → I.LabelsBounded κ → ∀ v : I.vertices,
            ExactUnoccupiedBit P I lam v ∧
            Measurable (fun ω => wordWork P I.oracle ω noExt (queryConfig v)) ∧
            Measurable (fun ω => bitWork P I.oracle ω noExt (queryConfig v)) ∧
            ∫⁻ ω, wordWork P I.oracle ω noExt (queryConfig v) ∂fairMeasure ≤ Cw ∧
            ∫⁻ ω, bitWork P I.oracle ω noExt (queryConfig v) ∂fairMeasure ≤
              polylogBound Cb e I.n := by
  refine ⟨topCode init root, topCode_computable init root, ?_⟩
  intro Δ lam hs
  simp only [topCode, decode_map_enc]
  set a := lam.num.toNat with ha
  set b := lam.den with hb
  set Ki := topKi init hi Δ lam hs with hKi
  set Kr := topKr root hr Δ lam hs with hKr
  set Kp := (1 + Nat.size Δ) + (1 + Nat.size a) + (1 + Nat.size b) with hKp
  refine ⟨((Kp + (Ki + 40 * (Δ + 2) + (Kr + 20)) : ℕ) : NNReal), fun κ => ?_⟩
  set KB := Kp + Ki + 40 * (Δ + 2) + 2 * Δ * (Δ + 2) + Kr + 20 + (3 * (Δ + 2) + 1 + Kr) with hKB
  refine ⟨((KB * (2 * κ + 1) : ℕ) : NNReal), 1, fun I hI hLb v => ?_⟩
  set lb := κ * Nat.clog 2 (I.n + 2) with hlbdef
  have hO : OracleOK I.oracle Δ lb := oracleOK_instance I Δ κ hI hLb
  have hlbv : ∀ x ∈ I.vertices, Nat.size x ≤ lb := hLb
  set S := topStmt init root Δ a b with hS
  have hWF : S.WF = true := by
    simp [S, topStmt, restStmt, checkStmt, finStmt, rootPart, scanLoop, scanBody, Stmt.WF,
      instrPlain, hi.1, hr.1]
  set c0 := queryConfig v with hc0
  set ca := exec I.oracle (fun _ => false) noExt (exec I.oracle (fun _ => false) noExt
    (exec I.oracle (fun _ => false) noExt c0 (.nconst rD Δ)) (.nconst rA a)) (.nconst rB b) with hca
  have hE : ∀ n f g, E I.oracle noExt S n f g c0 = E I.oracle noExt (restStmt init root) n f g ca := by
    intro n f g
    rw [hS, topStmt, top_E_ins_seq _ (by intro d; simp), top_E_ins_seq _ (by intro d; simp),
      top_E_ins_seq _ (by intro d; simp)]
  have hEp : ∀ f, Ep I.oracle noExt S f c0 = Ep I.oracle noExt (restStmt init root) f ca := by
    intro f
    rw [hS, topStmt, top_Ep_ins_seq _ (by intro d; simp), top_Ep_ins_seq _ (by intro d; simp),
      top_Ep_ins_seq _ (by intro d; simp)]
  have hD : ca.N rD = Δ := by simp [ca, exec, Config.charge, Config.next, Function.update_apply]
  have hA : ca.N rA = lam.num.toNat := by
    simp [ca, a, exec, Config.charge, Config.next, Function.update_apply]
  have hB : ca.N rB = lam.den := by
    simp [ca, b, exec, Config.charge, Config.next, Function.update_apply]
  have hL : ca.L 0 = v.val := by
    simp [ca, c0, queryConfig, regsOf, exec, Config.charge, Config.next]
  have hlab0 : LabOK lb c0 := by
    refine ⟨fun i => ?_, fun x => ?_⟩
    · rcases i with _ | i
      · simpa [c0, queryConfig, regsOf] using hlbv v.val v.2
      · simp [c0, queryConfig, regsOf]
    · simp [c0, queryConfig]
  have hlab : LabOK lb ca :=
    r2_lab_exec hO _ _ _ (r2_lab_exec hO _ _ _ (r2_lab_exec hO _ _ _ hlab0))
  have hwa : ca.word = Kp := by
    simp [ca, c0, queryConfig, exec, Config.charge, Config.next, Kp]
  have hba : ca.bit = Kp := by
    simp [ca, c0, queryConfig, exec, Config.charge, Config.next, Kp]
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := top_rest init root hi hr hs I hI hO hlbv v ca hD hA hB hlab hL
  have hW : ∫⁻ ω, wordWork (mkProg S rOUT) I.oracle ω noExt c0 ∂fairMeasure ≤
      ((Kp + (Ki + 40 * (Δ + 2) + (Kr + 20)) : ℕ) : ENNReal) := by
    refine (top_wordWork I.oracle noExt S hWF rOUT c0 rfl rfl rfl).trans (iSup_le fun n => ?_)
    rw [hE]
    refine (g1 n).trans (le_of_eq ?_)
    rw [hwa]; norm_cast
  have hterm : Ep I.oracle noExt (restStmt init root) (fun _ => 1) ca = 1 := by
    refine Ep_one_of_cost _ ca _ (ENNReal.natCast_ne_top (Kp + (Ki + 40 * (Δ + 2) + (Kr + 20)))) ?_
    intro n
    refine (E_mono _ n (fun _ => zero_le) (fun _ => le_rfl) ca).trans ((g1 n).trans (le_of_eq ?_))
    rw [hwa]; norm_cast
  have hp1 : Ep I.oracle noExt (restStmt init root) (topOut true) ca =
      ENNReal.ofReal (conditionalUnoccupied I.graph (lam : ℝ) I.pin v) := by
    refine Ep_exact _ ca (topOut true) (topOut false) _ top_hsum hterm (ENNReal.ofReal_le_one.2 g4) g5 ?_
    rw [ENNReal.ofReal_sub _ g3, ENNReal.ofReal_one] at g6; exact g6
  have hp2 : Ep I.oracle noExt (restStmt init root) (topOut false) ca =
      ENNReal.ofReal (1 - conditionalUnoccupied I.graph (lam : ℝ) I.pin v) := by
    have h := Ep_add (O := I.oracle) (ξ := noExt) (restStmt init root) (topOut true) (topOut false) ca
    rw [show (fun x => topOut true x + topOut false x) = fun _ => 1 from funext top_hsum, hterm,
      hp1] at h
    rw [ENNReal.ofReal_sub _ g3, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact h.symm)
  refine ⟨⟨measurableSet_outcome _ _ _ _ _, ?_, ?_, ?_⟩, measurable_wordWork _ _ _ _,
    measurable_bitWork _ _ _ _, ?_, ?_⟩
  · rw [top_outcome I.oracle noExt S hWF rOUT c0 rfl rfl rfl true]
    exact (hEp (topOut true)).trans hp1
  · rw [top_outcome I.oracle noExt S hWF rOUT c0 rfl rfl rfl false]
    exact (hEp (topOut false)).trans hp2
  · exact ae_halts_of_lintegral_lt_top _ _ _ _ (hW.trans_lt (ENNReal.natCast_lt_top _))
  · refine hW.trans (le_of_eq ?_); simp
  · refine (top_bitWork I.oracle noExt S hWF rOUT c0 rfl rfl rfl).trans (iSup_le fun n => ?_)
    rw [hE]
    refine (g2 n).trans ?_
    rw [hba]
    have hT : Kp + (Ki + (40 + 3 * lb + 2 * Δ) * (Δ + 2) + (lb + Kr * (lb + 1) + 20)) ≤
        KB * (lb + 1) := by
      have e1 : Kp + (Ki + (40 + 3 * lb + 2 * Δ) * (Δ + 2) + (lb + Kr * (lb + 1) + 20)) =
          (Kp + Ki + 40 * (Δ + 2) + 2 * Δ * (Δ + 2) + Kr + 20) + (3 * (Δ + 2) + 1 + Kr) * lb := by
        ring
      have e2 : KB * (lb + 1) = (Kp + Ki + 40 * (Δ + 2) + 2 * Δ * (Δ + 2) + Kr + 20) +
          (3 * (Δ + 2) + 1 + Kr) * lb + (Kp + Ki + 40 * (Δ + 2) + 2 * Δ * (Δ + 2) + Kr + 20) * lb +
          (3 * (Δ + 2) + 1 + Kr) := by
        rw [hKB]; ring
      rw [e1, e2]; omega
    have := top_polylog KB κ I.n lb _ hT hlbdef
    refine le_trans (le_of_eq ?_) this
    norm_cast

end Main

end HCLS

end


