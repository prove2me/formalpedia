-- Prove2me | Definitions.hex_3a.hex_19.Def_HCLS_C1a
-- name    : HCLS_C1a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:37:32.21246+00:00
-- url     : https://prove2.me/theorems/3a19d0c5-93c8-5582-8d68-d24c725a0adb
-- title:
--   HCLS library C1a: membership test and integer square root
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): verified machine code for the deletion-membership test over the frame stack and for the integer square root.
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2

section
namespace HCLS
open HardCoreLocalSampling.Local

def mbFlagV : Stmt := .ite (.ljeq 100 101) (.ins (.ncopy 101 14)) .skip
def mbInPre : Stmt := Stmt.seqs
  [.ins (.add 106 103 105), .ins (.add 106 106 14), .ins (.n2a 100 106), .ins (.lload 101 100)]
def mbInner : Stmt := .seq mbInPre (.seq mbFlagV (.ins (.add 105 105 14)))
def mbCurInit : Stmt := Stmt.seqs [.ins (.sub 107 104 14), .ins (.ncopy 105 0)]
def mbCurPos : Stmt := .seq mbFlagV (.seq mbCurInit (.loop (.njlt 105 107) mbInner))
def mbPre : Stmt := Stmt.seqs
  [.ins (.n2a 100 103), .ins (.lload 101 100), .ins (.add 106 103 14), .ins (.n2a 100 106),
   .ins (.nload 104 100)]
def mbPost : Stmt := Stmt.seqs [.ins (.add 103 103 9), .ins (.add 102 102 14)]
def mbFrame : Stmt := .seq mbPre (.seq (.ite (.njz 104) .skip mbCurPos) mbPost)
def mbInit : Stmt := Stmt.seqs [.ins (.ncopy 101 0), .ins (.ncopy 102 0), .ins (.ncopy 103 0)]
def mbScan : Stmt := .loop (.njlt 102 100) mbFrame

def mbFlagP1 : Stmt := .ite (.njlt 108 14) .skip (.ite (.njlt 14 108) .skip (.ins (.ncopy 101 14)))
def mbNbrHit : Stmt := .seq (.ins (.pinq 108 102)) (.seq mbFlagP1 (.ins (.add 111 111 14)))
def mbNbrBody : Stmt := .seq (.ins (.n2a 101 111)) (.nbr 102 100 101 mbNbrHit (.ins (.ncopy 111 110)))
def mbPinPre : Stmt := Stmt.seqs [.ins (.pinq 108 100), .ins (.nconst 109 2)]
def mbFlagP : Stmt := .ite (.njlt 108 109) (.ins (.ncopy 101 14)) .skip
def mbPinMid : Stmt := Stmt.seqs [.ins (.add 110 1 14), .ins (.ncopy 111 0)]
def mbPin : Stmt := .seq mbPinPre (.seq mbFlagP (.seq mbPinMid (.loop (.njlt 111 110) mbNbrBody)))

def membCode : Stmt := .seq mbInit (.seq mbScan mbPin)

theorem membCode_WF : membCode.WF = true := by decide

section Gen
variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem mb_loop (C : Cond) (s : Stmt) (Inv : ℕ → Config → Prop) (Q : Config → Prop)
    (hstep : ∀ n c, Inv n c → C.holds c = true →
      ∃ m < n, ∃ c1, DExec O ξ s (C.after c) c1 ∧ Inv m (jmpC c1))
    (hstop : ∀ n c, Inv n c → C.holds c = false → Q (jmpC (C.after c))) :
    ∀ n c, Inv n c → ∃ c', DExec O ξ (.loop C s) c c' ∧ Q c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc
    cases h : C.holds c with
    | false => exact ⟨_, DExec.loopF C s c h, hstop n c hc h⟩
    | true =>
      obtain ⟨m, hm, c1, hd, hi⟩ := hstep n c hc h
      obtain ⟨c', hd', hq⟩ := ih m hm _ hi
      exact ⟨c', DExec.loopT C s c c1 c' h hd hd', hq⟩

theorem mb_szle {m V : ℕ} (h : m ≤ V) : sz m ≤ sz V := Nat.size_le_size h

theorem mb_sz_self (V : ℕ) : sz V ≤ V := by
  unfold sz; rw [Nat.size_le]; exact Nat.lt_two_pow_self

end Gen

def mbAdj (O : Oracle) (u : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, n + 1 => match O.neighbor u i with
    | none => []
    | some w => w :: mbAdj O u (i + 1) n

theorem mbAdj_eq (O : Oracle) (u : ℕ) : ∀ n i,
    (((List.range' i n).map (O.neighbor u)).takeWhile Option.isSome).filterMap id = mbAdj O u i n := by
  intro n
  induction n with
  | zero => intro i; simp [mbAdj]
  | succ n ih =>
    intro i
    rw [List.range'_succ, List.map_cons, List.takeWhile_cons]
    unfold mbAdj
    cases h : O.neighbor u i with
    | none => simp
    | some w => simp only [Option.isSome_some, if_true, List.filterMap_cons, id]; rw [← ih]; rfl

theorem adjO_eq_mbAdj (O : Oracle) (B u : ℕ) : adjO O B u = mbAdj O u 0 B := by
  unfold adjO; rw [List.range_eq_range', mbAdj_eq]

section Main
variable {O : Oracle}

def mbFr (c0 c : Config) : Prop :=
  (∀ i, i / 100 ≠ 1 → c.N i = c0.N i) ∧ (∀ i, i / 100 ≠ 1 → c.L i = c0.L i) ∧
  (∀ i, i / 100 ≠ 1 → c.A i = c0.A i) ∧ c.result = c0.result ∧ c.Lm = c0.Lm ∧ c.Nm = c0.Nm ∧
  c.Am = c0.Am

theorem mbFr_of {c0 c c' : Config} (h : mbFr c0 c)
    (hN : ∀ i, i / 100 ≠ 1 → c'.N i = c.N i) (hL : ∀ i, i / 100 ≠ 1 → c'.L i = c.L i)
    (hA : ∀ i, i / 100 ≠ 1 → c'.A i = c.A i) (hr : c'.result = c.result) (hLm : c'.Lm = c.Lm)
    (hNm : c'.Nm = c.Nm) (hAm : c'.Am = c.Am) : mbFr c0 c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN i hi, h1 i hi]
  · rw [hL i hi, h2 i hi]
  · rw [hA i hi, h3 i hi]
  · rw [hr, h4]
  · rw [hLm, h5]
  · rw [hNm, h6]
  · rw [hAm, h7]

def mbV (Δ t : ℕ) : ℕ := fsz Δ * (t + 1) + Δ + 4

def mbQ (Δ t : ℕ) : ℕ := 3 + 3 * sz (mbV Δ t)

def mbC (Q lb : ℕ) (c0 c : Config) (k : ℕ) : Prop :=
  c.word ≤ c0.word + Q * k ∧ c.bit ≤ c0.bit + (lb + 1) * Q * k

theorem mbC_tick {Q lb : ℕ} {c0 c c' : Config} {k d : ℕ} (hc : mbC Q lb c0 c k)
    (hw : c'.word ≤ c.word + Q * d) (hb : c'.bit ≤ c.bit + (lb + 1) * Q * d) :
    mbC Q lb c0 c' (k + d) := by
  obtain ⟨h1, h2⟩ := hc
  constructor
  · rw [Nat.mul_add]; omega
  · rw [Nat.mul_add]; omega

theorem mbC_mono {Q lb : ℕ} {c0 c : Config} {k k' : ℕ} (hc : mbC Q lb c0 c k) (h : k ≤ k') :
    mbC Q lb c0 c k' := by
  obtain ⟨h1, h2⟩ := hc
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

theorem mb_bit {Q lb y z m : ℕ} (hQ : 2 ≤ Q) (h : y ≤ z + (m * Q + m * (2 * lb))) :
    y ≤ z + (lb + 1) * Q * m := by
  have : m * (2 * lb) ≤ m * (lb * Q) := Nat.mul_le_mul_left _ (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hQ)
  have e : (lb + 1) * Q * m = m * Q + m * (lb * Q) := by ring
  omega

def mbRun (O : Oracle) (c : Config) (l : List Instr) : Config :=
  l.foldl (fun c i => exec O (fun _ => false) noExt c i) c

theorem mb_dx_list : ∀ (l : List Instr) (c : Config), l ≠ [] → (∀ i ∈ l, ∀ d, i ≠ .flip d) →
    DExec O noExt (Stmt.seqs (l.map .ins)) c (mbRun O c l)
  | [], _, h, _ => absurd rfl h
  | [a], c, _, hl => DExec.ins a c (hl a (by simp))
  | a :: b :: l, c, _, hl => by
    have h1 := DExec.ins (O := O) (ξ := noExt) a c (hl a (by simp))
    have h2 := mb_dx_list (b :: l) (exec O (fun _ => false) noExt c a) (by simp)
      (fun i hi => hl i (by simp at hi ⊢; tauto))
    exact DExec.seq _ _ _ _ _ h1 h2

def mbFlagRes (O : Oracle) (C : Cond) (r : ℕ) (c : Config) : Config :=
  if C.holds c then exec O (fun _ => false) noExt (C.after c) (.ncopy 101 r) else jmpC (C.after c)

theorem mb_dx_flag (C : Cond) (r : ℕ) (c : Config) :
    DExec O noExt (.ite C (.ins (.ncopy 101 r)) .skip) c (mbFlagRes O C r c) := by
  unfold mbFlagRes
  cases h : C.holds c
  · exact DExec.iteF _ _ _ _ _ h (DExec.skip _)
  · exact DExec.iteT _ _ _ _ _ h (DExec.ins _ _ (by intro d hd; cases hd))

theorem mb_flag_facts (C : Cond) (r : ℕ) (c : Config) :
    let c' := mbFlagRes O C r c
    c'.N = (if C.holds c then Function.update c.N 101 (c.N r) else c.N) ∧ c'.L = c.L ∧
      c'.A = c.A ∧ c'.result = c.result ∧ c'.Lm = c.Lm ∧ c'.Nm = c.Nm ∧ c'.Am = c.Am ∧
      c'.word ≤ c.word + C.cw c + (1 + sz (c.N r)) + 1 ∧
      c'.bit ≤ c.bit + C.cb c + (1 + sz (c.N r)) + 1 := by
  unfold mbFlagRes
  cases h : C.holds c <;>
    simp [exec, Config.next, Config.charge, Cond.after, jmpC]

structure MbH (Δ lb : ℕ) (O : Oracle) (c0 : Config) : Prop where
  hD : 3 ≤ Δ
  hO : OracleOK O Δ lb
  hL : LabOK lb c0
  g0 : c0.N 0 = 0
  g14 : c0.N 14 = 1
  g1 : c0.N 1 = Δ
  g9 : c0.N 9 = fsz Δ
  hcur : ∀ j < c0.N 100, frCur Δ c0 j ≤ Δ + 1

def mbLabs (Δ : ℕ) (c0 : Config) (j i : ℕ) : List ℕ :=
  (List.range i).map fun i' => c0.Lm (fb Δ j + 1 + i')

def mbInI (Δ lb : ℕ) (c0 : Config) (j m k0 : ℕ) (n : ℕ) (c : Config) : Prop :=
  ∃ i, n = m - i ∧ i ≤ m ∧ mbFr c0 c ∧ c.N 100 = c0.N 100 ∧ c.L 100 = c0.L 100 ∧
    c.N 102 = j ∧ c.N 103 = fsz Δ * j ∧ c.N 105 = i ∧ c.N 107 = m ∧
    c.N 101 = (if c0.L 100 ∈ ctxOf Δ c0 j ++ c0.Lm (fb Δ j) :: mbLabs Δ c0 j i then 1 else 0) ∧
    mbC (mbQ Δ (c0.N 100)) lb c0 c (k0 + 9 * i)

theorem mb_sz_V {Δ t x : ℕ} (h : x ≤ mbV Δ t) : sz x ≤ sz (mbV Δ t) := mb_szle h

theorem mb_BV {Δ j T : ℕ} (h : j ≤ T) : fsz Δ * j + Δ + 4 ≤ mbV Δ T := by
  unfold mbV
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.mul_le_mul_left (fsz Δ) h
  omega

theorem mb_ite_upd_ne {p : Prop} [Decidable p] {f : ℕ → ℕ} {a v r : ℕ} (h : r ≠ a) :
    (if p then Function.update f a v else f) r = f r := by
  split <;> simp [Function.update_of_ne h]

theorem mb_mem_snoc_if {u x : ℕ} {l : List ℕ} (f : ℕ) (hf : f = if u ∈ l then 1 else 0) :
    (if u = x then 1 else f) = if u ∈ l ++ [x] then 1 else 0 := by
  subst hf; by_cases hx : u = x <;> simp [hx]

theorem mb_inner_step {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {j m k0 : ℕ}
    (hj : j < c0.N 100) (hm : m ≤ Δ) (n : ℕ) (c : Config) (hI : mbInI Δ lb c0 j m k0 n c)
    (hc : (Cond.njlt 105 107).holds c = true) :
    ∃ n' < n, ∃ c1, DExec O noExt mbInner ((Cond.njlt 105 107).after c) c1 ∧
      mbInI Δ lb c0 j m k0 n' (jmpC c1) := by
  obtain ⟨i, rfl, him, hFr, h100, hL100, h102, h103, h105, h107, h101, hC⟩ := hI
  simp only [Cond.holds, h105, h107, decide_eq_true_eq] at hc
  have hfr := hFr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hFr
  have g14 : c.N 14 = 1 := by rw [f1 14 (by norm_num)]; exact H.g14
  set B := fsz Δ * j with hB
  set c2 := mbRun O ((Cond.njlt 105 107).after c)
    [.add 106 103 105, .add 106 106 14, .n2a 100 106, .lload 101 100] with hc2
  have hd2 : DExec O noExt mbInPre ((Cond.njlt 105 107).after c) c2 :=
    mb_dx_list [.add 106 103 105, .add 106 106 14, .n2a 100 106, .lload 101 100] _ (by simp) (by simp)
  set c3 := mbFlagRes O (.ljeq 100 101) 14 c2 with hc3
  set c4 := exec O (fun _ => false) noExt c3 (.add 105 105 14) with hc4
  have hd : DExec O noExt mbInner ((Cond.njlt 105 107).after c) c4 :=
    DExec.seq _ _ _ _ _ hd2 (DExec.seq _ _ _ _ _ (mb_dx_flag _ _ _) (DExec.ins _ _ (by intro d hd; cases hd)))

  have e2N : c2.N = Function.update (Function.update c.N 106 (B + i)) 106 (B + i + 1) := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, Cond.after, h103, h105, g14]
  have e2L : c2.L = Function.update c.L 101 (c.Lm (B + i + 1)) := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, Cond.after, h103, h105, g14]
  have e2A : c2.A = Function.update c.A 100 (B + i + 1) := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, Cond.after, h103, h105, g14]
  have e2m : c2.Lm = c.Lm ∧ c2.Nm = c.Nm ∧ c2.Am = c.Am ∧ c2.result = c.result := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, Cond.after]
  set T := c0.N 100 with hT
  set S := sz (mbV Δ T) with hS
  have hQ : mbQ Δ T = 3 + 3 * S := rfl
  have hBV := mb_BV (Δ := Δ) hj.le
  have s1 := mb_szle (show i ≤ mbV Δ T by omega)
  have s2 := mb_szle (show m ≤ mbV Δ T by omega)
  have s3 := mb_szle (show B ≤ mbV Δ T by omega)
  have s4 := mb_szle (show B + i ≤ mbV Δ T by omega)
  have s5 := mb_szle (show B + i + 1 ≤ mbV Δ T by omega)
  have s6 := mb_szle (show i + 1 ≤ mbV Δ T by omega)
  have l1 : sz (c.Lm (B + i + 1)) ≤ lb := by rw [f5]; exact H.hL.2 _
  have l2 : sz (c.L 100) ≤ lb := by rw [hL100]; exact H.hL.1 _
  have hw2 : c2.word ≤ c.word + 5 * mbQ Δ T := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, Cond.after, Cond.cw, h103, h105, h107, g14]
    omega
  have hb2 : c2.bit ≤ c.bit + 5 * mbQ Δ T + lb := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, Cond.after, Cond.cb, h103, h105, h107, g14]
    omega
  obtain ⟨e3N, e3L, e3A, e3r, e3Lm, e3Nm, e3Am, e3w, e3b⟩ := mb_flag_facts (O := O) (.ljeq 100 101) 14 c2
  rw [← hc3] at e3N e3L e3A e3r e3Lm e3Nm e3Am e3w e3b
  have c2_14 : c2.N 14 = 1 := by rw [e2N]; simp [g14]
  have c3_105 : c3.N 105 = i := by rw [e3N, mb_ite_upd_ne (by norm_num), e2N]; simp [h105]
  have c3_14 : c3.N 14 = 1 := by rw [e3N, mb_ite_upd_ne (by norm_num), c2_14]
  have e4N : c4.N = Function.update c3.N 105 (i + 1) := by
    simp [hc4, exec, Config.next, Config.charge, c3_105, c3_14]
  have e4 : c4.L = c3.L ∧ c4.A = c3.A ∧ c4.Lm = c3.Lm ∧ c4.Nm = c3.Nm ∧ c4.Am = c3.Am ∧
      c4.result = c3.result := by
    simp [hc4, exec, Config.next, Config.charge]
  have hw4 : c4.word = c3.word + (1 + sz i + 1 + sz (i + 1)) := by
    simp [hc4, exec, Config.next, Config.charge, c3_105, c3_14]
  have hb4 : c4.bit = c3.bit + (1 + sz i + 1 + sz (i + 1)) := by
    simp [hc4, exec, Config.next, Config.charge, c3_105, c3_14]
  have sz1 : sz 1 = 1 := Nat.size_one
  have hcw : Cond.cw (.ljeq 100 101) c2 = 1 := rfl
  have hcb : Cond.cb (.ljeq 100 101) c2 = 1 + sz (c2.L 100) + sz (c2.L 101) := rfl
  have c2L100 : c2.L 100 = c.L 100 := by rw [e2L]; simp
  have c2L101 : c2.L 101 = c.Lm (B + i + 1) := by rw [e2L]; simp
  rw [hcw, c2_14] at e3w
  rw [hcb, c2_14, c2L100, c2L101] at e3b

  have eN : ∀ r, (jmpC c4).N r = if r = 105 then i + 1 else c3.N r := by
    intro r; simp only [jmpC, Config.charge, e4N, Function.update_apply]
  refine ⟨m - (i + 1), by omega, c4, hd, i + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_⟩
    · rw [eN, if_neg (by omega), e3N, mb_ite_upd_ne (by omega), e2N,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), f1 r hr]
    · simp only [jmpC, Config.charge]; rw [e4.1, e3L, e2L, Function.update_of_ne (by omega), f2 r hr]
    · simp only [jmpC, Config.charge]; rw [e4.2.1, e3A, e2A, Function.update_of_ne (by omega), f3 r hr]
    · simp only [jmpC, Config.charge]; rw [e4.2.2.2.2.2, e3r, e2m.2.2.2, f4]
    · simp only [jmpC, Config.charge]; rw [e4.2.2.1, e3Lm, e2m.1, f5]
    · simp only [jmpC, Config.charge]; rw [e4.2.2.2.1, e3Nm, e2m.2.1, f6]
    · simp only [jmpC, Config.charge]; rw [e4.2.2.2.2.1, e3Am, e2m.2.2.1, f7]
  · rw [eN, if_neg (by omega), e3N, mb_ite_upd_ne (by omega), e2N,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), h100]
  · simp only [jmpC, Config.charge]; rw [e4.1, e3L, e2L, Function.update_of_ne (by omega), hL100]
  · rw [eN, if_neg (by omega), e3N, mb_ite_upd_ne (by omega), e2N,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), h102]
  · rw [eN, if_neg (by omega), e3N, mb_ite_upd_ne (by omega), e2N,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), h103]
  · rw [eN, if_pos rfl]
  · rw [eN, if_neg (by omega), e3N, mb_ite_upd_ne (by omega), e2N,
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), h107]
  · rw [eN, if_neg (by omega), e3N]
    have hl : mbLabs Δ c0 j (i + 1) = mbLabs Δ c0 j i ++ [c0.Lm (fb Δ j + 1 + i)] := by
      simp [mbLabs, List.range_succ]
    rw [hl, ← List.cons_append, ← List.append_assoc]
    have hx : c0.Lm (fb Δ j + 1 + i) = c.Lm (B + i + 1) := by
      rw [f5, hB]; unfold fb; ring_nf
    rw [hx]
    have hh := mb_mem_snoc_if (u := c0.L 100) (x := c.Lm (B + i + 1))
      (l := ctxOf Δ c0 j ++ c0.Lm (fb Δ j) :: mbLabs Δ c0 j i) (c2.N 101)
      (by rw [e2N, Function.update_of_ne (by omega), Function.update_of_ne (by omega), h101])
    rw [← hh]
    simp only [Cond.holds, c2L100, c2L101, hL100, decide_eq_true_eq]
    split_ifs <;> simp [c2_14]
  · have hb : (jmpC c4).bit ≤ c.bit + (9 * mbQ Δ T + 9 * (2 * lb)) := by
      simp only [jmpC, Config.charge]; rw [hb4]; rw [hQ] at hb2 ⊢; omega
    have hw : (jmpC c4).word ≤ c.word + mbQ Δ T * 9 := by
      simp only [jmpC, Config.charge]; rw [hw4]; rw [hQ] at hw2 ⊢; omega
    have := mbC_tick (d := 9) hC hw (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega) hb)
    simpa [Nat.mul_add, Nat.add_assoc] using this

def mbBase (Δ lb : ℕ) (c0 : Config) (j : ℕ) (l : List ℕ) (k : ℕ) (c : Config) : Prop :=
  mbFr c0 c ∧ c.N 100 = c0.N 100 ∧ c.L 100 = c0.L 100 ∧ c.N 102 = j ∧ c.N 103 = fsz Δ * j ∧
    c.N 101 = (if c0.L 100 ∈ l then 1 else 0) ∧ mbC (mbQ Δ (c0.N 100)) lb c0 c k

theorem mb_inner_loop {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {j m k0 : ℕ}
    (hj : j < c0.N 100) (hm : m ≤ Δ) (c : Config) (hI : mbInI Δ lb c0 j m k0 m c) :
    ∃ c', DExec O noExt (.loop (.njlt 105 107) mbInner) c c' ∧
      mbBase Δ lb c0 j (ctxOf Δ c0 j ++ c0.Lm (fb Δ j) :: mbLabs Δ c0 j m) (k0 + 9 * m + 1) c' := by
  refine mb_loop _ _ (mbInI Δ lb c0 j m k0) _ (fun n c hI hc => mb_inner_step H hj hm n c hI hc) ?_ m c hI
  intro n c hI hc
  obtain ⟨i, rfl, him, hFr, h100, hL100, h102, h103, h105, h107, h101, hC⟩ := hI
  simp only [Cond.holds, h105, h107, decide_eq_false_iff_not, not_lt] at hc
  obtain rfl : i = m := by omega
  have hBV := mb_BV (Δ := Δ) hj.le
  have s1 := mb_szle (show i ≤ mbV Δ (c0.N 100) by omega)
  have hQ : mbQ Δ (c0.N 100) = 3 + 3 * sz (mbV Δ (c0.N 100)) := rfl
  refine ⟨?_, h100, hL100, h102, h103, h101, ?_⟩
  · exact mbFr_of hFr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl
  · have := mbC_tick (d := 1) hC (c' := jmpC ((Cond.njlt 105 107).after c))
      (by simp only [jmpC, Cond.after, Config.charge, Cond.cw, h105, h107]; rw [hQ]; omega)
      (mb_bit (Q := mbQ Δ (c0.N 100)) (by rw [hQ]; omega)
        (by simp only [jmpC, Cond.after, Config.charge, Cond.cb, h105, h107]; rw [hQ]; omega))
    exact mbC_mono this (by omega)

theorem mb_curpos {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {j k : ℕ}
    (hj : j < c0.N 100) (c : Config) (hB : mbBase Δ lb c0 j (ctxOf Δ c0 j) k c)
    (h104 : c.N 104 = frCur Δ c0 j) (hcur0 : frCur Δ c0 j ≠ 0) (h101L : c.L 101 = frV Δ c0 j) :
    ∃ c', DExec O noExt mbCurPos c c' ∧
      mbBase Δ lb c0 j (ctxOf Δ c0 j ++ frCtx Δ c0 j) (k + 5 + 9 * (frCur Δ c0 j - 1)) c' := by
  obtain ⟨hFr, h100, hL100, h102, h103, h101, hC⟩ := hB
  have hcurle := H.hcur j hj
  set cur := frCur Δ c0 j with hcur
  have hfr := hFr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hFr
  have g14 : c.N 14 = 1 := by rw [f1 14 (by norm_num)]; exact H.g14
  have g0 : c.N 0 = 0 := by rw [f1 0 (by norm_num)]; exact H.g0
  have sz1 : sz 1 = 1 := Nat.size_one
  have hQ : mbQ Δ (c0.N 100) = 3 + 3 * sz (mbV Δ (c0.N 100)) := rfl
  have hBV := mb_BV (Δ := Δ) hj.le
  have s1 := mb_szle (show cur ≤ mbV Δ (c0.N 100) by omega)
  have s2 := mb_szle (show cur - 1 ≤ mbV Δ (c0.N 100) by omega)
  have l1 : sz (c.L 100) ≤ lb := by rw [hL100]; exact H.hL.1 _
  have l2 : sz (c.L 101) ≤ lb := by rw [h101L]; exact H.hL.2 _

  set c3 := mbFlagRes O (.ljeq 100 101) 14 c with hc3
  obtain ⟨e3N, e3L, e3A, e3r, e3Lm, e3Nm, e3Am, e3w, e3b⟩ := mb_flag_facts (O := O) (.ljeq 100 101) 14 c
  rw [← hc3] at e3N e3L e3A e3r e3Lm e3Nm e3Am e3w e3b
  have hcw : Cond.cw (.ljeq 100 101) c = 1 := rfl
  have hcb : Cond.cb (.ljeq 100 101) c = 1 + sz (c.L 100) + sz (c.L 101) := rfl
  rw [hcw, g14, sz1] at e3w
  rw [hcb, g14, sz1] at e3b
  have c3_104 : c3.N 104 = cur := by rw [e3N, mb_ite_upd_ne (by norm_num), h104]
  have c3_14 : c3.N 14 = 1 := by rw [e3N, mb_ite_upd_ne (by norm_num), g14]
  have c3_0 : c3.N 0 = 0 := by rw [e3N, mb_ite_upd_ne (by norm_num), g0]

  set c4 := mbRun O c3 [.sub 107 104 14, .ncopy 105 0] with hc4
  have hd4 : DExec O noExt mbCurInit c3 c4 :=
    mb_dx_list [.sub 107 104 14, .ncopy 105 0] _ (by simp) (by simp)
  have e4N : c4.N = Function.update (Function.update c3.N 107 (cur - 1)) 105 0 := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_104, c3_14, c3_0]
  have e4 : c4.L = c3.L ∧ c4.A = c3.A ∧ c4.Lm = c3.Lm ∧ c4.Nm = c3.Nm ∧ c4.Am = c3.Am ∧
      c4.result = c3.result := by
    simp [hc4, mbRun, exec, Config.next, Config.charge]
  have hw4 : c4.word ≤ c3.word + 2 * mbQ Δ (c0.N 100) := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_104, c3_14, c3_0]; rw [hQ]; omega
  have hb4 : c4.bit ≤ c3.bit + 2 * mbQ Δ (c0.N 100) := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_104, c3_14, c3_0]; rw [hQ]; omega
  have hN4 : ∀ r, r ≠ 105 → r ≠ 107 → r ≠ 101 → c4.N r = c.N r := by
    intro r h1 h2 h3
    rw [e4N, Function.update_of_ne h1, Function.update_of_ne h2, e3N, mb_ite_upd_ne h3]
  have hI : mbInI Δ lb c0 j (cur - 1) (k + 4) (cur - 1) c4 := by
    refine ⟨0, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine mbFr_of hfr (fun r hr => hN4 r (by omega) (by omega) (by omega))
        (fun r _ => by rw [e4.1, e3L]) (fun r _ => by rw [e4.2.1, e3A])
        (by rw [e4.2.2.2.2.2, e3r]) (by rw [e4.2.2.1, e3Lm]) (by rw [e4.2.2.2.1, e3Nm])
        (by rw [e4.2.2.2.2.1, e3Am])
    · rw [hN4 100 (by omega) (by omega) (by omega), h100]
    · rw [e4.1, e3L, hL100]
    · rw [hN4 102 (by omega) (by omega) (by omega), h102]
    · rw [hN4 103 (by omega) (by omega) (by omega), h103]
    · rw [e4N]; simp
    · rw [e4N]; simp
    · rw [e4N, Function.update_of_ne (by omega), Function.update_of_ne (by omega), e3N]
      have hh := mb_mem_snoc_if (u := c0.L 100) (x := c0.Lm (fb Δ j)) (l := ctxOf Δ c0 j) (c.N 101) h101
      have h101L' : c.L 101 = c0.Lm (fb Δ j) := h101L
      simp only [mbLabs, List.range_zero, List.map_nil]
      rw [← hh]
      simp only [Cond.holds, hL100, h101L', decide_eq_true_eq]
      split_ifs <;> simp [g14]
    · have h1 := mbC_tick (d := 2) hC (c' := c3) (by rw [hQ]; omega)
        (mb_bit (Q := mbQ Δ (c0.N 100)) (by rw [hQ]; omega) (by rw [hQ]; omega))
      have h2 := mbC_tick (d := 2) h1 (c' := c4) (by omega)
        (mb_bit (Q := mbQ Δ (c0.N 100)) (by rw [hQ]; omega) (by omega))
      simpa using h2
  obtain ⟨c', hd', hB'⟩ := mb_inner_loop H hj (by omega) c4 hI
  refine ⟨c', DExec.seq _ _ _ _ _ (mb_dx_flag _ _ _) (DExec.seq _ _ _ _ _ hd4 hd'), ?_⟩
  have hl : ctxOf Δ c0 j ++ c0.Lm (fb Δ j) :: mbLabs Δ c0 j (cur - 1) = ctxOf Δ c0 j ++ frCtx Δ c0 j := by
    simp only [frCtx, ← hcur, if_neg hcur0, mbLabs, frV]
  rw [hl] at hB'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hB'
  exact ⟨a1, a2, a3, a4, a5, a6, mbC_mono a7 (by omega)⟩

theorem mb_ctxOf_succ (Δ : ℕ) (c0 : Config) (j : ℕ) :
    ctxOf Δ c0 (j + 1) = ctxOf Δ c0 j ++ frCtx Δ c0 j := by
  simp [ctxOf, List.range_succ, List.flatMap_append]

theorem mb_mid {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {j k : ℕ}
    (hj : j < c0.N 100) (c : Config) (hB : mbBase Δ lb c0 j (ctxOf Δ c0 j) k c)
    (h104 : c.N 104 = frCur Δ c0 j) (h101L : c.L 101 = frV Δ c0 j) :
    ∃ c', DExec O noExt (.ite (.njz 104) .skip mbCurPos) c c' ∧
      mbBase Δ lb c0 j (ctxOf Δ c0 j ++ frCtx Δ c0 j) (k + 2 + 5 + 9 * Δ) c' := by
  have hcurle := H.hcur j hj
  have hQ : mbQ Δ (c0.N 100) = 3 + 3 * sz (mbV Δ (c0.N 100)) := rfl
  have hBV := mb_BV (Δ := Δ) hj.le
  have s1 := mb_szle (show frCur Δ c0 j ≤ mbV Δ (c0.N 100) by omega)
  obtain ⟨hFr, h100, hL100, h102, h103, h101, hC⟩ := hB
  have hC1 : mbC (mbQ Δ (c0.N 100)) lb c0 ((Cond.njz 104).after c) (k + 1) :=
    mbC_tick (d := 1) hC (by simp only [Cond.after, Config.charge, Cond.cw, h104]; rw [hQ]; omega)
      (mb_bit (Q := mbQ Δ (c0.N 100)) (by rw [hQ]; omega)
        (by simp only [Cond.after, Config.charge, Cond.cb, h104]; rw [hQ]; omega))
  have hB1 : mbBase Δ lb c0 j (ctxOf Δ c0 j) (k + 1) ((Cond.njz 104).after c) :=
    ⟨mbFr_of hFr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl,
      h100, hL100, h102, h103, h101, hC1⟩
  by_cases hz : frCur Δ c0 j = 0
  · refine ⟨_, DExec.iteT _ _ _ _ _ (by simp [Cond.holds, h104, hz]) (DExec.skip _), ?_⟩
    have hl : ctxOf Δ c0 j ++ frCtx Δ c0 j = ctxOf Δ c0 j := by simp [frCtx, hz]
    rw [hl]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hB1
    exact ⟨a1, a2, a3, a4, a5, a6, mbC_mono a7 (by omega)⟩
  · obtain ⟨c', hd, hB'⟩ := mb_curpos H hj _ hB1 (by simpa [Cond.after, Config.charge] using h104)
      hz (by simpa [Cond.after, Config.charge] using h101L)
    refine ⟨_, DExec.iteF _ _ _ _ _ (by simp [Cond.holds, h104, hz]) hd, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hB'
    refine ⟨mbFr_of a1 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl,
      a2, a3, a4, a5, a6, ?_⟩
    have := mbC_tick (d := 1) a7 (c' := jmpC c') (by simp only [jmpC, Config.charge]; rw [hQ]; omega)
      (mb_bit (Q := mbQ Δ (c0.N 100)) (by rw [hQ]; omega) (by simp only [jmpC, Config.charge]; rw [hQ]; omega))
    exact mbC_mono this (by omega)

theorem mbBase_of {Δ lb : ℕ} {c0 : Config} {j : ℕ} {l : List ℕ} {k k' : ℕ} {c c' : Config}
    (hB : mbBase Δ lb c0 j l k c)
    (hN : ∀ r, (r = 100 ∨ r = 101 ∨ r = 102 ∨ r = 103 ∨ r / 100 ≠ 1) → c'.N r = c.N r)
    (hL : ∀ r, (r = 100 ∨ r / 100 ≠ 1) → c'.L r = c.L r)
    (hA : ∀ r, r / 100 ≠ 1 → c'.A r = c.A r) (hr : c'.result = c.result) (hLm : c'.Lm = c.Lm)
    (hNm : c'.Nm = c.Nm) (hAm : c'.Am = c.Am) (hC : mbC (mbQ Δ (c0.N 100)) lb c0 c' k') :
    mbBase Δ lb c0 j l k' c' := by
  obtain ⟨hFr, h100, hL100, h102, h103, h101, -⟩ := hB
  refine ⟨mbFr_of hFr (fun r hr => hN r (by omega)) (fun r hr => hL r (by omega)) hA hr hLm hNm hAm,
    ?_, ?_, ?_, ?_, ?_, hC⟩
  · rw [hN 100 (by omega), h100]
  · rw [hL 100 (by omega), hL100]
  · rw [hN 102 (by omega), h102]
  · rw [hN 103 (by omega), h103]
  · rw [hN 101 (by omega), h101]

def mbScI (Δ lb : ℕ) (c0 : Config) (n : ℕ) (c : Config) : Prop :=
  ∃ j, n = c0.N 100 - j ∧ j ≤ c0.N 100 ∧
    mbBase Δ lb c0 j (ctxOf Δ c0 j) (3 + j * (20 + 9 * Δ)) c

theorem mb_frame_step {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) (n : ℕ) (c : Config)
    (hI : mbScI Δ lb c0 n c) (hc : (Cond.njlt 102 100).holds c = true) :
    ∃ n' < n, ∃ c1, DExec O noExt mbFrame ((Cond.njlt 102 100).after c) c1 ∧
      mbScI Δ lb c0 n' (jmpC c1) := by
  obtain ⟨j, rfl, hjT, hB⟩ := hI
  have hB0 := hB
  obtain ⟨hFr, h100, hL100, h102, h103, h101, hC⟩ := hB
  simp only [Cond.holds, h102, h100, decide_eq_true_eq] at hc
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hFr
  have g14 : c.N 14 = 1 := by rw [f1 14 (by norm_num)]; exact H.g14
  have g9 : c.N 9 = fsz Δ := by rw [f1 9 (by norm_num)]; exact H.g9
  have sz1 : sz 1 = 1 := Nat.size_one
  set T := c0.N 100 with hT
  have hQ : mbQ Δ T = 3 + 3 * sz (mbV Δ T) := rfl
  have hBV := mb_BV (Δ := Δ) (show j + 1 ≤ T by omega)
  have hcurle := H.hcur j hc
  set B := fsz Δ * j with hBdef
  have hB1 : fsz Δ * (j + 1) = B + fsz Δ := by rw [hBdef]; ring
  have hBV' : B + fsz Δ + Δ + 4 ≤ mbV Δ T := by rw [← hB1]; exact hBV
  have h8 : 1 ≤ fsz Δ := by unfold fsz; omega
  have hjB : j ≤ B := Nat.le_mul_of_pos_left j h8
  have s1 := mb_szle (show B ≤ mbV Δ T by omega)
  have s2 := mb_szle (show B + 1 ≤ mbV Δ T by omega)
  have s3 := mb_szle (show c.Nm (B + 1) ≤ mbV Δ T by
    have : c.Nm (B + 1) = frCur Δ c0 j := by rw [f6]; rfl
    omega)
  have s4 := mb_szle (show B + fsz Δ ≤ mbV Δ T by omega)
  have s5 := mb_szle (show j ≤ mbV Δ T by omega)
  have s6 := mb_szle (show j + 1 ≤ mbV Δ T by omega)
  have s7 := mb_szle (show T ≤ mbV Δ T by
    have h8 : 1 ≤ fsz Δ := by unfold fsz; omega
    have := Nat.le_mul_of_pos_left (T + 1) h8
    unfold mbV; omega)
  have l1 : sz (c.Lm B) ≤ lb := by rw [f5]; exact H.hL.2 _

  set c1 := (Cond.njlt 102 100).after c with hc1
  have hC1 : mbC (mbQ Δ T) lb c0 c1 (3 + j * (20 + 9 * Δ) + 1) :=
    mbC_tick (d := 1) hC (by simp only [hc1, Cond.after, Config.charge, Cond.cw, h102, h100]; rw [hQ]; omega)
      (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega)
        (by simp only [hc1, Cond.after, Config.charge, Cond.cb, h102, h100]; rw [hQ]; omega))

  set c2 := mbRun O c1 [.n2a 100 103, .lload 101 100, .add 106 103 14, .n2a 100 106, .nload 104 100]
    with hc2
  have hd2 : DExec O noExt mbPre c1 c2 :=
    mb_dx_list [.n2a 100 103, .lload 101 100, .add 106 103 14, .n2a 100 106, .nload 104 100] _
      (by simp) (by simp)
  have e2N : c2.N = Function.update (Function.update c.N 106 (B + 1)) 104 (c.Nm (B + 1)) := by
    simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after, h103, g14]
  have e2L : c2.L = Function.update c.L 101 (c.Lm B) := by
    simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after, h103, g14]
  have e2 : c2.A 100 = B + 1 ∧ (∀ r, r / 100 ≠ 1 → c2.A r = c.A r) ∧ c2.Lm = c.Lm ∧ c2.Nm = c.Nm ∧
      c2.Am = c.Am ∧ c2.result = c.result := by
    refine ⟨?_, fun r hr => ?_, ?_⟩
    · simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after, h103, g14]
    · simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after, Function.update_apply]
      omega
    · simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after]
  have hw2 : c2.word ≤ c1.word + 5 * mbQ Δ T := by
    simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after, h103, g14]; rw [hQ]; omega
  have hb2 : c2.bit ≤ c1.bit + 5 * mbQ Δ T + lb := by
    simp [hc2, hc1, mbRun, exec, Config.next, Config.charge, Cond.after, h103, g14]; rw [hQ]; omega
  have hC2 := mbC_tick (d := 5) hC1 (c' := c2) (by omega)
    (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega) (by omega))
  have hBase2 : mbBase Δ lb c0 j (ctxOf Δ c0 j) (3 + j * (20 + 9 * Δ) + 1 + 5) c2 := by
    refine mbBase_of hB0 (fun r hr => ?_) (fun r hr => ?_) e2.2.1 e2.2.2.2.2.2 e2.2.2.1 e2.2.2.2.1
      e2.2.2.2.2.1 hC2
    · rw [e2N, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [e2L, Function.update_of_ne (by omega)]
  obtain ⟨c3, hd3, hB3⟩ := mb_mid H hc c2 hBase2
    (by rw [e2N]; simp; rw [f6]; rfl) (by rw [e2L]; simp; rw [f5]; rfl)
  rw [← mb_ctxOf_succ] at hB3

  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hB3
  have g5' : c3.N 103 = B := g5
  have c3_9 : c3.N 9 = fsz Δ := by rw [g1.1 9 (by norm_num)]; exact H.g9
  have c3_14 : c3.N 14 = 1 := by rw [g1.1 14 (by norm_num)]; exact H.g14
  set c4 := mbRun O c3 [.add 103 103 9, .add 102 102 14] with hc4
  have hd4 : DExec O noExt mbPost c3 c4 :=
    mb_dx_list [.add 103 103 9, .add 102 102 14] _ (by simp) (by simp)
  have e4N : c4.N = Function.update (Function.update c3.N 103 (B + fsz Δ)) 102 (j + 1) := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_9, c3_14, g4, g5']
  have e4 : c4.L = c3.L ∧ c4.A = c3.A ∧ c4.Lm = c3.Lm ∧ c4.Nm = c3.Nm ∧ c4.Am = c3.Am ∧
      c4.result = c3.result := by
    simp [hc4, mbRun, exec, Config.next, Config.charge]
  have hw4 : c4.word ≤ c3.word + 2 * mbQ Δ T := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_9, c3_14, g4, g5']
    have := mb_szle (show fsz Δ ≤ mbV Δ T by omega)
    rw [hQ]; omega
  have hb4 : c4.bit ≤ c3.bit + 2 * mbQ Δ T := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_9, c3_14, g4, g5']
    have := mb_szle (show fsz Δ ≤ mbV Δ T by omega)
    rw [hQ]; omega
  refine ⟨T - (j + 1), by omega, c4,
    DExec.seq _ _ _ _ _ hd2 (DExec.seq _ _ _ _ _ hd3 hd4), j + 1, rfl, by omega, ?_⟩
  have hC4 := mbC_tick (d := 2) g7 (c' := c4) (by rw [Nat.mul_comm]; exact hw4) (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega) (by omega))
  have hC5 := mbC_tick (d := 1) hC4 (c' := jmpC c4) (by simp only [jmpC, Config.charge]; rw [hQ]; omega)
    (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega) (by simp only [jmpC, Config.charge]; rw [hQ]; omega))
  have hF : (j + 1) * (20 + 9 * Δ) = j * (20 + 9 * Δ) + (20 + 9 * Δ) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, mbC_mono hC5 (by omega)⟩
  · exact mbFr_of g1 (fun r hr => by
        simp only [jmpC, Config.charge]; rw [e4N, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
      (fun r _ => by simp only [jmpC, Config.charge]; rw [e4.1]) (fun r _ => by simp only [jmpC, Config.charge]; rw [e4.2.1])
      (by simp only [jmpC, Config.charge]; rw [e4.2.2.2.2.2]) (by simp only [jmpC, Config.charge]; rw [e4.2.2.1])
      (by simp only [jmpC, Config.charge]; rw [e4.2.2.2.1]) (by simp only [jmpC, Config.charge]; rw [e4.2.2.2.2.1])
  · simp only [jmpC, Config.charge]; rw [e4N]; simp [g2]
  · simp only [jmpC, Config.charge]; rw [e4.1, g3]
  · simp only [jmpC, Config.charge]; rw [e4N]; simp
  · simp only [jmpC, Config.charge]; rw [e4N]; simp [hB1]
  · simp only [jmpC, Config.charge]; rw [e4N]; simp [g6]

theorem mb_dx_flagP1 (c : Config) :
    ∃ c', DExec O noExt mbFlagP1 c c' ∧
      c'.N = (if c.N 108 = c.N 14 then Function.update c.N 101 (c.N 14) else c.N) ∧ c'.L = c.L ∧
      c'.A = c.A ∧ c'.result = c.result ∧ c'.Lm = c.Lm ∧ c'.Nm = c.Nm ∧ c'.Am = c.Am ∧
      c'.word ≤ c.word + 2 * (1 + sz (c.N 108) + sz (c.N 14)) + (1 + sz (c.N 14)) + 2 ∧
      c'.bit ≤ c.bit + 2 * (1 + sz (c.N 108) + sz (c.N 14)) + (1 + sz (c.N 14)) + 2 := by
  by_cases h1 : c.N 108 < c.N 14
  · refine ⟨_, DExec.iteT _ _ _ _ _ (by simp [Cond.holds, h1]) (DExec.skip _), ?_⟩
    simp [Cond.after, Config.charge, Cond.cw, Cond.cb, show c.N 108 ≠ c.N 14 by omega]
    constructor <;> omega
  · set c1 := (Cond.njlt 108 14).after c with hc1
    by_cases h2 : c1.N 14 < c1.N 108
    · refine ⟨_, DExec.iteF _ _ _ _ _ (by simp [Cond.holds, h1])
        (DExec.iteT _ _ _ _ _ (by simpa [Cond.holds] using h2) (DExec.skip _)), ?_⟩
      simp [hc1, Cond.after, Config.charge, Cond.cw, Cond.cb, jmpC] at h2 ⊢
      simp [show c.N 108 ≠ c.N 14 by omega]
      constructor <;> omega
    · refine ⟨_, DExec.iteF _ _ _ _ _ (by simp [Cond.holds, h1])
        (DExec.iteF _ _ _ _ _ (by simpa [Cond.holds] using h2) (DExec.ins _ _ (by intro d hd; cases hd))), ?_⟩
      simp [hc1, Cond.after, Config.charge, Cond.cw, Cond.cb, jmpC] at h2 ⊢
      simp [exec, Config.next, Config.charge, show c.N 108 = c.N 14 by omega]
      constructor <;> omega

def mbTgt (Δ : ℕ) (O : Oracle) (c0 : Config) : Prop :=
  deletedO O Δ (ctxOf Δ c0 (c0.N 100)) (c0.L 100) = true

def mbPnI (Δ lb : ℕ) (O : Oracle) (c0 : Config) (k : ℕ) (n : ℕ) (c : Config) : Prop :=
  ∃ i, n = Δ + 1 - i ∧ i ≤ Δ + 1 ∧ mbFr c0 c ∧ c.L 100 = c0.L 100 ∧ c.N 110 = Δ + 1 ∧
    c.N 111 = i ∧ c.N 101 ≤ 1 ∧
    (mbTgt Δ O c0 ↔ (c.N 101 = 1 ∨
      (mbAdj O (c0.L 100) i (Δ + 1 - i)).any (fun w => O.pin w == 1) = true)) ∧
    mbC (mbQ Δ (c0.N 100)) lb c0 c (k + 10 * i)

theorem mb_pin_step {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {k : ℕ} (n : ℕ) (c : Config)
    (hI : mbPnI Δ lb O c0 k n c) (hc : (Cond.njlt 111 110).holds c = true) :
    ∃ n' < n, ∃ c1, DExec O noExt mbNbrBody ((Cond.njlt 111 110).after c) c1 ∧
      mbPnI Δ lb O c0 k n' (jmpC c1) := by
  obtain ⟨i, rfl, hi, hFr, hL100, h110, h111, h101le, htgt, hC⟩ := hI
  simp only [Cond.holds, h110, h111, decide_eq_true_eq] at hc
  have hfr := hFr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hFr
  have g14 : c.N 14 = 1 := by rw [f1 14 (by norm_num)]; exact H.g14
  have sz1 : sz 1 = 1 := Nat.size_one
  set T := c0.N 100 with hT
  have hQ : mbQ Δ T = 3 + 3 * sz (mbV Δ T) := rfl
  have hBV := mb_BV (Δ := Δ) (j := 0) (T := T) (Nat.zero_le _)
  have s1 := mb_szle (show i ≤ mbV Δ T by omega)
  have s2 := mb_szle (show i + 1 ≤ mbV Δ T by omega)
  have s3 := mb_szle (show Δ + 1 ≤ mbV Δ T by omega)
  have l1 : sz (c.L 100) ≤ lb := by rw [hL100]; exact H.hL.1 _
  set c1 := (Cond.njlt 111 110).after c with hc1
  set c2 := exec O (fun _ => false) noExt c1 (.n2a 101 111) with hc2
  have e2 : c2.N = c.N ∧ c2.L = c.L ∧ c2.A = Function.update c.A 101 i ∧ c2.Lm = c.Lm ∧
      c2.Nm = c.Nm ∧ c2.Am = c.Am ∧ c2.result = c.result := by
    simp [hc2, hc1, exec, Config.next, Config.charge, Cond.after, h111]
  have hw2 : c2.word ≤ c.word + 2 * mbQ Δ T := by
    simp [hc2, hc1, exec, Config.next, Config.charge, Cond.after, Cond.cw, h111, h110]; rw [hQ]; omega
  have hb2 : c2.bit ≤ c.bit + 2 * mbQ Δ T := by
    simp [hc2, hc1, exec, Config.next, Config.charge, Cond.after, Cond.cb, h111, h110]; rw [hQ]; omega
  have hA2 : c2.A 101 = i := by rw [e2.2.2.1]; simp
  have hL2 : c2.L 100 = c0.L 100 := by rw [e2.2.1, hL100]
  have hadj : mbAdj O (c0.L 100) i (Δ + 1 - i) = match O.neighbor (c0.L 100) i with
      | none => []
      | some w => w :: mbAdj O (c0.L 100) (i + 1) (Δ + 1 - (i + 1)) := by
    rw [show Δ + 1 - i = (Δ + 1 - (i + 1)) + 1 by omega]; rfl
  cases hn : O.neighbor (c0.L 100) i with
  | none =>
    rw [hn] at hadj
    set c3 := nbrNone 100 101 c2 with hc3
    set c4 := exec O (fun _ => false) noExt c3 (.ncopy 111 110) with hc4
    have hd : DExec O noExt mbNbrBody c1 c4 :=
      DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d hd; cases hd))
        (DExec.nbrN _ _ _ _ _ _ _ (by rw [hL2, hA2]; exact hn) (DExec.ins _ _ (by intro d hd; cases hd)))
    have c3_110 : c3.N 110 = Δ + 1 := by simp [hc3, nbrNone, Config.charge, e2.1, h110]
    have e4N : c4.N = Function.update c.N 111 (Δ + 1) := by
      simp [hc4, hc3, nbrNone, exec, Config.next, Config.charge, e2.1, h110]
    have e4 : c4.L = c.L ∧ c4.A = Function.update c.A 101 i ∧ c4.Lm = c.Lm ∧ c4.Nm = c.Nm ∧
        c4.Am = c.Am ∧ c4.result = c.result := by
      simp [hc4, hc3, nbrNone, exec, Config.next, Config.charge, e2]
    have hw4 : c4.word ≤ c2.word + 2 * mbQ Δ T := by
      simp [hc4, hc3, nbrNone, exec, Config.next, Config.charge, e2.1, h110, c3_110]; rw [hQ]; omega
    have hb4 : c4.bit ≤ c2.bit + 2 * mbQ Δ T + lb := by
      simp [hc4, hc3, nbrNone, exec, Config.next, Config.charge, e2.1, h110, e2.2.1, hA2, c3_110]
      rw [hQ]; omega
    refine ⟨0, by omega, c4, hd, Δ + 1, by omega, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mbFr_of hfr (fun r hr => by simp only [jmpC, Config.charge]; rw [e4N, Function.update_of_ne (by omega)])
        (fun r _ => by simp only [jmpC, Config.charge]; rw [e4.1])
        (fun r hr => by simp only [jmpC, Config.charge]; rw [e4.2.1, Function.update_of_ne (by omega)])
        (by simp only [jmpC, Config.charge]; rw [e4.2.2.2.2.2]) (by simp only [jmpC, Config.charge]; rw [e4.2.2.1])
        (by simp only [jmpC, Config.charge]; rw [e4.2.2.2.1]) (by simp only [jmpC, Config.charge]; rw [e4.2.2.2.2.1])
    · simp only [jmpC, Config.charge]; rw [e4.1, hL100]
    · simp only [jmpC, Config.charge]; rw [e4N, Function.update_of_ne (by omega), h110]
    · simp only [jmpC, Config.charge]; rw [e4N]; simp
    · simp only [jmpC, Config.charge]; rw [e4N, Function.update_of_ne (by omega)]; exact h101le
    · simp only [jmpC, Config.charge]; rw [e4N, Function.update_of_ne (by omega)]
      rw [htgt, hadj]; simp [mbAdj]
    · have h1 := mbC_tick (d := 5) hC (c' := jmpC c4)
        (by simp only [jmpC, Config.charge]; rw [hQ] at hw2 hw4 ⊢; omega)
        (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega)
          (by simp only [jmpC, Config.charge]; rw [hQ] at hb2 hb4 ⊢; omega))
      exact mbC_mono h1 (by omega)
  | some w =>
    rw [hn] at hadj
    have lw : sz w ≤ lb := H.hO.2.2.1 _ _ _ hn
    set c3 := nbrSome 102 100 101 w c2 with hc3
    have e3 : c3.N = c.N ∧ c3.L = Function.update c.L 102 w ∧ c3.A = Function.update c.A 101 i ∧
        c3.Lm = c.Lm ∧ c3.Nm = c.Nm ∧ c3.Am = c.Am ∧ c3.result = c.result := by
      simp [hc3, nbrSome, Config.charge, e2]
    have hw3 : c3.word ≤ c2.word + mbQ Δ T := by
      simp [hc3, nbrSome, Config.charge]; rw [hQ]; omega
    have hb3 : c3.bit ≤ c2.bit + mbQ Δ T + 2 * lb := by
      simp [hc3, nbrSome, Config.charge, hL2, hA2]
      have : sz (c0.L 100) ≤ lb := H.hL.1 _
      rw [hQ]; omega
    have hpin : O.pin w ≤ 2 := H.hO.2.2.2 w
    have spin := mb_szle (show O.pin w ≤ mbV Δ T by omega)
    set c4 := exec O (fun _ => false) noExt c3 (.pinq 108 102) with hc4
    have e4 : c4.N = Function.update c.N 108 (O.pin w) ∧ c4.L = Function.update c.L 102 w ∧
        c4.A = Function.update c.A 101 i ∧ c4.Lm = c.Lm ∧ c4.Nm = c.Nm ∧ c4.Am = c.Am ∧
        c4.result = c.result := by
      simp [hc4, exec, Config.next, Config.charge, e3]
    have hw4 : c4.word ≤ c3.word + mbQ Δ T := by
      simp [hc4, exec, Config.next, Config.charge]; rw [hQ]; omega
    have hb4 : c4.bit ≤ c3.bit + mbQ Δ T + lb := by
      simp [hc4, exec, Config.next, Config.charge, e3]; rw [hQ]; omega
    obtain ⟨c5, hd5, e5N, e5L, e5A, e5r, e5Lm, e5Nm, e5Am, hw5, hb5⟩ := mb_dx_flagP1 (O := O) c4
    have c4_108 : c4.N 108 = O.pin w := by rw [e4.1]; simp
    have c4_14 : c4.N 14 = 1 := by rw [e4.1, Function.update_of_ne (by omega), g14]
    rw [c4_108, c4_14] at hw5 hb5
    have c5_111 : c5.N 111 = i := by
      rw [e5N, mb_ite_upd_ne (by omega), e4.1, Function.update_of_ne (by omega), h111]
    have c5_14 : c5.N 14 = 1 := by rw [e5N, mb_ite_upd_ne (by omega), c4_14]
    set c6 := exec O (fun _ => false) noExt c5 (.add 111 111 14) with hc6
    have e6N : c6.N = Function.update c5.N 111 (i + 1) := by
      simp [hc6, exec, Config.next, Config.charge, c5_111, c5_14]
    have e6 : c6.L = c5.L ∧ c6.A = c5.A ∧ c6.Lm = c5.Lm ∧ c6.Nm = c5.Nm ∧ c6.Am = c5.Am ∧
        c6.result = c5.result := by
      simp [hc6, exec, Config.next, Config.charge]
    have hw6 : c6.word ≤ c5.word + mbQ Δ T := by
      simp [hc6, exec, Config.next, Config.charge, c5_111, c5_14]; rw [hQ]; omega
    have hb6 : c6.bit ≤ c5.bit + mbQ Δ T := by
      simp [hc6, exec, Config.next, Config.charge, c5_111, c5_14]; rw [hQ]; omega
    have hd : DExec O noExt mbNbrBody c1 (jmpC c6) :=
      DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d hd; cases hd))
        (DExec.nbrS _ _ _ _ _ _ _ w (by rw [hL2, hA2]; exact hn)
          (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d hd; cases hd))
            (DExec.seq _ _ _ _ _ hd5 (DExec.ins _ _ (by intro d hd; cases hd)))))
    have eN : ∀ r, (jmpC (jmpC c6)).N r = if r = 111 then i + 1 else
        (if O.pin w = 1 then Function.update (Function.update c.N 108 (O.pin w)) 101 1
          else Function.update c.N 108 (O.pin w)) r := by
      intro r
      simp only [jmpC, Config.charge, e6N, e5N, e4.1, c4_108, c4_14, Function.update_apply]
      first | done | (split_ifs <;> simp_all)
    refine ⟨Δ + 1 - (i + 1), by omega, jmpC c6, hd, i + 1, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine mbFr_of hfr (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_ ?_ ?_
      · rw [eN, if_neg (by omega)]; split_ifs
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · rw [Function.update_of_ne (by omega)]
      · simp only [jmpC, Config.charge]; rw [e6.1, e5L, e4.2.1, Function.update_of_ne (by omega)]
      · simp only [jmpC, Config.charge]; rw [e6.2.1, e5A, e4.2.2.1, Function.update_of_ne (by omega)]
      · simp only [jmpC, Config.charge]; rw [e6.2.2.2.2.2, e5r, e4.2.2.2.2.2.2]
      · simp only [jmpC, Config.charge]; rw [e6.2.2.1, e5Lm, e4.2.2.2.1]
      · simp only [jmpC, Config.charge]; rw [e6.2.2.2.1, e5Nm, e4.2.2.2.2.1]
      · simp only [jmpC, Config.charge]; rw [e6.2.2.2.2.1, e5Am, e4.2.2.2.2.2.1]
    · simp only [jmpC, Config.charge]; rw [e6.1, e5L, e4.2.1, Function.update_of_ne (by omega), hL100]
    · rw [eN, if_neg (by omega)]; split_ifs
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h110]
      · rw [Function.update_of_ne (by omega), h110]
    · rw [eN, if_pos rfl]
    · rw [eN, if_neg (by omega)]; split_ifs
      · simp
      · rw [Function.update_of_ne (by omega)]; exact h101le
    · rw [eN, if_neg (by omega), htgt, hadj]
      split_ifs with hp
      · simp [hp]
      · rw [Function.update_of_ne (by omega)]
        simp [hp]
    · have h1 := mbC_tick (d := 10) hC (c' := jmpC (jmpC c6))
        (by simp only [jmpC, Config.charge]; rw [hQ] at hw2 hw3 hw4 hw6 ⊢; omega)
        (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega)
          (by simp only [jmpC, Config.charge]; rw [hQ] at hb2 hb3 hb4 hb6 ⊢; omega))
      exact mbC_mono h1 (by omega)

theorem mb_pin_loop {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {k : ℕ} (c : Config)
    (hI : mbPnI Δ lb O c0 k (Δ + 1) c) :
    ∃ c', DExec O noExt (.loop (.njlt 111 110) mbNbrBody) c c' ∧ mbFr c0 c' ∧
      c'.N 101 = (if deletedO O Δ (ctxOf Δ c0 (c0.N 100)) (c0.L 100) = true then 1 else 0) ∧
      mbC (mbQ Δ (c0.N 100)) lb c0 c' (k + 10 * (Δ + 1) + 1) := by
  refine mb_loop _ _ (mbPnI Δ lb O c0 k) _ (fun n c hI hc => mb_pin_step H n c hI hc) ?_ _ c hI
  intro n c hI hc
  obtain ⟨i, rfl, hi, hFr, hL100, h110, h111, h101le, htgt, hC⟩ := hI
  simp only [Cond.holds, h110, h111, decide_eq_false_iff_not, not_lt] at hc
  obtain rfl : i = Δ + 1 := by omega
  set T := c0.N 100 with hT
  have hQ : mbQ Δ T = 3 + 3 * sz (mbV Δ T) := rfl
  have hBV := mb_BV (Δ := Δ) (j := 0) (T := T) (Nat.zero_le _)
  have s3 := mb_szle (show Δ + 1 ≤ mbV Δ T by omega)
  refine ⟨mbFr_of hFr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl, ?_, ?_⟩
  · show c.N 101 = _
    simp only [Nat.sub_self, mbAdj, List.any_nil] at htgt
    by_cases ht : deletedO O Δ (ctxOf Δ c0 T) (c0.L 100) = true
    · rw [if_pos ht]
      rcases htgt.1 ht with h | h
      · exact h
      · simp at h
    · rw [if_neg ht]
      have : c.N 101 ≠ 1 := fun h => ht (htgt.2 (Or.inl h))
      omega
  · have := mbC_tick (d := 1) hC (c' := jmpC ((Cond.njlt 111 110).after c))
      (by simp only [jmpC, Cond.after, Config.charge, Cond.cw, h110, h111]; rw [hQ]; omega)
      (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega)
        (by simp only [jmpC, Cond.after, Config.charge, Cond.cb, h110, h111]; rw [hQ]; omega))
    exact this

theorem mb_scan {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) (c : Config)
    (hI : mbScI Δ lb c0 (c0.N 100) c) :
    ∃ c', DExec O noExt mbScan c c' ∧
      mbBase Δ lb c0 (c0.N 100) (ctxOf Δ c0 (c0.N 100)) (3 + c0.N 100 * (20 + 9 * Δ) + 1) c' := by
  refine mb_loop _ _ (mbScI Δ lb c0) _ (fun n c hI hc => mb_frame_step H n c hI hc) ?_ _ c hI
  intro n c hI hc
  obtain ⟨j, rfl, hjT, hB⟩ := hI
  obtain ⟨hFr, h100, hL100, h102, h103, h101, hC⟩ := hB
  simp only [Cond.holds, h102, h100, decide_eq_false_iff_not, not_lt] at hc
  obtain rfl : j = c0.N 100 := by omega
  set T := c0.N 100 with hT
  have hQ : mbQ Δ T = 3 + 3 * sz (mbV Δ T) := rfl
  have s7 := mb_szle (show T ≤ mbV Δ T by
    have h8 : 1 ≤ fsz Δ := by unfold fsz; omega
    have := Nat.le_mul_of_pos_left (T + 1) h8
    unfold mbV; omega)
  refine ⟨mbFr_of hFr (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl rfl,
    h100, hL100, h102, h103, h101, ?_⟩
  exact mbC_tick (d := 1) hC (c' := jmpC ((Cond.njlt 102 100).after c))
    (by simp only [jmpC, Cond.after, Config.charge, Cond.cw, h102, h100]; rw [hQ]; omega)
    (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega)
      (by simp only [jmpC, Cond.after, Config.charge, Cond.cb, h102, h100]; rw [hQ]; omega))

theorem mb_init {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) :
    ∃ c, DExec O noExt mbInit c0 c ∧ mbScI Δ lb c0 (c0.N 100) c := by
  have sz0 : sz 0 = 0 := Nat.size_zero
  set c := mbRun O c0 [.ncopy 101 0, .ncopy 102 0, .ncopy 103 0] with hc
  have hd : DExec O noExt mbInit c0 c :=
    mb_dx_list [.ncopy 101 0, .ncopy 102 0, .ncopy 103 0] _ (by simp) (by simp)
  have eN : c.N = Function.update (Function.update (Function.update c0.N 101 0) 102 0) 103 0 := by
    simp [hc, mbRun, exec, Config.next, Config.charge, H.g0]
  have e : c.L = c0.L ∧ c.A = c0.A ∧ c.Lm = c0.Lm ∧ c.Nm = c0.Nm ∧ c.Am = c0.Am ∧
      c.result = c0.result := by
    simp [hc, mbRun, exec, Config.next, Config.charge]
  have hw : c.word = c0.word + 3 := by simp [hc, mbRun, exec, Config.next, Config.charge, H.g0, sz0]
  have hb : c.bit = c0.bit + 3 := by simp [hc, mbRun, exec, Config.next, Config.charge, H.g0, sz0]
  have hQ3 : 3 ≤ mbQ Δ (c0.N 100) := by unfold mbQ; omega
  refine ⟨c, hd, 0, by simp, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun r hr => by
      rw [eN, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)],
      fun r _ => by rw [e.1], fun r _ => by rw [e.2.1], e.2.2.2.2.2, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1⟩
  · rw [eN]; simp
  · rw [e.1]
  · rw [eN]; simp
  · rw [eN]; simp
  · rw [eN]; simp [ctxOf]
  · have h1 : 1 ≤ (lb + 1) * mbQ Δ (c0.N 100) := Nat.mul_pos (by omega) (by omega)
    constructor
    · rw [hw]; simp only [Nat.zero_mul, Nat.add_zero]; omega
    · rw [hb]; simp only [Nat.zero_mul, Nat.add_zero]
      have := Nat.mul_le_mul_right 3 h1
      omega

theorem mb_pinpre {Δ lb : ℕ} {c0 : Config} (H : MbH Δ lb O c0) {k : ℕ} (c : Config)
    (hB : mbBase Δ lb c0 (c0.N 100) (ctxOf Δ c0 (c0.N 100)) k c) :
    ∃ c2 c3 c4, DExec O noExt mbPinPre c c2 ∧ DExec O noExt mbFlagP c2 c3 ∧
      DExec O noExt mbPinMid c3 c4 ∧ mbPnI Δ lb O c0 (k + 6) (Δ + 1) c4 := by
  obtain ⟨hFr, h100, hL100, h102, h103, h101, hC⟩ := hB
  have hfr := hFr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hFr
  have g14 : c.N 14 = 1 := by rw [f1 14 (by norm_num)]; exact H.g14
  have g0 : c.N 0 = 0 := by rw [f1 0 (by norm_num)]; exact H.g0
  have g1 : c.N 1 = Δ := by rw [f1 1 (by norm_num)]; exact H.g1
  have sz1 : sz 1 = 1 := Nat.size_one
  have sz0 : sz 0 = 0 := Nat.size_zero
  set T := c0.N 100 with hT
  set u := c0.L 100 with hu
  have hQ : mbQ Δ T = 3 + 3 * sz (mbV Δ T) := rfl
  have hBV := mb_BV (Δ := Δ) (j := 0) (T := T) (Nat.zero_le _)
  have hpin : O.pin u ≤ 2 := H.hO.2.2.2 u
  have s1 := mb_szle (show O.pin u ≤ mbV Δ T by omega)
  have s2 := mb_szle (show 2 ≤ mbV Δ T by omega)
  have s3 := mb_szle (show Δ ≤ mbV Δ T by omega)
  have s4 := mb_szle (show Δ + 1 ≤ mbV Δ T by omega)
  have l1 : sz u ≤ lb := H.hL.1 _
  set c2 := mbRun O c [.pinq 108 100, .nconst 109 2] with hc2
  have hd2 : DExec O noExt mbPinPre c c2 :=
    mb_dx_list [.pinq 108 100, .nconst 109 2] _ (by simp) (by simp)
  have e2N : c2.N = Function.update (Function.update c.N 108 (O.pin u)) 109 2 := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, hL100]
  have e2 : c2.L = c.L ∧ c2.A = c.A ∧ c2.Lm = c.Lm ∧ c2.Nm = c.Nm ∧ c2.Am = c.Am ∧
      c2.result = c.result := by
    simp [hc2, mbRun, exec, Config.next, Config.charge]
  have hw2 : c2.word ≤ c.word + 2 * mbQ Δ T := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, hL100]; rw [hQ]; omega
  have hb2 : c2.bit ≤ c.bit + 2 * mbQ Δ T + lb := by
    simp [hc2, mbRun, exec, Config.next, Config.charge, hL100]; rw [hQ]; omega
  have c2_108 : c2.N 108 = O.pin u := by rw [e2N]; simp
  have c2_109 : c2.N 109 = 2 := by rw [e2N]; simp
  have c2_14 : c2.N 14 = 1 := by rw [e2N]; simp [g14]
  set c3 := mbFlagRes O (.njlt 108 109) 14 c2 with hc3
  have hd3 : DExec O noExt mbFlagP c2 c3 := mb_dx_flag _ _ _
  obtain ⟨e3N, e3L, e3A, e3r, e3Lm, e3Nm, e3Am, hw3, hb3⟩ :=
    mb_flag_facts (O := O) (.njlt 108 109) 14 c2
  rw [← hc3] at e3N e3L e3A e3r e3Lm e3Nm e3Am hw3 hb3
  have hcw : Cond.cw (.njlt 108 109) c2 = 1 + sz (O.pin u) + sz 2 := by
    show 1 + sz (c2.N 108) + sz (c2.N 109) = _; rw [c2_108, c2_109]
  have hcb : Cond.cb (.njlt 108 109) c2 = 1 + sz (O.pin u) + sz 2 := by
    show 1 + sz (c2.N 108) + sz (c2.N 109) = _; rw [c2_108, c2_109]
  have hho : Cond.holds (.njlt 108 109) c2 = decide (O.pin u < 2) := by
    show decide (c2.N 108 < c2.N 109) = _; rw [c2_108, c2_109]
  rw [hcw, c2_14] at hw3
  rw [hcb, c2_14] at hb3
  rw [hho] at e3N
  have c3_1 : c3.N 1 = Δ := by
    rw [e3N, mb_ite_upd_ne (by norm_num), e2N, Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num), g1]
  have c3_14 : c3.N 14 = 1 := by rw [e3N, mb_ite_upd_ne (by norm_num), c2_14]
  have c3_0 : c3.N 0 = 0 := by
    rw [e3N, mb_ite_upd_ne (by norm_num), e2N, Function.update_of_ne (by norm_num),
      Function.update_of_ne (by norm_num), g0]
  set c4 := mbRun O c3 [.add 110 1 14, .ncopy 111 0] with hc4
  have hd4 : DExec O noExt mbPinMid c3 c4 :=
    mb_dx_list [.add 110 1 14, .ncopy 111 0] _ (by simp) (by simp)
  have e4N : c4.N = Function.update (Function.update c3.N 110 (Δ + 1)) 111 0 := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_1, c3_14, c3_0]
  have e4 : c4.L = c3.L ∧ c4.A = c3.A ∧ c4.Lm = c3.Lm ∧ c4.Nm = c3.Nm ∧ c4.Am = c3.Am ∧
      c4.result = c3.result := by
    simp [hc4, mbRun, exec, Config.next, Config.charge]
  have hw4 : c4.word ≤ c3.word + 2 * mbQ Δ T := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_1, c3_14, c3_0, sz0, sz1]; rw [hQ]; omega
  have hb4 : c4.bit ≤ c3.bit + 2 * mbQ Δ T := by
    simp [hc4, mbRun, exec, Config.next, Config.charge, c3_1, c3_14, c3_0, sz0, sz1]; rw [hQ]; omega
  have c4_101 : c4.N 101 = if O.pin u < 2 then 1 else (if u ∈ ctxOf Δ c0 T then 1 else 0) := by
    rw [e4N, Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), e3N]
    by_cases hp : O.pin u < 2
    · simp [hp, c2_14]
    · simp only [hp, decide_false, if_false, Bool.false_eq_true]
      rw [e2N, Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), h101]
  refine ⟨c2, c3, c4, hd2, hd3, hd4, 0, by simp, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mbFr_of hfr (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) ?_ ?_ ?_ ?_
    · rw [e4N, Function.update_of_ne (by omega), Function.update_of_ne (by omega), e3N,
        mb_ite_upd_ne (by omega), e2N, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rw [e4.1, e3L, e2.1]
    · rw [e4.2.1, e3A, e2.2.1]
    · rw [e4.2.2.2.2.2, e3r, e2.2.2.2.2.2]
    · rw [e4.2.2.1, e3Lm, e2.2.2.1]
    · rw [e4.2.2.2.1, e3Nm, e2.2.2.2.1]
    · rw [e4.2.2.2.2.1, e3Am, e2.2.2.2.2.1]
  · rw [e4.1, e3L, e2.1, hL100]
  · rw [e4N, Function.update_of_ne (by norm_num)]; simp
  · rw [e4N]; simp
  · rw [c4_101]; split_ifs <;> omega
  · rw [c4_101, ← adjO_eq_mbAdj, Nat.sub_zero]
    unfold mbTgt deletedO pinDelO
    rcases (show O.pin u < 2 ∨ O.pin u = 2 by omega) with hp | hp
    · have hp' : O.pin (c0.L 100) ≠ 2 := by rw [← hu]; omega
      have hp0 : O.pin u < 2 := hp
      simp [hp0, hp']
    · have hp0 : O.pin (c0.L 100) = 2 := hp
      simp [hp, hp0]
      by_cases hm : u ∈ ctxOf Δ c0 T
      · have hm0 : c0.L 100 ∈ ctxOf Δ c0 (c0.N 100) := hm
        simp [hm, hm0]
      · have hm0 : c0.L 100 ∉ ctxOf Δ c0 (c0.N 100) := hm
        simp [hm, hm0]
  · have h1 := mbC_tick (d := 6) hC (c' := c4)
      (by rw [hQ] at hw2 hw4 ⊢; omega)
      (mb_bit (Q := mbQ Δ T) (by rw [hQ]; omega)
        (by rw [hQ] at hb2 hb4 ⊢; omega))
    exact mbC_mono h1 (by omega)

theorem membCode_spec : MembSpec membCode := by
  refine ⟨membCode_WF, fun Δ lam hs => ?_⟩
  refine ⟨(15 + 3 * Δ + 3 * fsz Δ) * (30 + 20 * Δ), fun O lb c0 hO hL hP hcur => ?_⟩
  have H : MbH Δ lb O c0 :=
    ⟨hs.1, hO, hL, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2, hcur⟩
  obtain ⟨c1, hd1, hI1⟩ := mb_init H
  obtain ⟨c2, hd2, hB2⟩ := mb_scan H c1 hI1
  obtain ⟨c3, c4, c5, hd3, hd4, hd5, hP5⟩ := mb_pinpre H c2 hB2
  obtain ⟨c6, hd6, hFr6, h6, hC6⟩ := mb_pin_loop H c5 hP5
  refine ⟨c6, DExec.seq _ _ _ _ _ hd1 (DExec.seq _ _ _ _ _ hd2 (DExec.seq _ _ _ _ _ hd3
    (DExec.seq _ _ _ _ _ hd4 (DExec.seq _ _ _ _ _ hd5 hd6)))), ?_, ?_, ?_, ?_⟩
  · obtain ⟨f1, f2, f3, f4, -⟩ := hFr6
    refine ⟨fun i hi _ => f1 i (by simpa using hi), fun i hi => ⟨f2 i (by simpa using hi),
      f3 i (by simpa using hi)⟩, f4⟩
  · exact ⟨hFr6.2.2.2.2.1, hFr6.2.2.2.2.2.1, hFr6.2.2.2.2.2.2⟩
  · exact h6
  · show c6.word ≤ c0.word + (15 + 3 * Δ + 3 * fsz Δ) * (30 + 20 * Δ) * (c0.N 100 + 1) ^ 2 ∧
      c6.bit ≤ c0.bit + (15 + 3 * Δ + 3 * fsz Δ) * (30 + 20 * Δ) * (lb + 1) * (c0.N 100 + 1) ^ 2
    set T := c0.N 100 with hT
    obtain ⟨hw, hb⟩ := hC6
    have hQle : mbQ Δ T ≤ (15 + 3 * Δ + 3 * fsz Δ) * (T + 1) := by
      have h1 := mb_sz_self (mbV Δ T)
      have h2 : mbV Δ T = fsz Δ * (T + 1) + Δ + 4 := rfl
      have hX : Δ ≤ Δ * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e : (15 + 3 * Δ + 3 * fsz Δ) * (T + 1) =
          15 * T + 15 + 3 * (Δ * (T + 1)) + 3 * (fsz Δ * (T + 1)) := by ring
      have hQ : mbQ Δ T = 3 + 3 * sz (mbV Δ T) := rfl
      omega
    have hkle : 3 + T * (20 + 9 * Δ) + 1 + 6 + 10 * (Δ + 1) + 1 ≤ (30 + 20 * Δ) * (T + 1) := by
      have e1 : T * (20 + 9 * Δ) = 20 * T + 9 * (Δ * T) := by ring
      have e2 : (30 + 20 * Δ) * (T + 1) = 30 * T + 20 * (Δ * T) + 30 + 20 * Δ := by ring
      omega
    have hQk : mbQ Δ T * (3 + T * (20 + 9 * Δ) + 1 + 6 + 10 * (Δ + 1) + 1) ≤
        (15 + 3 * Δ + 3 * fsz Δ) * (30 + 20 * Δ) * (T + 1) ^ 2 :=
      calc _ ≤ ((15 + 3 * Δ + 3 * fsz Δ) * (T + 1)) * ((30 + 20 * Δ) * (T + 1)) :=
            Nat.mul_le_mul hQle hkle
        _ = _ := by ring
    have hQkb : (lb + 1) * mbQ Δ T * (3 + T * (20 + 9 * Δ) + 1 + 6 + 10 * (Δ + 1) + 1) ≤
        (15 + 3 * Δ + 3 * fsz Δ) * (30 + 20 * Δ) * (lb + 1) * (T + 1) ^ 2 :=
      calc _ = (lb + 1) * (mbQ Δ T * (3 + T * (20 + 9 * Δ) + 1 + 6 + 10 * (Δ + 1) + 1)) := by ring
        _ ≤ (lb + 1) * ((15 + 3 * Δ + 3 * fsz Δ) * (30 + 20 * Δ) * (T + 1) ^ 2) :=
            Nat.mul_le_mul_left _ hQk
        _ = _ := by ring
    exact ⟨by omega, by omega⟩

end Main

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local

def sqrtBody : Stmt :=
  .seq (.ins (.ncopy 1301 1303)) (.seq (.ins (.add 1303 1301 1302)) (.ins (.mul 1304 1303 1303)))

def sqrtCode : Stmt :=
  .seq (.ins (.nconst 1301 0)) (.seq (.ins (.nconst 1302 1)) (.seq (.ins (.add 1305 1300 1302))
    (.seq (.ins (.add 1303 1301 1302)) (.seq (.ins (.mul 1304 1303 1303))
      (.loop (.njlt 1304 1305) sqrtBody)))))

def sqW (X : ℕ) : ℕ := (Nat.size (4 * X + 4) + 2) ^ 2

def sqC (X : ℕ) : ℕ := (Nat.sqrt X + 2) * (8 * sqW X)

theorem sq_sz {X v : ℕ} (h : v ≤ 4 * X + 4) : Nat.size v ≤ Nat.size (4 * X + 4) :=
  Nat.size_le_size h

theorem sq_W1 (X a b c : ℕ) (ha : a ≤ Nat.size (4 * X + 4)) (hb : b ≤ Nat.size (4 * X + 4))
    (hc : c ≤ Nat.size (4 * X + 4)) : 1 + a + b + c ≤ sqW X := by
  unfold sqW; nlinarith

theorem sq_W2 (X a b : ℕ) (ha : a ≤ Nat.size (4 * X + 4)) (hb : b ≤ Nat.size (4 * X + 4)) :
    1 + (a + 1) * (b + 1) ≤ sqW X := by
  unfold sqW; nlinarith [Nat.mul_le_mul ha hb]

theorem sq_sqrt_bound (X : ℕ) : (Nat.sqrt X + 1) ^ 2 ≤ 4 * X + 4 := by
  have h1 := Nat.sqrt_le' X
  have h2 := Nat.sqrt_le_self X
  nlinarith

def SqInv (X : ℕ) (c0 c : Config) (s : ℕ) : Prop :=
  c.N 1300 = X ∧ c.N 1301 = s ∧ c.N 1302 = 1 ∧ c.N 1303 = s + 1 ∧ c.N 1304 = (s + 1) ^ 2 ∧
    c.N 1305 = X + 1 ∧ s ≤ Nat.sqrt X ∧
    (∀ i, i / 100 ≠ 13 → c.N i = c0.N i) ∧ c.L = c0.L ∧ c.A = c0.A ∧ c.Lm = c0.Lm ∧
    c.Nm = c0.Nm ∧ c.Am = c0.Am ∧ c.result = c0.result ∧
    c.bit + c0.word = c.word + c0.bit ∧ c.word ≤ c0.word + (s + 1) * (8 * sqW X)

def SqFin (X : ℕ) (c0 c : Config) : Prop :=
  c.N 1301 = Nat.sqrt X ∧
    (∀ i, i / 100 ≠ 13 → c.N i = c0.N i) ∧ c.L = c0.L ∧ c.A = c0.A ∧ c.Lm = c0.Lm ∧
    c.Nm = c0.Nm ∧ c.Am = c0.Am ∧ c.result = c0.result ∧
    c.bit + c0.word = c.word + c0.bit ∧ c.word ≤ c0.word + sqC X

theorem sq_loop (O : Oracle) (X : ℕ) (c0 : Config) :
    ∀ m s c, Nat.sqrt X - s = m → SqInv X c0 c s →
      ∃ c', DExec O noExt (.loop (.njlt 1304 1305) sqrtBody) c c' ∧ SqFin X c0 c' := by
  intro m
  induction m with
  | zero =>
    intro s c hm hI
    obtain ⟨h0, h1, h2, h3, h4, h5, hs, hN, hL, hA, hLm, hNm, hAm, hr, hb, hw⟩ := hI
    have hseq : s = Nat.sqrt X := by omega
    subst hseq
    have hcond : Cond.holds (.njlt 1304 1305) c = false := by
      simp only [Cond.holds, h4, h5, decide_eq_false_iff_not, not_lt]
      have := (Nat.sqrt_lt' (m := X) (n := Nat.sqrt X + 1)).1 (by omega)
      omega
    refine ⟨_, DExec.loopF _ _ _ hcond, ?_⟩
    have hb4 : c.N 1304 ≤ 4 * X + 4 := by rw [h4]; exact sq_sqrt_bound X
    have hb5 : c.N 1305 ≤ 4 * X + 4 := by omega
    have hc := sq_W1 X (Nat.size (c.N 1304)) (Nat.size (c.N 1305)) 0 (sq_sz hb4) (sq_sz hb5)
      (Nat.zero_le _)
    have hW : 1 ≤ sqW X := Nat.one_le_pow _ _ (by omega)
    simp only [SqFin, jmpC, Cond.after, Cond.cw, Cond.cb, Config.charge]
    refine ⟨h1, hN, hL, hA, hLm, hNm, hAm, hr, by omega, ?_⟩
    unfold sqC
    nlinarith
  | succ m ih =>
    intro s c hm hI
    obtain ⟨h0, h1, h2, h3, h4, h5, hs, hN, hL, hA, hLm, hNm, hAm, hr, hb, hw⟩ := hI
    have hlt : (s + 1) ^ 2 < X + 1 := by
      by_contra hcon
      have : Nat.sqrt X < s + 1 := Nat.sqrt_lt'.2 (by omega)
      omega
    have hs1 : s + 1 ≤ Nat.sqrt X := Nat.le_sqrt'.2 (by omega)
    have hcond : Cond.holds (.njlt 1304 1305) c = true := by
      simp only [Cond.holds, h4, h5, decide_eq_true_eq]; exact hlt
    set c1 := Cond.after (.njlt 1304 1305) c with hc1
    set c2 := exec O (fun _ => false) noExt c1 (.ncopy 1301 1303) with hc2
    set c3 := exec O (fun _ => false) noExt c2 (.add 1303 1301 1302) with hc3
    set c4 := exec O (fun _ => false) noExt c3 (.mul 1304 1303 1303) with hc4
    have hbody : DExec O noExt sqrtBody c1 c4 :=
      DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d; simp))
        (DExec.seq _ _ _ _ _ (DExec.ins _ _ (by intro d; simp)) (DExec.ins _ _ (by intro d; simp)))

    have hX4 : 4 * X + 4 ≥ X + 1 := by omega
    have hbt : (s + 2) ^ 2 ≤ 4 * X + 4 := by
      have := sq_sqrt_bound X
      have : (s + 2) ^ 2 ≤ (Nat.sqrt X + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hsX : Nat.sqrt X ≤ X := Nat.sqrt_le_self X
    have e1 : c1.N = c.N := rfl
    have e2N : c2.N = Function.update c.N 1301 (s + 1) := by
      simp [hc2, exec, Config.charge, Config.next, e1, h3]
    have e3N : c3.N = Function.update (Function.update c.N 1301 (s + 1)) 1303 (s + 2) := by
      simp only [hc3, exec, Config.charge, Config.next, e2N]
      congr 1
      simp [Function.update_apply, h2]
    have e4N : c4.N = Function.update (Function.update (Function.update c.N 1301 (s + 1)) 1303
        (s + 2)) 1304 ((s + 2) ^ 2) := by
      simp only [hc4, exec, Config.charge, Config.next, e3N]
      congr 1
      simp [Function.update_apply, sq]
    have hw4 : c4.word = c.word + (1 + Nat.size ((s + 1) ^ 2) + Nat.size (X + 1)) +
        (1 + Nat.size (s + 1)) + (1 + Nat.size (s + 1) + Nat.size 1 + Nat.size (s + 2)) +
        (1 + (Nat.size (s + 2) + 1) * (Nat.size (s + 2) + 1)) := by
      simp [hc4, hc3, hc2, hc1, exec, Config.charge, Config.next, Cond.after, Cond.cw, h4, h5, h3,
        e2N, e3N, Function.update_apply, h2]
    have hb4 : c4.bit = c.bit + (1 + Nat.size ((s + 1) ^ 2) + Nat.size (X + 1)) +
        (1 + Nat.size (s + 1)) + (1 + Nat.size (s + 1) + Nat.size 1 + Nat.size (s + 2)) +
        (1 + (Nat.size (s + 2) + 1) * (Nat.size (s + 2) + 1)) := by
      simp [hc4, hc3, hc2, hc1, exec, Config.charge, Config.next, Cond.after, Cond.cb, h4, h5, h3,
        e2N, e3N, Function.update_apply, h2]
    have hz := Nat.size (4 * X + 4)
    have k1 := sq_W1 X (Nat.size ((s + 1) ^ 2)) (Nat.size (X + 1)) 0
      (sq_sz (by have : (s + 1) ^ 2 ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega))
      (sq_sz (by omega)) (Nat.zero_le _)
    have k2 := sq_W1 X (Nat.size (s + 1)) 0 0 (sq_sz (by omega)) (Nat.zero_le _) (Nat.zero_le _)
    have k3 := sq_W1 X (Nat.size (s + 1)) (Nat.size 1) (Nat.size (s + 2)) (sq_sz (by omega))
      (sq_sz (by omega)) (sq_sz (by omega))
    have k4 := sq_W2 X (Nat.size (s + 2)) (Nat.size (s + 2)) (sq_sz (by omega)) (sq_sz (by omega))
    have hW : 1 ≤ sqW X := Nat.one_le_pow _ _ (by omega)
    have hI' : SqInv X c0 (jmpC c4) (s + 1) := by
      have hgen : ∀ i, i / 100 ≠ 13 → (jmpC c4).N i = c0.N i := by
        intro i hi
        simp only [jmpC, Config.charge, e4N]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hN i hi
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs1, hgen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [jmpC, Config.charge, e4N, Function.update_apply, h0]
      · simp [jmpC, Config.charge, e4N, Function.update_apply]
      · simp [jmpC, Config.charge, e4N, Function.update_apply, h2]
      · simp [jmpC, Config.charge, e4N, Function.update_apply]
      · simp [jmpC, Config.charge, e4N, Function.update_apply]
      · simp [jmpC, Config.charge, e4N, Function.update_apply, h5]
      · simp [jmpC, Config.charge, hc4, hc3, hc2, hc1, exec, Config.next, Cond.after, hL]
      · simp [jmpC, Config.charge, hc4, hc3, hc2, hc1, exec, Config.next, Cond.after, hA]
      · simp [jmpC, Config.charge, hc4, hc3, hc2, hc1, exec, Config.next, Cond.after, hLm]
      · simp [jmpC, Config.charge, hc4, hc3, hc2, hc1, exec, Config.next, Cond.after, hNm]
      · simp [jmpC, Config.charge, hc4, hc3, hc2, hc1, exec, Config.next, Cond.after, hAm]
      · simp [jmpC, Config.charge, hc4, hc3, hc2, hc1, exec, Config.next, Cond.after, hr]
      · simp only [jmpC, Config.charge]; omega
      · simp only [jmpC, Config.charge]
        nlinarith
    obtain ⟨c', hd, hf⟩ := ih (s + 1) (jmpC c4) (by omega) hI'
    exact ⟨c', DExec.loopT _ _ _ _ _ hcond hbody hd, hf⟩

theorem sqrtCode_spec : SqrtSpec sqrtCode := by
  refine ⟨by decide, sqC, ?_, ?_⟩
  · intro a b hab
    unfold sqC sqW
    have h1 : Nat.sqrt a ≤ Nat.sqrt b := Nat.sqrt_le_sqrt hab
    have h2 : Nat.size (4 * a + 4) ≤ Nat.size (4 * b + 4) := Nat.size_le_size (by omega)
    have h3 : (Nat.size (4 * a + 4) + 2) ^ 2 ≤ (Nat.size (4 * b + 4) + 2) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro O c
    set X := c.N (blk bSqrt 0) with hX
    have hX' : c.N 1300 = X := rfl
    set c1 := exec O (fun _ => false) noExt c (.nconst 1301 0) with hc1
    set c2 := exec O (fun _ => false) noExt c1 (.nconst 1302 1) with hc2
    set c3 := exec O (fun _ => false) noExt c2 (.add 1305 1300 1302) with hc3
    set c4 := exec O (fun _ => false) noExt c3 (.add 1303 1301 1302) with hc4
    set c5 := exec O (fun _ => false) noExt c4 (.mul 1304 1303 1303) with hc5
    have e5N : c5.N = Function.update (Function.update (Function.update (Function.update
        (Function.update c.N 1301 0) 1302 1) 1305 (X + 1)) 1303 1) 1304 1 := by
      simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next, Function.update_apply, hX']
    have hw5 : c5.word = c.word + (1 + Nat.size 0) + (1 + Nat.size 1) +
        (1 + Nat.size X + Nat.size 1 + Nat.size (X + 1)) + (1 + Nat.size 0 + Nat.size 1 + Nat.size 1) +
        (1 + (Nat.size 1 + 1) * (Nat.size 1 + 1)) := by
      simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next, Function.update_apply, hX']
    have hb5 : c5.bit = c.bit + (1 + Nat.size 0) + (1 + Nat.size 1) +
        (1 + Nat.size X + Nat.size 1 + Nat.size (X + 1)) + (1 + Nat.size 0 + Nat.size 1 + Nat.size 1) +
        (1 + (Nat.size 1 + 1) * (Nat.size 1 + 1)) := by
      simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next, Function.update_apply, hX']
    have k1 := sq_W1 X 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    have k2 := sq_W1 X (Nat.size 1) 0 0 (sq_sz (by omega)) (Nat.zero_le _) (Nat.zero_le _)
    have k3 := sq_W1 X (Nat.size X) (Nat.size 1) (Nat.size (X + 1)) (sq_sz (by omega))
      (sq_sz (by omega)) (sq_sz (by omega))
    have k4 := sq_W1 X (Nat.size 0) (Nat.size 1) (Nat.size 1) (sq_sz (by omega))
      (sq_sz (by omega)) (sq_sz (by omega))
    have k5 := sq_W2 X (Nat.size 1) (Nat.size 1) (sq_sz (by omega)) (sq_sz (by omega))
    have hI : SqInv X c c5 0 := by
      have hgen : ∀ i, i / 100 ≠ 13 → c5.N i = c.N i := by
        intro i hi
        rw [e5N]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, hgen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [e5N, Function.update_apply, hX']
      · simp [e5N, Function.update_apply]
      · simp [e5N, Function.update_apply]
      · simp [e5N, Function.update_apply]
      · simp [e5N, Function.update_apply]
      · simp [e5N, Function.update_apply]
      · simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next]
      · simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next]
      · simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next]
      · simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next]
      · simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next]
      · simp [hc5, hc4, hc3, hc2, hc1, exec, Config.charge, Config.next]
      · omega
      · omega
    obtain ⟨c', hd, hf⟩ := sq_loop O X c (Nat.sqrt X - 0) 0 c5 rfl hI
    have hins : ∀ (i : Instr), (∀ d, i ≠ .flip d) → ∀ c, DExec O noExt (.ins i) c
        (exec O (fun _ => false) noExt c i) := fun i hi c => DExec.ins i c hi
    have hD : DExec O noExt sqrtCode c c' :=
      DExec.seq _ _ _ _ _ (hins _ (by intro d; simp) _)
        (DExec.seq _ _ _ _ _ (hins _ (by intro d; simp) _)
          (DExec.seq _ _ _ _ _ (hins _ (by intro d; simp) _)
            (DExec.seq _ _ _ _ _ (hins _ (by intro d; simp) _)
              (DExec.seq _ _ _ _ _ (hins _ (by intro d; simp) _) hd))))
    obtain ⟨hout, hN, hL, hA, hLm, hNm, hAm, hr, hb, hw⟩ := hf
    refine ⟨c', hD, ⟨?_, ?_, hr⟩, ⟨hLm, hNm, hAm⟩, hout, ?_, ?_⟩
    · intro i hi _
      exact hN i (by simpa using hi)
    · intro i _
      exact ⟨by rw [hL], by rw [hA]⟩
    · exact hw
    · show c'.bit ≤ c.bit + sqC X
      omega

end HCLS

end


