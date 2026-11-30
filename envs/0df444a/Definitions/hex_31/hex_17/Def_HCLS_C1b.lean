-- Prove2me | Definitions.hex_31.hex_17.Def_HCLS_C1b
-- name    : HCLS_C1b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:37:38.442868+00:00
-- url     : https://prove2.me/theorems/31172763-a629-50d1-88d3-f275996b5f72
-- title:
--   HCLS library C1b: residual neighbors and Bernoulli sampling
-- statement:
--   Library unit for the hard-core local sampler (simplified rational factory): verified machine code computing the label-sorted residual neighbors of a frame vertex, and a lazy binary-expansion sampler for Bernoulli(p/q).
-- source:
--   Library for: Thomas Chen, Perfect Local Sampling and Subquadratic Counting below the Hard-Core Uniqueness Threshold, STOC 2027 submission #462, Theorem 1 (simplified rational-coefficient factory).

import Definitions.hex_91.hex_4e.Def_HCLS_B2

section
namespace HCLS
open HardCoreLocalSampling.Local

abbrev rsN0 : ℕ := 200
abbrev rsN1 : ℕ := 201
abbrev rsND : ℕ := 202
abbrev rsST : ℕ := 203
abbrev rsST2 : ℕ := 204
abbrev rsAI : ℕ := 200
abbrev rsAB : ℕ := 201
abbrev rsAB1 : ℕ := 202
abbrev rsAE : ℕ := 203
abbrev rsAQ : ℕ := 204
abbrev rsAT : ℕ := 205
abbrev rsLX : ℕ := 200
abbrev rsLW : ℕ := 201
abbrev rsLT : ℕ := 202

def rsShift : Stmt :=
  .ite (.ajeq rsAQ rsAB1) (.ins (.nconst rsST2 1))
    (.seq (.ins (.acopy rsAT rsAQ)) (.seq (.ins (.adec rsAT)) (.seq (.ins (.lload rsLT rsAT))
      (.ite (.ljlt rsLW rsLT) (.seq (.ins (.lstore rsAQ rsLT)) (.ins (.adec rsAQ)))
        (.ins (.nconst rsST2 1))))))

def rsInsert : Stmt :=
  .seq (.ins (.acopy rsAQ rsAE)) (.seq (.ins (.nconst rsST2 0)) (.seq (.loop (.njz rsST2) rsShift)
    (.seq (.ins (.lstore rsAQ rsLW)) (.seq (.ins (.ainc rsAE)) (.ins (.add rsND rsND rONE))))))

def rsFound (memb : Stmt) : Stmt :=
  .seq (.ins (.lcopy (blk bMemb 0) rsLW)) (.seq (.ins (.ncopy (blk bMemb 0) rsN0)) (.seq memb
    (.seq (.ite (.njz (blk bMemb 1)) rsInsert .skip) (.ins (.ainc rsAI)))))

def rsBody (memb : Stmt) : Stmt := .nbr rsLW rsLX rsAI (rsFound memb) (.ins (.nconst rsST 1))

def rsInit : Stmt :=
  .seq (.ins (.mul rsN1 rFS rsN0)) (.seq (.ins (.n2a rsAB rsN1)) (.seq (.ins (.lload rsLX rsAB))
    (.seq (.ins (.acopy rsAB1 rsAB)) (.seq (.ins (.ainc rsAB1)) (.seq (.ins (.acopy rsAE rsAB1))
      (.seq (.ins (.nconst rsND 0)) (.seq (.ins (.nconst rsST 0)) (.ins (.azero rsAI)))))))))

def residCode (memb : Stmt) : Stmt :=
  .seq rsInit (.seq (.loop (.njz rsST) (rsBody memb)) (.ins (.nstore rsAB rsND)))

theorem rs_loop {O : Oracle} {ξ : ℕ → ℕ → Bool} (C : Cond) (s : Stmt) (P : ℕ → Config → Prop)
    (hstep : ∀ n c, P n c → C.holds c = true →
      ∃ m c₁, m < n ∧ DExec O ξ s (C.after c) c₁ ∧ P m (jmpC c₁)) :
    ∀ n c, P n c → ∃ m c₂, P m c₂ ∧ C.holds c₂ = false ∧
      DExec O ξ (.loop C s) c (jmpC (C.after c₂)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc
    cases hC : C.holds c with
    | false => exact ⟨n, c, hc, hC, DExec.loopF C s c hC⟩
    | true =>
      obtain ⟨m, c₁, hm, hd, hP⟩ := hstep n c hc hC
      obtain ⟨m', c₂, hP2, hC2, hd2⟩ := ih m hm _ hP
      exact ⟨m', c₂, hP2, hC2, DExec.loopT C s c c₁ _ hC hd hd2⟩

theorem rs_ins {O : Oracle} {ξ : ℕ → ℕ → Bool} (i : Instr) (hi : ∀ d, i ≠ .flip d) (c : Config) :
    DExec O ξ (.ins i) c (exec O (fun _ => false) ξ c i) := DExec.ins i c hi

theorem rs_sz_le (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 (Nat.lt_two_pow_self)

theorem rs_szM {n M : ℕ} (h : n ≤ M) : Nat.size n ≤ M := (rs_sz_le n).trans h

def fillL (L0 : ℕ → ℕ) (b : ℕ) (l : List ℕ) : ℕ → ℕ :=
  fun a => if b ≤ a ∧ a < b + l.length then l.getD (a - b) 0 else L0 a

theorem fillL_read (L0 : ℕ → ℕ) (b : ℕ) (l : List ℕ) (q : ℕ) (hq : q < l.length) :
    fillL L0 b l (b + q) = l[q] := by
  simp [fillL, hq]

theorem fillL_out (L0 : ℕ → ℕ) (b : ℕ) (l : List ℕ) (a : ℕ) (ha : a < b ∨ b + l.length ≤ a) :
    fillL L0 b l a = L0 a := by
  simp only [fillL]; rw [if_neg]; omega

theorem fillL_update (L0 : ℕ → ℕ) (b : ℕ) (l : List ℕ) (q v : ℕ) (hq : q < l.length) :
    Function.update (fillL L0 b l) (b + q) v = fillL L0 b (l.set q v) := by
  funext a
  by_cases ha : a = b + q
  · subst ha; simp [fillL, hq]
  · rw [Function.update_of_ne ha]
    simp only [fillL, List.length_set]
    split_ifs with h1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_set_ne (by omega)]
    · rfl

theorem fillL_snoc (L0 : ℕ → ℕ) (b : ℕ) (l : List ℕ) :
    fillL L0 b l = fillL L0 b (l ++ [L0 (b + l.length)]) := by
  funext a
  simp only [fillL, List.length_append, List.length_singleton]
  by_cases h1 : b ≤ a ∧ a < b + l.length
  · rw [if_pos h1, if_pos (by omega), List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left]
  · rw [if_neg h1]
    by_cases h2 : a = b + l.length
    · subst h2; rw [if_pos (by omega)]; simp
    · rw [if_neg (by omega)]

def rsEx (nN aN lN : List ℕ) (c c' : Config) : Prop :=
  (∀ r, r ∉ nN → c'.N r = c.N r) ∧ (∀ r, r ∉ aN → c'.A r = c.A r) ∧
  (∀ r, r ∉ lN → c'.L r = c.L r) ∧ c'.Nm = c.Nm ∧ c'.Am = c.Am ∧ c'.result = c.result

theorem rs_list_shift (sl : List ℕ) (q h : ℕ) (hq0 : 0 < q) (hq : q ≤ sl.length) :
    (sl.take q ++ h :: sl.drop q).set q (sl[q - 1]'(by omega)) =
      sl.take (q - 1) ++ sl[q - 1]'(by omega) :: sl.drop (q - 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hlt : p < sl.length := by omega
  rw [List.set_append_right _ _ (by simp <;> omega)]
  simp [List.length_take, Nat.min_eq_left (by omega : p + 1 ≤ sl.length)]
  rw [List.take_succ_eq_append_getElem hlt]
  simp only [List.append_assoc, List.singleton_append]

theorem rs_list_get (sl : List ℕ) (q h : ℕ) (hq0 : 0 < q) (hq : q ≤ sl.length) :
    (sl.take q ++ h :: sl.drop q)[q - 1]'(by simp; omega) = sl[q - 1]'(by omega) := by
  rw [List.getElem_append_left (by simp; omega)]
  simp

theorem rs_list_set (sl : List ℕ) (q h w : ℕ) (hq : q ≤ sl.length) :
    (sl.take q ++ h :: sl.drop q).set q w = sl.take q ++ w :: sl.drop q := by
  rw [List.set_append_right _ _ (by simp <;> omega)]
  simp [List.length_take, Nat.min_eq_left hq]

section Shift
variable {O : Oracle} {ξ : ℕ → ℕ → Bool}

theorem rs_shift_step (c : Config) (q h : ℕ) (L0 : ℕ → ℕ) (B : ℕ) (sl : List ℕ) (w lb M : ℕ)
    (hq : q ≤ sl.length) (hQ : c.A rsAQ = B + 1 + q) (hB1 : c.A rsAB1 = B + 1) (hW : c.L rsLW = w)
    (hLm : c.Lm = fillL L0 (B + 1) (sl.take q ++ h :: sl.drop q)) (hlab : LabOK lb c)
    (hM : B + 1 + sl.length ≤ M) (hst : c.N rsST2 = 0) :
    ∃ c₁, DExec O ξ rsShift ((Cond.njz rsST2).after c) c₁ ∧ rsEx [rsST2] [rsAQ, rsAT] [rsLT] c c₁ ∧
      c₁.word ≤ c.word + 12 * (3 + 2 * M) ∧ c₁.bit ≤ c.bit + 12 * (3 + 2 * M + 2 * lb) ∧
      ((q = 0 ∧ c₁.N rsST2 = 1 ∧ c₁.A rsAQ = c.A rsAQ ∧ c₁.Lm = c.Lm) ∨
       (∃ hq0 : 0 < q, w < sl[q - 1]'(by omega) ∧ c₁.N rsST2 = 0 ∧ c₁.A rsAQ = B + 1 + (q - 1) ∧
          c₁.Lm = fillL L0 (B + 1) (sl.take (q - 1) ++ sl[q - 1]'(by omega) :: sl.drop (q - 1))) ∨
       (∃ hq0 : 0 < q, ¬ w < sl[q - 1]'(by omega) ∧ c₁.N rsST2 = 1 ∧ c₁.A rsAQ = c.A rsAQ ∧
          c₁.Lm = c.Lm)) := by
  have hszQ : sz (c.A rsAQ) ≤ M := rs_szM (by omega)
  have hszB1 : sz (c.A rsAB1) ≤ M := rs_szM (by omega)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have hC : (Cond.ajeq rsAQ rsAB1).holds ((Cond.njz rsST2).after c) = true := by
      simp [Cond.holds, Cond.after, Config.charge, hQ, hB1]
    refine ⟨_, DExec.iteT _ _ _ _ _ hC (rs_ins _ (by intro _ h; cases h) _), ?_⟩
    simp only [rsEx, exec, Cond.after, Config.charge, Config.next, Cond.cw, Cond.cb, hst]
    refine ⟨⟨fun r hr => ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp at hr; simp [Function.update_of_ne hr]
    · simp
    · simp; omega
    · simp; omega
    · left; simp
  · have hC : (Cond.ajeq rsAQ rsAB1).holds ((Cond.njz rsST2).after c) = false := by
      simp [Cond.holds, Cond.after, Config.charge, hQ, hB1]; omega
    have hlen : (sl.take q ++ h :: sl.drop q).length = sl.length + 1 := by
      simp [Nat.min_eq_left hq]; omega
    have hread : c.Lm (c.A rsAQ - 1) = sl[q - 1]'(by omega) := by
      rw [hLm, hQ, show B + 1 + q - 1 = (B + 1) + (q - 1) by omega,
        fillL_read _ _ _ _ (by rw [hlen]; omega), rs_list_get _ _ _ hq0 hq]
    have hlabW : sz w ≤ lb := hW ▸ hlab.1 rsLW
    have hlabT : sz (sl[q - 1]'(by omega)) ≤ lb := hread ▸ hlab.2 _
    have hszQ1 : sz (c.A rsAQ - 1) ≤ M := rs_szM (by omega)
    by_cases hlt : w < sl[q - 1]'(by omega)
    · refine ⟨_, DExec.iteF _ _ _ _ _ hC (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
        (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
        (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
        (DExec.iteT _ _ _ _ _ ?_ (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
          (rs_ins _ (by intro _ h; cases h) _)))))), ?_⟩
      · simp [Cond.holds, Cond.after, exec, Config.charge, Config.next, hread, hW, hlt]
      simp only [rsEx, exec, Cond.after, Config.charge, Config.next, Cond.cw, Cond.cb, hst, jmpC]
      refine ⟨⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp at hr; simp [Function.update_of_ne hr]
      · simp at hr; simp [Function.update_of_ne hr.1, Function.update_of_ne hr.2]
      · simp at hr; simp [Function.update_of_ne hr]
      · simp
      · simp [hread, hW]; omega
      · simp [hread, hW]; omega
      · right; left
        refine ⟨hq0, hlt, by simp [hst], by simp [hQ]; omega, ?_⟩
        simp only [Function.update_self, Function.update_of_ne (show rsLT ≠ rsLW by decide),
          Function.update_of_ne (show rsAT ≠ rsAQ by decide)]
        rw [hread, hLm, hQ, ← rs_list_shift _ _ h hq0 hq, ← fillL_update _ _ _ _ _ (by rw [hlen]; omega)]
        congr 1
    · refine ⟨_, DExec.iteF _ _ _ _ _ hC (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
        (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
        (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
        (DExec.iteF _ _ _ _ _ ?_ (rs_ins _ (by intro _ h; cases h) _))))), ?_⟩
      · simp [Cond.holds, Cond.after, exec, Config.charge, Config.next, hread, hW, hlt]
      simp only [rsEx, exec, Cond.after, Config.charge, Config.next, Cond.cw, Cond.cb, hst, jmpC]
      refine ⟨⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp at hr; simp [Function.update_of_ne hr]
      · simp at hr; simp [Function.update_of_ne hr.2]
      · simp at hr; simp [Function.update_of_ne hr]
      · simp
      · simp [hread, hW]; omega
      · simp [hread, hW]; omega
      · right; right
        exact ⟨hq0, hlt, by simp, by simp, by simp⟩

theorem rsEx_trans {nN aN lN : List ℕ} {c c' c'' : Config} (h1 : rsEx nN aN lN c c')
    (h2 : rsEx nN aN lN c' c'') : rsEx nN aN lN c c'' :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
    fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr), h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

theorem rs_cost_step {a b X : ℕ} (h : a + 1 ≤ b) : a * X + X ≤ b * X := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h

theorem rs_shift_loop {Δ lb : ℕ} (hO : OracleOK O Δ lb) (c : Config) (L0 : ℕ → ℕ) (B : ℕ)
    (sl : List ℕ) (w M : ℕ)
    (hQ : c.A rsAQ = B + 1 + sl.length) (hB1 : c.A rsAB1 = B + 1) (hW : c.L rsLW = w)
    (hLm : c.Lm = fillL L0 (B + 1) sl) (hlab : LabOK lb c)
    (hM : B + 1 + sl.length ≤ M) (hst : c.N rsST2 = 0) :
    ∃ c₂ q h, DExec O ξ (.loop (.njz rsST2) rsShift) c (jmpC ((Cond.njz rsST2).after c₂)) ∧
      q ≤ sl.length ∧ c₂.A rsAQ = B + 1 + q ∧
      c₂.Lm = fillL L0 (B + 1) (sl.take q ++ h :: sl.drop q) ∧
      (∀ k (hk : k < sl.length), q ≤ k → w < sl[k]) ∧
      (q = 0 ∨ 0 < q ∧ ¬ w < sl.getD (q - 1) 0) ∧ c₂.N rsST2 = 1 ∧
      rsEx [rsST2] [rsAQ, rsAT] [rsLT] c c₂ ∧ LabOK lb c₂ ∧
      c₂.word ≤ c.word + (2 * sl.length + 1) * (13 * (3 + 2 * M)) ∧
      c₂.bit ≤ c.bit + (2 * sl.length + 1) * (13 * (3 + 2 * M + 2 * lb)) := by
  let P : ℕ → Config → Prop := fun n c' => ∃ q h, n = 2 * q + (if c'.N rsST2 = 0 then 1 else 0) ∧
      q ≤ sl.length ∧ c'.A rsAQ = B + 1 + q ∧
      c'.Lm = fillL L0 (B + 1) (sl.take q ++ h :: sl.drop q) ∧
      (∀ k (hk : k < sl.length), q ≤ k → w < sl[k]) ∧
      (c'.N rsST2 = 0 ∨ (c'.N rsST2 = 1 ∧ (q = 0 ∨ 0 < q ∧ ¬ w < sl.getD (q - 1) 0))) ∧
      rsEx [rsST2] [rsAQ, rsAT] [rsLT] c c' ∧ LabOK lb c' ∧ n ≤ 2 * sl.length + 1 ∧
      c'.word ≤ c.word + (2 * sl.length + 1 - n) * (13 * (3 + 2 * M)) ∧
      c'.bit ≤ c.bit + (2 * sl.length + 1 - n) * (13 * (3 + 2 * M + 2 * lb))
  have hstep : ∀ n c', P n c' → (Cond.njz rsST2).holds c' = true →
      ∃ m c₁, m < n ∧ DExec O ξ rsShift ((Cond.njz rsST2).after c') c₁ ∧ P m (jmpC c₁) := by
    rintro n c' ⟨q, h, rfl, hq, hQ', hLm', hgt, hst', hex, hlab', hn, hw', hb'⟩ hC
    have h0 : c'.N rsST2 = 0 := by simpa [Cond.holds] using hC
    obtain ⟨c₁, hd, hex1, hw1, hb1, hcase⟩ := rs_shift_step (O := O) (ξ := ξ) c' q h L0 B sl w lb M hq
      hQ' ((hex.2.1 rsAB1 (by decide)).trans hB1) ((hex.2.2.1 rsLW (by decide)).trans hW) hLm'
      hlab' hM h0
    have hlab1 : LabOK lb c₁ := LabOK_DExec hO hd hlab'
    have hexj : rsEx [rsST2] [rsAQ, rsAT] [rsLT] c (jmpC c₁) :=
      rsEx_trans hex (rsEx_trans (c' := c₁) (by
        refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
        · exact hex1.1 r hr
        · exact hex1.2.1 r hr
        · exact hex1.2.2.1 r hr
        · exact hex1.2.2.2.1
        · exact hex1.2.2.2.2.1
        · exact hex1.2.2.2.2.2) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩)
    simp only [h0, if_true] at hw' hb' hn ⊢
    rcases hcase with ⟨rfl, hs1, hq1, hL1⟩ | ⟨hq0, hlt, hs1, hq1, hL1⟩ | ⟨hq0, hlt, hs1, hq1, hL1⟩
    · refine ⟨0, c₁, by omega, hd, 0, h, by simp [jmpC, Config.charge, hs1], Nat.zero_le _,
        by simp [jmpC, Config.charge, hq1, hQ'], by simp [jmpC, Config.charge, hL1, hLm'], hgt,
        Or.inr ⟨by simp [jmpC, Config.charge, hs1], Or.inl rfl⟩, hexj, hlab1, by omega, ?_, ?_⟩
      · simp only [jmpC, Config.charge]
        have := rs_cost_step (X := 13 * (3 + 2 * M)) (show 2 * sl.length + 1 - (2 * 0 + 1) + 1 ≤ 2 * sl.length + 1 - 0 by omega)
        omega
      · simp only [jmpC, Config.charge]
        have := rs_cost_step (X := 13 * (3 + 2 * M + 2 * lb)) (show 2 * sl.length + 1 - (2 * 0 + 1) + 1 ≤ 2 * sl.length + 1 - 0 by omega)
        omega
    · refine ⟨2 * (q - 1) + 1, c₁, by omega, hd, q - 1, sl[q - 1]'(by omega),
        by simp [jmpC, Config.charge, hs1], by omega,
        by simp [jmpC, Config.charge, hq1], by simp [jmpC, Config.charge, hL1], ?_,
        Or.inl (by simp [jmpC, Config.charge, hs1]), hexj, hlab1, by omega, ?_, ?_⟩
      · intro k hk hqk
        rcases Nat.eq_or_lt_of_le hqk with e | e
        · subst e; exact hlt
        · exact hgt k hk (by omega)
      · simp only [jmpC, Config.charge]
        have := rs_cost_step (X := 13 * (3 + 2 * M)) (show 2 * sl.length + 1 - (2 * q + 1) + 1 ≤ 2 * sl.length + 1 - (2 * (q - 1) + 1) by omega)
        omega
      · simp only [jmpC, Config.charge]
        have := rs_cost_step (X := 13 * (3 + 2 * M + 2 * lb)) (show 2 * sl.length + 1 - (2 * q + 1) + 1 ≤ 2 * sl.length + 1 - (2 * (q - 1) + 1) by omega)
        omega
    · refine ⟨2 * q, c₁, by omega, hd, q, h,
        by simp [jmpC, Config.charge, hs1], hq,
        by simp [jmpC, Config.charge, hq1, hQ'], by simp [jmpC, Config.charge, hL1, hLm'], hgt,
        Or.inr ⟨by simp [jmpC, Config.charge, hs1], Or.inr ⟨hq0, by rwa [List.getD_eq_getElem _ _ (by omega)]⟩⟩, hexj, hlab1, by omega, ?_, ?_⟩
      · simp only [jmpC, Config.charge]
        have := rs_cost_step (X := 13 * (3 + 2 * M)) (show 2 * sl.length + 1 - (2 * q + 1) + 1 ≤ 2 * sl.length + 1 - 2 * q by omega)
        omega
      · simp only [jmpC, Config.charge]
        have := rs_cost_step (X := 13 * (3 + 2 * M + 2 * lb)) (show 2 * sl.length + 1 - (2 * q + 1) + 1 ≤ 2 * sl.length + 1 - 2 * q by omega)
        omega
  have hP0 : P (2 * sl.length + 1) c := by
    refine ⟨sl.length, L0 (B + 1 + sl.length), by simp [hst], le_refl _, hQ, ?_, ?_, Or.inl hst,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, hlab, le_refl _, by simp, by simp⟩
    · rw [hLm, fillL_snoc]; simp
    · intro k hk hk'; omega
  obtain ⟨m, c₂, ⟨q, h, hm, hq, hQ2, hL2, hgt, hst2, hex2, hlab2, hn2, hw2, hb2⟩, hC2, hd⟩ :=
    rs_loop (O := O) (ξ := ξ) _ _ P hstep _ c hP0
  have hne : c₂.N rsST2 ≠ 0 := by simpa [Cond.holds] using hC2
  rcases hst2 with h0 | ⟨h1, hq'⟩
  · exact absurd h0 hne
  refine ⟨c₂, q, h, hd, hq, hQ2, hL2, hgt, hq', h1, hex2, hlab2, ?_, ?_⟩
  · calc c₂.word ≤ c.word + (2 * sl.length + 1 - m) * (13 * (3 + 2 * M)) := hw2
      _ ≤ _ := by gcongr; omega
  · calc c₂.bit ≤ c.bit + (2 * sl.length + 1 - m) * (13 * (3 + 2 * M + 2 * lb)) := hb2
      _ ≤ _ := by gcongr; omega

theorem rs_insert_sorted (sl : List ℕ) (q w : ℕ) (hs : sl.Pairwise (· ≤ ·)) (hq : q ≤ sl.length)
    (hgt : ∀ k (hk : k < sl.length), q ≤ k → w < sl[k])
    (hle : q = 0 ∨ (0 < q ∧ ¬ w < sl.getD (q - 1) 0)) :
    (sl.take q ++ w :: sl.drop q).Pairwise (· ≤ ·) := by
  have hi := List.pairwise_iff_getElem.1 hs
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨hs.sublist (List.take_sublist _ _), ⟨?_, hs.sublist (List.drop_sublist _ _)⟩, ?_⟩
  · intro b hb
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hb
    simp only [List.getElem_drop]
    simp only [List.length_drop] at hi'
    exact le_of_lt (hgt _ (by omega) (by omega))
  · intro a ha b hb
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hi'
    simp only [List.getElem_take]
    rcases List.mem_cons.1 hb with rfl | hb
    · rcases hle with h0 | ⟨hq0, hle⟩
      · omega
      · rw [List.getD_eq_getElem _ _ (by omega)] at hle
        refine le_trans ?_ (not_lt.1 hle)
        rcases Nat.lt_or_ge i (q - 1) with h | h
        · exact hi _ _ _ _ h
        · have e : i = q - 1 := by omega
          simp [e]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      simp only [List.getElem_drop]
      simp only [List.length_drop] at hk
      exact hi _ _ _ _ (by omega)

theorem rs_insert {Δ lb : ℕ} (hO : OracleOK O Δ lb) (c : Config) (L0 : ℕ → ℕ) (B : ℕ)
    (sl : List ℕ) (w M : ℕ)
    (hE : c.A rsAE = B + 1 + sl.length) (hB1 : c.A rsAB1 = B + 1) (hW : c.L rsLW = w)
    (hLm : c.Lm = fillL L0 (B + 1) sl) (hlab : LabOK lb c) (hs : sl.Pairwise (· ≤ ·))
    (hND : c.N rsND = sl.length) (hone : c.N rONE = 1)
    (hM : B + 2 + sl.length ≤ M) :
    ∃ c' sl', DExec O ξ rsInsert c c' ∧ List.Perm sl' (w :: sl) ∧ sl'.Pairwise (· ≤ ·) ∧
      sl'.length = sl.length + 1 ∧ c'.Lm = fillL L0 (B + 1) sl' ∧
      c'.A rsAE = B + 1 + sl'.length ∧ c'.N rsND = sl'.length ∧
      rsEx [rsST2, rsND] [rsAQ, rsAT, rsAE] [rsLT] c c' ∧ LabOK lb c' ∧
      c'.word ≤ c.word + (2 * sl.length + 1) * (13 * (3 + 2 * M)) + 10 * (3 + 2 * M) ∧
      c'.bit ≤ c.bit + (2 * sl.length + 1) * (13 * (3 + 2 * M + 2 * lb)) + 10 * (3 + 2 * M + 2 * lb) := by
  set c1 := exec O (fun _ => false) ξ c (.acopy rsAQ rsAE) with hc1
  set c2 := exec O (fun _ => false) ξ c1 (.nconst rsST2 0) with hc2
  obtain ⟨d2, q, h, hloop, hq, hQ2, hL2, hgt, hle, hst2, hex2, hlab2, hw2, hb2⟩ :=
    rs_shift_loop (O := O) (ξ := ξ) hO c2 L0 B sl w M (by simp [c2, c1, exec, Config.charge, Config.next, hE])
      (by simp [c2, c1, exec, Config.charge, Config.next, hB1])
      (by simp [c2, c1, exec, Config.charge, Config.next, hW])
      (by simp [c2, c1, exec, Config.charge, Config.next, hLm]) hlab (by omega)
      (by simp [c2, c1, exec, Config.charge, Config.next])
  set c3 := jmpC ((Cond.njz rsST2).after d2) with hc3
  refine ⟨_, sl.take q ++ w :: sl.drop q,
    DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
      (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
      (DExec.seq _ _ _ _ _ hloop
      (DExec.seq _ _ _ _ _ (rs_ins (.lstore rsAQ rsLW) (by intro _ h; cases h) _)
      (DExec.seq _ _ _ _ _ (rs_ins (.ainc rsAE) (by intro _ h; cases h) _)
        (rs_ins (.add rsND rsND rONE) (by intro _ h; cases h) _))))), ?_⟩
  have hlen : (sl.take q ++ w :: sl.drop q).length = sl.length + 1 := by
    simp [Nat.min_eq_left hq]; omega
  have hW2 : d2.L rsLW = w := (hex2.2.2.1 rsLW (by decide)).trans (by simp [c2, c1, exec, Config.charge, Config.next, hW])
  have hE2 : d2.A rsAE = B + 1 + sl.length := (hex2.2.1 rsAE (by decide)).trans (by simp [c2, c1, exec, Config.charge, Config.next, hE])
  have hND2 : d2.N rsND = sl.length := (hex2.1 rsND (by decide)).trans (by simp [c2, c1, exec, Config.charge, Config.next, hND])
  have hone2 : d2.N rONE = 1 := (hex2.1 rONE (by decide)).trans (by simp [c2, c1, exec, Config.charge, Config.next, hone])
  have hlw : sz w ≤ lb := hW2 ▸ hlab2.1 rsLW
  have hszQ : sz (B + 1 + q) ≤ M := rs_szM (by omega)
  have hszE : sz (B + 1 + sl.length) ≤ M := rs_szM (by omega)
  have hszN : sz (sl.length) ≤ M := rs_szM (by omega)
  have hszN1 : sz (sl.length + 1) ≤ M := rs_szM (by omega)
  have hsz1 : sz 1 ≤ 1 := by decide
  refine ⟨(List.perm_middle).trans (by rw [List.take_append_drop]), rs_insert_sorted sl q w hs hq hgt
    (by rcases hle with h0 | ⟨hq0, hl⟩; exact Or.inl h0; exact Or.inr ⟨hq0, hl⟩), hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [exec, Config.charge, Config.next, c3, jmpC, Cond.after]
    rw [hQ2, hW2, hL2, fillL_update _ _ _ _ _ (by rw [List.length_append, List.length_cons]; simp; omega), rs_list_set _ _ _ _ hq]
  · simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, hE2, hlen]; omega
  · simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, hND2, hone2, hlen]
  · have hex3 : rsEx [rsST2, rsND] [rsAQ, rsAT, rsAE] [rsLT] c d2 := by
      refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
      · simp at hr
        rw [hex2.1 r (by simp; omega)]; simp [c2, c1, exec, Config.charge, Config.next, Function.update_of_ne hr.1]
      · simp at hr
        rw [hex2.2.1 r (by simp; omega)]; simp [c2, c1, exec, Config.charge, Config.next, Function.update_of_ne hr.1]
      · rw [hex2.2.2.1 r hr]; simp [c2, c1, exec, Config.charge, Config.next]
      · rw [hex2.2.2.2.1]; simp [c2, c1, exec, Config.charge, Config.next]
      · rw [hex2.2.2.2.2.1]; simp [c2, c1, exec, Config.charge, Config.next]
      · rw [hex2.2.2.2.2.2]; simp [c2, c1, exec, Config.charge, Config.next]
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
    · simp at hr; simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, Function.update_of_ne hr.2, hex3.1 r (by simp; omega)]
    · simp at hr; simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, Function.update_of_ne hr.2.2, hex3.2.1 r (by simp; omega)]
    · simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, hex3.2.2.1 r hr]
    · simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, hex3.2.2.2.1]
    · simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, hex3.2.2.2.2.1]
    · simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, hex3.2.2.2.2.2]
  · exact LabOK_DExec hO (DExec.seq _ _ _ _ _ (rs_ins (.lstore rsAQ rsLW) (by intro _ h; cases h) _)
      (DExec.seq _ _ _ _ _ (rs_ins (.ainc rsAE) (by intro _ h; cases h) _)
        (rs_ins (.add rsND rsND rONE) (by intro _ h; cases h) _))) (ξ := ξ) hlab2
  · have hc2w : c2.word = c.word + 2 := by simp [c2, c1, exec, Config.charge, Config.next]
    simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, Cond.cw, hQ2, hW2, hE2, hND2,
      hone2, hst2]
    rw [hc2w] at hw2
    omega
  · have hc2b : c2.bit = c.bit + (1 + sz (B + 1 + sl.length)) + 1 := by
      simp [c2, c1, exec, Config.charge, Config.next, hE]
    simp [exec, Config.charge, Config.next, c3, jmpC, Cond.after, Cond.cb, hQ2, hW2, hE2, hND2,
      hone2, hst2]
    rw [hc2b] at hb2
    omega

end Shift

theorem rf_trans {bs : List ℕ} {c c' c'' : Config} (h1 : RegFrame bs [] c c')
    (h2 : RegFrame bs [] c' c'') : RegFrame bs [] c c'' :=
  ⟨fun i hi hg => (h2.1 i hi hg).trans (h1.1 i hi hg),
    fun i hi => ⟨(h2.2.1 i hi).1.trans (h1.2.1 i hi).1, (h2.2.1 i hi).2.trans (h1.2.1 i hi).2⟩,
    h2.2.2.trans h1.2.2⟩

theorem rf_N {bs : List ℕ} {c c' : Config} (d v : ℕ) (hd : d / 100 ∈ bs)
    (hN : c'.N = Function.update c.N d v) (hL : c'.L = c.L) (hA : c'.A = c.A)
    (hr : c'.result = c.result) : RegFrame bs [] c c' := by
  refine ⟨fun i hi _ => ?_, fun i _ => ⟨by rw [hL], by rw [hA]⟩, hr⟩
  rw [hN, Function.update_of_ne]; rintro rfl; exact hi hd

theorem rf_L {bs : List ℕ} {c c' : Config} (d v : ℕ) (hd : d / 100 ∈ bs)
    (hN : c'.N = c.N) (hL : c'.L = Function.update c.L d v) (hA : c'.A = c.A)
    (hr : c'.result = c.result) : RegFrame bs [] c c' := by
  refine ⟨fun i _ _ => by rw [hN], fun i hi => ⟨?_, by rw [hA]⟩, hr⟩
  rw [hL, Function.update_of_ne]; rintro rfl; exact hi hd

theorem rf_A {bs : List ℕ} {c c' : Config} (d v : ℕ) (hd : d / 100 ∈ bs)
    (hN : c'.N = c.N) (hL : c'.L = c.L) (hA : c'.A = Function.update c.A d v)
    (hr : c'.result = c.result) : RegFrame bs [] c c' := by
  refine ⟨fun i _ _ => by rw [hN], fun i hi => ⟨by rw [hL], ?_⟩, hr⟩
  rw [hA, Function.update_of_ne]; rintro rfl; exact hi hd

theorem rf_same {bs : List ℕ} {c c' : Config}
    (hN : c'.N = c.N) (hL : c'.L = c.L) (hA : c'.A = c.A)
    (hr : c'.result = c.result) : RegFrame bs [] c c' :=
  ⟨fun i _ _ => by rw [hN], fun i _ => ⟨by rw [hL], by rw [hA]⟩, hr⟩

theorem rf_sub {bs bs' : List ℕ} {c c' : Config} (h : RegFrame bs [] c c')
    (hsub : ∀ b ∈ bs, b ∈ bs') : RegFrame bs' [] c c' :=
  ⟨fun i hi hg => h.1 i (fun hb => hi (hsub _ hb)) hg, fun i hi => h.2.1 i (fun hb => hi (hsub _ hb)),
    h.2.2⟩

theorem rs_params {Δ : ℕ} {lam : ℚ} {c c' : Config} (h : ParamsOK Δ lam c)
    (hN : ∀ r, r < 100 → c'.N r = c.N r) : ParamsOK Δ lam c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hN _ (by decide)]; assumption)

theorem rs_frCtx_eq (Δ : ℕ) (c c' : Config) (j : ℕ) (hcur : frCur Δ c j ≤ Δ + 1)
    (hmem : ∀ a, a < fb Δ (j + 1) → c'.Lm a = c.Lm a ∧ c'.Nm a = c.Nm a) :
    frCtx Δ c' j = frCtx Δ c j := by
  have hfb : fb Δ (j + 1) = fb Δ j + (4 * Δ + 8) := by simp [fb, fsz]; ring
  have hc : frCur Δ c' j = frCur Δ c j := (hmem _ (by simp [hfb, oCur])).2
  have hv : frV Δ c' j = frV Δ c j := (hmem _ (by simp [hfb])).1
  simp only [frCtx, hc, hv]
  split_ifs
  · rfl
  · congr 1
    apply List.map_congr_left
    intro i hi
    simp at hi
    exact (hmem _ (by omega)).1

theorem rs_ctx_eq (Δ : ℕ) (c c' : Config) (t : ℕ) (hcur : ∀ j' < t, frCur Δ c j' ≤ Δ + 1)
    (hmem : ∀ a, a < fb Δ t → c'.Lm a = c.Lm a ∧ c'.Nm a = c.Nm a) :
    ctxOf Δ c' t = ctxOf Δ c t := by
  unfold ctxOf
  apply List.flatMap_congr
  intro j hj
  simp at hj
  apply rs_frCtx_eq Δ c c' j (hcur j hj)
  intro a ha
  apply hmem
  have : fb Δ (j + 1) ≤ fb Δ t := Nat.mul_le_mul_left _ (by omega)
  omega

theorem rs_none_ge {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (x : ℕ) :
    ∀ t, Δ ≤ t → O.neighbor x t = none := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hO.2.1 x
  | succ t _ ih => exact hO.1 x t ih

theorem rs_adjO {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) (x i : ℕ)
    (hsome : ∀ t < i, (O.neighbor x t).isSome) (hnone : O.neighbor x i = none) :
    adjO O (Δ + 1) x = (List.range i).filterMap (O.neighbor x) := by
  have hi : i ≤ Δ := by
    by_contra h
    have := hsome Δ (by omega)
    rw [rs_none_ge hO x Δ le_rfl] at this
    simp at this
  unfold adjO
  have hsplit : List.range (Δ + 1) = List.range i ++ (i :: (List.range (Δ - i)).map (fun t => i + 1 + t)) := by
    rw [show Δ + 1 = i + (1 + (Δ - i)) by omega, List.range_add, List.range_add]
    simp [List.range_one]
  rw [hsplit, List.map_append, List.takeWhile_append_of_pos]
  · simp [hnone, List.filterMap_map]
  · intro a ha
    simp at ha
    obtain ⟨t, ht, rfl⟩ := ha
    exact hsome t ht

theorem rs_lab_some {O : Oracle} {Δ lb : ℕ} (hO : OracleOK O Δ lb) {d x i u : ℕ} {c : Config}
    (hc : LabOK lb c) (hu : O.neighbor (c.L x) (c.A i) = some u) : LabOK lb (nbrSome d x i u c) := by
  refine ⟨fun r => ?_, fun a => hc.2 a⟩
  simp only [nbrSome, Config.charge, Function.update_apply]
  split_ifs
  · exact hO.2.2.1 _ _ _ hu
  · exact hc.1 r

def rsF (O : Oracle) (Δ : ℕ) (L : List ℕ) (x i : ℕ) : List ℕ :=
  ((List.range i).filterMap (O.neighbor x)).filter (fun w => !deletedO O Δ L w)

def rsInv (O : Oracle) (Δ lb : ℕ) (c₀ : Config) (j : ℕ) (i : ℕ) (sl : List ℕ) (c : Config) : Prop :=
  let B := fb Δ j
  let x := c₀.Lm B
  c.A rsAI = i ∧ (∀ t < i, (O.neighbor x t).isSome) ∧ i ≤ Δ ∧
  sl.Perm (rsF O Δ (ctxOf Δ c₀ j) x i) ∧ sl.Pairwise (· ≤ ·) ∧ sl.length ≤ i ∧
  c.Lm = fillL c₀.Lm (B + 1) sl ∧ c.A rsAE = B + 1 + sl.length ∧ c.N rsND = sl.length ∧
  c.A rsAB1 = B + 1 ∧ c.L rsLX = x ∧ c.N rsN0 = j ∧ c.A rsAB = B ∧
  RegFrame [bResid, bMemb] [] c₀ c ∧ c.Nm = c₀.Nm ∧ c.Am = c₀.Am ∧ LabOK lb c

theorem rsInv_jmp {O : Oracle} {Δ lb : ℕ} {c₀ : Config} {j i : ℕ} {sl : List ℕ} {c : Config}
    (h : rsInv O Δ lb c₀ j i sl c) : rsInv O Δ lb c₀ j i sl (jmpC c) := h

theorem rs_rsF_succ (O : Oracle) (Δ : ℕ) (L : List ℕ) (x i u : ℕ) (hu : O.neighbor x i = some u) :
    rsF O Δ L x (i + 1) = rsF O Δ L x i ++ (if deletedO O Δ L u then [] else [u]) := by
  simp only [rsF, List.range_succ, List.filterMap_append, List.filterMap_cons, hu,
    List.filterMap_nil, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

section Outer
variable {O : Oracle}

def RsMembOK (O : Oracle) (Δ lb : ℕ) (lam : ℚ) (memb : Stmt) (Km : ℕ) : Prop :=
  ∀ c, LabOK lb c → ParamsOK Δ lam c → (∀ j < c.N (blk bMemb 0), frCur Δ c j ≤ Δ + 1) →
    ∃ c', DExec O noExt memb c c' ∧ RegFrame [bMemb] [] c c' ∧ MemEq c c' ∧
      c'.N (blk bMemb 1) =
        (if deletedO O Δ (ctxOf Δ c (c.N (blk bMemb 0))) (c.L (blk bMemb 0)) then 1 else 0) ∧
      DCost c c' (Km * (c.N (blk bMemb 0) + 1) ^ 2) (Km * (lb + 1) * (c.N (blk bMemb 0) + 1) ^ 2)

theorem rs_outer_none {Δ lb : ℕ} (memb : Stmt) (c₀ : Config) (j M : ℕ) (hM : Δ ≤ M)
    (i : ℕ) (sl : List ℕ) (c : Config) (hI : rsInv O Δ lb c₀ j i sl c) (hst : c.N rsST = 0)
    (hnb : O.neighbor (c₀.Lm (fb Δ j)) i = none) :
    ∃ c₁, DExec O noExt (rsBody memb) ((Cond.njz rsST).after c) c₁ ∧
      c₁.word ≤ c.word + 4 ∧ c₁.bit ≤ c.bit + (4 + lb + M) ∧
      rsInv O Δ lb c₀ j i sl c₁ ∧ c₁.N rsST = 1 := by
  have hI' := hI
  obtain ⟨hAI, hsome, hiΔ, hperm, hsort, hlen, hLm, hAE, hND, hAB1, hLX, hN0, hAB, hRF, hNm, hAm,
    hlab⟩ := hI
  have hnb' : O.neighbor (((Cond.njz rsST).after c).L rsLX) (((Cond.njz rsST).after c).A rsAI) = none := by
    simpa [Cond.after, Config.charge, hLX, hAI] using hnb
  have h1 : sz (c.L rsLX) ≤ lb := hlab.1 rsLX
  have h2 : sz i ≤ M := rs_szM (by omega)
  refine ⟨_, DExec.nbrN _ _ _ _ _ _ _ hnb' (rs_ins _ (by intro _ h; cases h) _), ?_, ?_, ?_, ?_⟩
  · simp [exec, nbrNone, Cond.after, Cond.cw, Config.charge, Config.next, hst]
  · simp [exec, nbrNone, Cond.after, Cond.cb, Config.charge, Config.next, hst, hAI]
    omega
  · obtain ⟨hAI, hsome, hiΔ, hperm, hsort, hlen, hLm, hAE, hND, hAB1, hLX, hN0, hAB, hRF, hNm, hAm,
      hlab⟩ := hI'
    refine ⟨hAI, hsome, hiΔ, hperm, hsort, hlen, hLm, hAE, ?_, hAB1, hLX, ?_, hAB, ?_, hNm, hAm, hlab⟩
    · simpa [exec, nbrNone, Cond.after, Config.charge, Config.next] using hND
    · simpa [exec, nbrNone, Cond.after, Config.charge, Config.next] using hN0
    · refine rf_trans hRF (rf_N rsST 1 (by decide) rfl rfl rfl rfl)
  · simp [exec, nbrNone, Config.charge, Config.next, Cond.after]

theorem rs_rf_ex {nN aN lN : List ℕ} {c c' : Config} (hn : ∀ r ∈ nN, r / 100 = 2)
    (ha : ∀ r ∈ aN, r / 100 = 2) (hl : ∀ r ∈ lN, r / 100 = 2) (h : rsEx nN aN lN c c') :
    RegFrame [bResid, bMemb] [] c c' := by
  refine ⟨fun r hr _ => h.1 r (fun hm => hr (by simp [hn r hm])), fun r hr =>
    ⟨h.2.2.1 r (fun hm => hr (by simp [hl r hm])), h.2.1 r (fun hm => hr (by simp [ha r hm]))⟩,
    h.2.2.2.2.2⟩

theorem rs_pre {ξ : ℕ → ℕ → Bool} (c : Config) (u : ℕ) :
    ∃ cC : Config, (∀ (S : Stmt) c', DExec O ξ S cC c' →
      DExec O ξ (.seq (.ins (.lcopy (blk bMemb 0) rsLW)) (.seq (.ins (.ncopy (blk bMemb 0) rsN0)) S))
        (nbrSome rsLW rsLX rsAI u ((Cond.njz rsST).after c)) c') ∧
      cC.L = Function.update (Function.update c.L rsLW u) (blk bMemb 0) u ∧
      cC.N = Function.update c.N (blk bMemb 0) (c.N rsN0) ∧ cC.A = c.A ∧ cC.Lm = c.Lm ∧
      cC.Nm = c.Nm ∧ cC.Am = c.Am ∧ cC.result = c.result ∧
      cC.word = c.word + (1 + sz (c.N rsST)) + 2 + (1 + sz (c.N rsN0)) ∧
      cC.bit = c.bit + (1 + sz (c.N rsST)) + (1 + sz (c.L rsLX) + sz (c.A rsAI) + sz u) +
        (1 + sz u) + (1 + sz (c.N rsN0)) := by
  refine ⟨exec O (fun _ => false) ξ (exec O (fun _ => false) ξ
    (nbrSome rsLW rsLX rsAI u ((Cond.njz rsST).after c)) (.lcopy (blk bMemb 0) rsLW))
      (.ncopy (blk bMemb 0) rsN0), fun S c' h =>
    DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
      (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _) h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp [exec, nbrSome, Cond.after, Cond.cw, Cond.cb, Config.charge, Config.next]) <;> (try omega)

theorem rs_outer_some {Δ lb : ℕ} {lam : ℚ} (hO : OracleOK O Δ lb) (memb : Stmt) (Km : ℕ)
    (hKm : RsMembOK O Δ lb lam memb Km) (c₀ : Config) (j M : ℕ) (hP0 : ParamsOK Δ lam c₀)
    (hcur : ∀ j' < j, frCur Δ c₀ j' ≤ Δ + 1) (hM : fb Δ j + Δ + j + 2 ≤ M)
    (i : ℕ) (sl : List ℕ) (c : Config) (hI : rsInv O Δ lb c₀ j i sl c) (hst : c.N rsST = 0)
    (u : ℕ) (hu : O.neighbor (c₀.Lm (fb Δ j)) i = some u) :
    ∃ c₁ sl', DExec O noExt (rsBody memb) ((Cond.njz rsST).after c) c₁ ∧
      c₁.word ≤ c.word + (Km * (j + 1) ^ 2 + (26 * Δ + 25) * (3 + 2 * M)) ∧
      c₁.bit ≤ c.bit + (Km * (lb + 1) * (j + 1) ^ 2 + (26 * Δ + 25) * (3 + 2 * M + 2 * lb)) ∧
      rsInv O Δ lb c₀ j (i + 1) sl' c₁ ∧ c₁.N rsST = 0 := by
  obtain ⟨hAI, hsome, hiΔ, hperm, hsort, hlen, hLm, hAE, hND, hAB1, hLX, hN0, hAB, hRF, hNm, hAm,
    hlab⟩ := hI
  have hiΔ' : i < Δ := by
    by_contra h
    rw [rs_none_ge hO _ i (by omega)] at hu
    simp at hu
  have hu' : O.neighbor (((Cond.njz rsST).after c).L rsLX) (((Cond.njz rsST).after c).A rsAI) =
      some u := by
    simpa [Cond.after, Config.charge, hLX, hAI] using hu
  have hszu : sz u ≤ lb := hO.2.2.1 _ _ _ hu
  have hszx : sz (c.L rsLX) ≤ lb := hlab.1 rsLX
  have hszi : sz i ≤ M := rs_szM (by omega)
  have hszj : sz j ≤ M := rs_szM (by omega)
  obtain ⟨cC, hdpre, hCL, hCN, hCA, hCLm, hCNm, hCAm, hCres, hCw, hCb⟩ := rs_pre (O := O) (ξ := noExt) c u
  rw [hst, hN0] at hCw
  have hsz0 : sz 0 = 0 := Nat.size_zero
  rw [hst, hN0, hAI] at hCb
  rw [hN0] at hCN

  have hlabC : LabOK lb cC := by
    refine ⟨fun r => ?_, fun a => by rw [hCLm]; exact hlab.2 a⟩
    rw [hCL]
    simp only [Function.update_apply]
    split_ifs
    · exact hszu
    · exact hszu
    · exact hlab.1 r
  have hN100 : cC.N (blk bMemb 0) = j := by rw [hCN]; simp
  have hL100 : cC.L (blk bMemb 0) = u := by rw [hCL]; simp
  have hPC : ParamsOK Δ lam cC := by
    apply rs_params hP0
    intro r hr
    rw [hCN, Function.update_of_ne (by simp only [blk, bMemb]; omega)]
    exact hRF.1 r (by simp [Nat.div_eq_of_lt hr]) (by simp)
  have hcurC : ∀ j' < cC.N (blk bMemb 0), frCur Δ cC j' ≤ Δ + 1 := by
    rw [hN100]
    intro j' hj'
    show cC.Nm _ ≤ _
    rw [hCNm, hNm]
    exact hcur j' hj'
  have hctx : ctxOf Δ cC j = ctxOf Δ c₀ j := by
    apply rs_ctx_eq Δ c₀ cC j hcur
    intro a ha
    refine ⟨?_, by rw [hCNm, hNm]⟩
    rw [hCLm, hLm, fillL_out _ _ _ _ (Or.inl (by omega))]
  obtain ⟨cD, hdD, hRFD, hMemD, hout, hcostD⟩ := hKm cC hlabC hPC hcurC
  rw [hN100, hL100, hctx] at hout
  rw [hN100] at hcostD
  have hlabD : LabOK lb cD := LabOK_DExec hO hdD hlabC
  have hDN : ∀ r, r / 100 = 2 → cD.N r = cC.N r := fun r hr => hRFD.1 r (by simp [hr]) (by simp)
  have hDL : ∀ r, r / 100 = 2 → cD.L r = cC.L r := fun r hr => (hRFD.2.1 r (by simp [hr])).1
  have hDA : ∀ r, r / 100 = 2 → cD.A r = cC.A r := fun r hr => (hRFD.2.1 r (by simp [hr])).2
  have hRFcC : RegFrame [bResid, bMemb] [] c cC := by
    refine ⟨fun r hr _ => ?_, fun r hr => ⟨?_, by rw [hCA]⟩, hCres⟩
    · rw [hCN, Function.update_of_ne]; rintro rfl; exact hr (by decide)
    · rw [hCL, Function.update_of_ne, Function.update_of_ne]
      · rintro rfl; exact hr (by decide)
      · rintro rfl; exact hr (by decide)
  have hRF0D : RegFrame [bResid, bMemb] [] c₀ cD :=
    rf_trans (rf_trans hRF hRFcC) (rf_sub hRFD (by decide))
  have hP_N14 : cD.N rONE = 1 := by
    rw [hRF0D.1 rONE (by decide) (by simp)]; exact hP0.2.1
  have hQ : (26 * Δ + 25) * (3 + 2 * M) = (2 * Δ + 1) * (13 * (3 + 2 * M)) + 12 * (3 + 2 * M) := by ring
  have hQb : (26 * Δ + 25) * (3 + 2 * M + 2 * lb) =
      (2 * Δ + 1) * (13 * (3 + 2 * M + 2 * lb)) + 12 * (3 + 2 * M + 2 * lb) := by ring
  have hmono : (2 * sl.length + 1) * (13 * (3 + 2 * M)) ≤ (2 * Δ + 1) * (13 * (3 + 2 * M)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmonob : (2 * sl.length + 1) * (13 * (3 + 2 * M + 2 * lb)) ≤
      (2 * Δ + 1) * (13 * (3 + 2 * M + 2 * lb)) :=
    Nat.mul_le_mul_right _ (by omega)
  by_cases hdel : deletedO O Δ (ctxOf Δ c₀ j) u = true
  ·
    rw [if_pos hdel] at hout
    have hC : (Cond.njz (blk bMemb 1)).holds cD = false := by simp [Cond.holds, hout]
    set cE := jmpC ((Cond.njz (blk bMemb 1)).after cD) with hcE
    have hdE : DExec O noExt (.ite (.njz (blk bMemb 1)) rsInsert .skip) cD cE :=
      DExec.iteF _ _ _ _ _ hC (DExec.skip _)
    refine ⟨jmpC (exec O (fun _ => false) noExt cE (.ainc rsAI)), sl,
      DExec.nbrS _ _ _ _ _ _ _ u hu' (hdpre _ _ (DExec.seq _ _ _ _ _ hdD
        (DExec.seq _ _ _ _ _ hdE (rs_ins _ (by intro _ h; cases h) _)))), ?_, ?_, ?_, ?_⟩
    · simp only [hcE, jmpC, exec, Cond.after, Cond.cw, Config.charge, Config.next, hout]
      have := hcostD.1
      simp only [Nat.size_one]
      omega
    · have hA : cD.A rsAI = i := by rw [hDA _ (by norm_num), hCA, hAI]
      simp only [hcE, jmpC, exec, Cond.after, Cond.cb, Config.charge, Config.next, hout, hA]
      have := hcostD.2
      simp only [Nat.size_one]
      omega
    · refine ⟨?_, ?_, by omega, ?_, hsort, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hcE, jmpC, exec, Cond.after, Config.charge, Config.next, hDA _ (show rsAI / 100 = 2 by norm_num), hCA, hAI]
      · intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · exact hsome t ht
        · simp [hu]
      · rw [rs_rsF_succ _ _ _ _ _ _ hu, if_pos hdel, List.append_nil]; exact hperm
      · show cD.Lm = _
        rw [hMemD.1, hCLm, hLm]
      · show cD.A rsAE = _
        rw [hDA _ (by norm_num), hCA, hAE]
      · show cD.N rsND = _
        rw [hDN _ (by norm_num), hCN, Function.update_of_ne (by decide), hND]
      · show cD.A rsAB1 = _
        rw [hDA _ (by norm_num), hCA, hAB1]
      · show cD.L rsLX = _
        rw [hDL _ (by norm_num), hCL, Function.update_of_ne (by decide), Function.update_of_ne (by decide), hLX]
      · show cD.N rsN0 = _
        rw [hDN _ (by norm_num), hCN, Function.update_of_ne (by decide), hN0]
      · show cD.A rsAB = _
        rw [hDA _ (by norm_num), hCA, hAB]
      · exact rf_trans hRF0D (rf_trans (rf_same rfl rfl rfl rfl)
          (rf_A rsAI _ (by decide) rfl rfl rfl rfl))
      · show cD.Nm = _
        rw [hMemD.2.1, hCNm, hNm]
      · show cD.Am = _
        rw [hMemD.2.2, hCAm, hAm]
      · exact ⟨fun r => by
          simp only [jmpC, exec, Config.charge, Config.next, hcE, Cond.after]; exact hlabD.1 r,
          hlabD.2⟩
    · show cD.N rsST = 0
      rw [hDN _ (by norm_num), hCN, Function.update_of_ne (by decide), hst]
  ·
    rw [if_neg hdel] at hout
    have hC : (Cond.njz (blk bMemb 1)).holds cD = true := by simp [Cond.holds, hout]
    set ca2 := (Cond.njz (blk bMemb 1)).after cD with hca2
    obtain ⟨cE, sl', hdIns, hp', hs', hlen', hLm', hAE', hND', hex', hlab', hw', hb'⟩ :=
      rs_insert (O := O) (ξ := noExt) hO ca2 c₀.Lm (fb Δ j) sl u M
        (by show cD.A rsAE = _; rw [hDA _ (by norm_num), hCA, hAE])
        (by show cD.A rsAB1 = _; rw [hDA _ (by norm_num), hCA, hAB1])
        (by show cD.L rsLW = _; rw [hDL _ (by norm_num), hCL]; simp)
        (by show cD.Lm = _; rw [hMemD.1, hCLm, hLm]) hlabD hsort
        (by show cD.N rsND = _; rw [hDN _ (by norm_num), hCN, Function.update_of_ne (by decide), hND])
        hP_N14 (by omega)
    have hdE : DExec O noExt (.ite (.njz (blk bMemb 1)) rsInsert .skip) cD cE :=
      DExec.iteT _ _ _ _ _ hC hdIns
    have hEN : ∀ r, r ∉ [rsST2, rsND] → cE.N r = cD.N r := fun r hr => hex'.1 r hr
    have hEA : ∀ r, r ∉ [rsAQ, rsAT, rsAE] → cE.A r = cD.A r := fun r hr => hex'.2.1 r hr
    have hEL : ∀ r, r ∉ [rsLT] → cE.L r = cD.L r := fun r hr => hex'.2.2.1 r hr
    have hAiE : cE.A rsAI = i := by
      rw [hEA _ (by decide), hDA _ (by norm_num), hCA, hAI]
    refine ⟨jmpC (exec O (fun _ => false) noExt cE (.ainc rsAI)), sl',
      DExec.nbrS _ _ _ _ _ _ _ u hu' (hdpre _ _ (DExec.seq _ _ _ _ _ hdD
        (DExec.seq _ _ _ _ _ hdE (rs_ins _ (by intro _ h; cases h) _)))), ?_, ?_, ?_, ?_⟩
    · simp only [jmpC, exec, Config.charge, Config.next]
      have h1 := hcostD.1
      have h2 : ca2.word = cD.word + 1 := by simp [hca2, Cond.after, Cond.cw, Config.charge, hout]
      omega
    · simp only [jmpC, exec, Config.charge, Config.next, hAiE]
      have h1 := hcostD.2
      have h2 : ca2.bit = cD.bit + 1 := by simp [hca2, Cond.after, Cond.cb, Config.charge, hout]
      omega
    · refine ⟨?_, ?_, by omega, ?_, hs', by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [jmpC, exec, Config.charge, Config.next, hAiE]
      · intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · exact hsome t ht
        · simp [hu]
      · rw [rs_rsF_succ _ _ _ _ _ _ hu, if_neg hdel]
        exact hp'.trans ((hperm.cons u).trans (List.perm_append_singleton u _).symm)
      · exact hLm'
      · show (Function.update cE.A rsAI (cE.A rsAI + 1)) rsAE = _
        rw [Function.update_of_ne (by decide), hAE']
      · exact hND'
      · show (Function.update cE.A rsAI (cE.A rsAI + 1)) rsAB1 = _
        rw [Function.update_of_ne (by decide), hEA _ (by decide), hDA _ (by norm_num), hCA, hAB1]
      · show cE.L rsLX = _
        rw [hEL _ (by decide), hDL _ (by norm_num), hCL, Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), hLX]
      · show cE.N rsN0 = _
        rw [hEN _ (by decide), hDN _ (by norm_num), hCN, Function.update_of_ne (by decide), hN0]
      · show (Function.update cE.A rsAI (cE.A rsAI + 1)) rsAB = _
        rw [Function.update_of_ne (by decide), hEA _ (by decide), hDA _ (by norm_num), hCA, hAB]
      · refine rf_trans hRF0D (rf_trans (rf_same (c' := ca2) rfl rfl rfl rfl) (rf_trans
          (rs_rf_ex (by decide) (by decide) (by decide) hex')
          (rf_A (c := cE) (c' := jmpC (exec O (fun _ => false) noExt cE (.ainc rsAI)))
            rsAI _ (by decide) rfl rfl rfl rfl)))
      · show cE.Nm = _
        rw [hex'.2.2.2.1]; show cD.Nm = _; rw [hMemD.2.1, hCNm, hNm]
      · show cE.Am = _
        rw [hex'.2.2.2.2.1]; show cD.Am = _; rw [hMemD.2.2, hCAm, hAm]
      · exact ⟨fun r => hlab'.1 r, hlab'.2⟩
    · show cE.N rsST = 0
      rw [hEN _ (by decide), hDN _ (by norm_num), hCN, Function.update_of_ne (by decide), hst]

theorem rs_outer_loop {Δ lb : ℕ} {lam : ℚ} (hO : OracleOK O Δ lb) (memb : Stmt) (Km : ℕ)
    (hKm : RsMembOK O Δ lb lam memb Km) (c₀ : Config) (j M : ℕ) (hP0 : ParamsOK Δ lam c₀)
    (hcur : ∀ j' < j, frCur Δ c₀ j' ≤ Δ + 1) (hM : fb Δ j + Δ + j + 2 ≤ M)
    (cs : Config) (hI0 : rsInv O Δ lb c₀ j 0 [] cs) (hst0 : cs.N rsST = 0) :
    ∃ i sl c₂, rsInv O Δ lb c₀ j i sl c₂ ∧ O.neighbor (c₀.Lm (fb Δ j)) i = none ∧
      c₂.N rsST = 1 ∧
      DExec O noExt (.loop (.njz rsST) (rsBody memb)) cs (jmpC ((Cond.njz rsST).after c₂)) ∧
      c₂.word ≤ cs.word + i * (Km * (j + 1) ^ 2 + (26 * Δ + 25) * (3 + 2 * M) + 1) + 5 ∧
      c₂.bit ≤ cs.bit + i * (Km * (lb + 1) * (j + 1) ^ 2 +
        (26 * Δ + 25) * (3 + 2 * M + 2 * lb) + 1) + (5 + lb + M) := by
  let P : ℕ → Config → Prop := fun n c => ∃ i sl, rsInv O Δ lb c₀ j i sl c ∧
    ((c.N rsST = 0 ∧ n = 2 * (Δ + 1 - i) + 1 ∧
        c.word ≤ cs.word + i * (Km * (j + 1) ^ 2 + (26 * Δ + 25) * (3 + 2 * M) + 1) ∧
        c.bit ≤ cs.bit + i * (Km * (lb + 1) * (j + 1) ^ 2 +
          (26 * Δ + 25) * (3 + 2 * M + 2 * lb) + 1)) ∨
     (c.N rsST = 1 ∧ n = 2 * (Δ + 1 - i) ∧ O.neighbor (c₀.Lm (fb Δ j)) i = none ∧
        c.word ≤ cs.word + i * (Km * (j + 1) ^ 2 + (26 * Δ + 25) * (3 + 2 * M) + 1) + 5 ∧
        c.bit ≤ cs.bit + i * (Km * (lb + 1) * (j + 1) ^ 2 +
          (26 * Δ + 25) * (3 + 2 * M + 2 * lb) + 1) + (5 + lb + M)))
  have hstep : ∀ n c, P n c → (Cond.njz rsST).holds c = true →
      ∃ m c₁, m < n ∧ DExec O noExt (rsBody memb) ((Cond.njz rsST).after c) c₁ ∧
        P m (jmpC c₁) := by
    rintro n c ⟨i, sl, hI, hb⟩ hC
    have hst : c.N rsST = 0 := by simpa [Cond.holds] using hC
    rcases hb with ⟨_, rfl, hw, hbt⟩ | ⟨h1, _⟩
    swap
    · rw [hst] at h1; exact absurd h1 (by decide)
    have hiΔ : i ≤ Δ := hI.2.2.1
    cases hnb : O.neighbor (c₀.Lm (fb Δ j)) i with
    | none =>
      obtain ⟨c₁, hd, hw1, hb1, hI1, hst1⟩ :=
        rs_outer_none memb c₀ j M (by omega) i sl c hI hst hnb
      refine ⟨2 * (Δ + 1 - i), c₁, by omega, hd, i, sl, rsInv_jmp hI1,
        Or.inr ⟨hst1, rfl, hnb, ?_, ?_⟩⟩
      · show c₁.word + 1 ≤ _
        omega
      · show c₁.bit + 1 ≤ _
        omega
    | some u =>
      obtain ⟨c₁, sl', hd, hw1, hb1, hI1, hst1⟩ :=
        rs_outer_some hO memb Km hKm c₀ j M hP0 hcur hM i sl c hI hst u hnb
      have hi1 : i + 1 ≤ Δ := hI1.2.2.1
      refine ⟨2 * (Δ + 1 - (i + 1)) + 1, c₁, by omega, hd, i + 1, sl', rsInv_jmp hI1,
        Or.inl ⟨hst1, rfl, ?_, ?_⟩⟩
      · show c₁.word + 1 ≤ _
        rw [Nat.succ_mul]
        omega
      · show c₁.bit + 1 ≤ _
        rw [Nat.succ_mul]
        omega
  obtain ⟨m, c₂, ⟨i, sl, hI, hb⟩, hC, hd⟩ :=
    rs_loop (O := O) (ξ := noExt) (.njz rsST) (rsBody memb) P hstep _ cs
      ⟨0, [], hI0, Or.inl ⟨hst0, rfl, by simp, by simp⟩⟩
  have hst2 : c₂.N rsST ≠ 0 := by simpa [Cond.holds] using hC
  rcases hb with ⟨h0, _⟩ | ⟨h1, _, hnb, hw, hbt⟩
  · exact absurd h0 hst2
  · exact ⟨i, sl, c₂, hI, hnb, h1, hd, hw, hbt⟩

theorem rs_init {Δ lb : ℕ} {lam : ℚ} (hO : OracleOK O Δ lb) (c : Config) (hlab : LabOK lb c)
    (hP : ParamsOK Δ lam c) :
    ∃ cs, DExec O noExt rsInit c cs ∧ rsInv O Δ lb c (c.N rsN0) 0 [] cs ∧ cs.N rsST = 0 ∧
      cs.word ≤ c.word + (9 + (fsz Δ + 1) * (c.N rsN0 + 1) + fb Δ (c.N rsN0)) ∧
      cs.bit ≤ c.bit + (10 + (fsz Δ + 1) * (c.N rsN0 + 1) + 6 * fb Δ (c.N rsN0) + lb) := by
  have hd : DExec O noExt rsInit c _ :=
    DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (DExec.seq _ _ _ _ _ (rs_ins _ (by intro _ h; cases h) _)
    (rs_ins (O := O) (ξ := noExt) (.azero rsAI) (by intro _ h; cases h) _))))))))
  refine ⟨_, hd, ?_, ?_, ?_, ?_⟩
  · have hFS : c.N rFS = fsz Δ := hP.2.2.2.2.2.2.2.2.2.2.2
    have hlab' := LabOK_DExec hO hd hlab
    refine ⟨?_, by simp, by omega, by simp [rsF], List.Pairwise.nil, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hlab'⟩
    · simp [exec, Config.charge, Config.next]
    · funext a
      simp [exec, Config.charge, Config.next, fillL]
    · simp [exec, Config.charge, Config.next, hFS, fb]
    · simp [exec, Config.charge, Config.next]
    · simp [exec, Config.charge, Config.next, hFS, fb]
    · simp [exec, Config.charge, Config.next, hFS, fb]
    · simp [exec, Config.charge, Config.next]
    · simp [exec, Config.charge, Config.next, hFS, fb]
    · refine ⟨fun r hr _ => ?_, fun r hr => ⟨?_, ?_⟩, by simp [exec, Config.charge, Config.next]⟩
      · have h1 : r ≠ rsN1 := by rintro rfl; exact hr (by decide)
        have h2 : r ≠ rsND := by rintro rfl; exact hr (by decide)
        have h3 : r ≠ rsST := by rintro rfl; exact hr (by decide)
        simp [exec, Config.charge, Config.next, Function.update_apply, h1, h2, h3]
      · have h1 : r ≠ rsLX := by rintro rfl; exact hr (by decide)
        simp [exec, Config.charge, Config.next, Function.update_apply, h1]
      · have h1 : r ≠ rsAB := by rintro rfl; exact hr (by decide)
        have h2 : r ≠ rsAB1 := by rintro rfl; exact hr (by decide)
        have h3 : r ≠ rsAE := by rintro rfl; exact hr (by decide)
        have h4 : r ≠ rsAI := by rintro rfl; exact hr (by decide)
        simp [exec, Config.charge, Config.next, Function.update_apply, h1, h2, h3, h4]
    · simp [exec, Config.charge, Config.next]
    · simp [exec, Config.charge, Config.next]
  · simp [exec, Config.charge, Config.next]
  · have hFS : c.N rFS = fsz Δ := hP.2.2.2.2.2.2.2.2.2.2.2
    have h1 : (sz (c.N rFS) + 1) * (sz (c.N rsN0) + 1) ≤ (fsz Δ + 1) * (c.N rsN0 + 1) := by
      rw [hFS]; exact Nat.mul_le_mul (Nat.add_le_add_right (rs_sz_le _) 1)
        (Nat.add_le_add_right (rs_sz_le _) 1)
    have h2 : sz (c.N rFS * c.N rsN0) ≤ fb Δ (c.N rsN0) := by
      rw [hFS]; exact rs_sz_le _
    simp [exec, Config.charge, Config.next]
    omega
  · have hFS : c.N rFS = fsz Δ := hP.2.2.2.2.2.2.2.2.2.2.2
    have h1 : (sz (c.N rFS) + 1) * (sz (c.N rsN0) + 1) ≤ (fsz Δ + 1) * (c.N rsN0 + 1) := by
      rw [hFS]; exact Nat.mul_le_mul (Nat.add_le_add_right (rs_sz_le _) 1)
        (Nat.add_le_add_right (rs_sz_le _) 1)
    have h2 : sz (c.N rFS * c.N rsN0) ≤ fb Δ (c.N rsN0) := by
      rw [hFS]; exact rs_sz_le _
    have h3 : sz (c.N rFS * c.N rsN0 + 1) ≤ fb Δ (c.N rsN0) + 1 := by
      rw [hFS]; exact rs_sz_le _
    have h4 : sz (c.Lm (c.N rFS * c.N rsN0)) ≤ lb := hlab.2 _
    simp [exec, Config.charge, Config.next]
    omega

end Outer

theorem rs_sorted_eq (l sl : List ℕ) (hp : sl.Perm l) (hs : sl.Pairwise (· ≤ ·)) :
    sl = l.mergeSort (· ≤ ·) :=
  List.Perm.eq_of_pairwise' hs (List.pairwise_mergeSort' (r := fun a b : ℕ => a ≤ b) l)
    (hp.trans (List.mergeSort_perm l _).symm)

theorem rs_fill_map (L0 : ℕ → ℕ) (b : ℕ) (l : List ℕ) :
    (List.range l.length).map (fun k => fillL L0 b l (b + k)) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact fillL_read _ _ _ _ h2

theorem residCode_spec (memb : Stmt) (hm : MembSpec memb) : ResidSpec (residCode memb) := by
  refine ⟨by simp [residCode, rsInit, rsBody, rsFound, rsInsert, rsShift, Stmt.WF, instrPlain, hm.1], ?_⟩
  intro Δ lam hs
  obtain ⟨Km, hKm⟩ := hm.2 Δ lam hs
  refine ⟨Δ * Km + 5 * (fsz Δ + Δ + 3) * Δ * (26 * Δ + 25) + 8 * fsz Δ + (fsz Δ + Δ + 3) + 2 * Δ + 20,
    ?_⟩
  intro O lb c hO hlab hP j us
  have hj : c.N rsN0 = j := rfl
  have hus : us = residO O Δ (ctxOf Δ c j) (frV Δ c j) := rfl
  clear_value j us
  intro hcur
  have hKm' : RsMembOK O Δ lb lam memb Km := fun c h1 h2 h3 => hKm O lb c hO h1 h2 h3
  obtain ⟨cs, hdI, hI0, hst0, hwI, hbI⟩ := rs_init hO c hlab hP
  rw [hj] at hI0 hwI hbI
  obtain ⟨i, sl, c₂, hI, hnb, hst2, hdl, hw2, hb2⟩ :=
    rs_outer_loop hO memb Km hKm' c j (fb Δ j + Δ + j + 2) hP hcur le_rfl cs hI0 hst0
  obtain ⟨hAI, hsome, hiΔ, hperm, hsort, hlen, hLm, hAE, hND, hAB1, hLX, hN0, hAB, hRF, hNm, hAm,
    hlab2⟩ := hI
  have hadj := rs_adjO hO _ i hsome hnb
  have hsl : sl = us := by
    rw [hus, residO, frV, hadj]
    exact rs_sorted_eq _ sl hperm hsort
  subst hsl
  refine ⟨exec O (fun _ => false) noExt (jmpC ((Cond.njz rsST).after c₂)) (.nstore rsAB rsND),
    DExec.seq _ _ _ _ _ hdI (DExec.seq _ _ _ _ _ hdl (rs_ins _ (by intro _ h; cases h) _)),
    rf_trans hRF (rf_same rfl rfl rfl rfl), ?_, ?_, ?_, ?_, ?_⟩
  · show Function.update c₂.Nm (c₂.A rsAB) (c₂.N rsND) = _
    rw [hAB, hND, hNm]
  · show c₂.Am = _
    exact hAm
  · intro a ha
    show c₂.Lm a = _
    rw [hLm, fillL_out]
    omega
  · have hD : frD Δ (exec O (fun _ => false) noExt (jmpC ((Cond.njz rsST).after c₂))
        (.nstore rsAB rsND)) j = sl.length := by
      show Function.update c₂.Nm (c₂.A rsAB) (c₂.N rsND) (fb Δ j) = _
      rw [hAB, hND]
      simp
    unfold frUs
    rw [hD]
    show (List.range sl.length).map (fun k => c₂.Lm (fb Δ j + 1 + k)) = sl
    rw [hLm]
    exact rs_fill_map _ _ _
  · have hszND : sz (c₂.N rsND) ≤ Δ := by
      rw [hND]; exact (rs_sz_le _).trans (by omega)
    have hszB : sz (c₂.A rsAB) ≤ fsz Δ * j := by
      rw [hAB]; exact rs_sz_le _
    have hfb : fb Δ j = fsz Δ * j := rfl
    have hJP : j + 1 ≤ (j + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    set P := (j + 1) ^ 2 with hPdef
    have hP1 : 1 ≤ P := by omega
    have hFJ : fsz Δ * (j + 1) ≤ fsz Δ * P := Nat.mul_le_mul_left _ hJP
    have hFj : fsz Δ * j ≤ fsz Δ * P := Nat.mul_le_mul_left _ (by omega)
    have hΔP : Δ ≤ Δ * P := Nat.le_mul_of_pos_right _ hP1
    have hlbP : lb ≤ lb * P := Nat.le_mul_of_pos_right _ hP1
    set G := 5 * (fsz Δ + Δ + 3) * Δ * (26 * Δ + 25) with hG
    have hQ : 3 + 2 * (fb Δ j + Δ + j + 2) ≤ 5 * (fsz Δ + Δ + 3) * P := by
      have e : 5 * (fsz Δ + Δ + 3) * (j + 1) =
          5 * (fsz Δ * j) + 5 * fsz Δ + 5 * (Δ * j) + 5 * Δ + 15 * j + 15 := by ring
      have h1 : 3 + 2 * (fb Δ j + Δ + j + 2) ≤ 5 * (fsz Δ + Δ + 3) * (j + 1) := by
        rw [hfb]; omega
      exact h1.trans (Nat.mul_le_mul_left _ hJP)
    have hGw : Δ * ((26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2))) ≤ G * P := calc
      _ ≤ Δ * ((26 * Δ + 25) * (5 * (fsz Δ + Δ + 3) * P)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
      _ = G * P := by rw [hG]; ring
    have hGb : Δ * ((26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2) + 2 * lb)) ≤
        G * P + G * (lb * P) := by
      have e : Δ * ((26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2) + 2 * lb)) =
          Δ * ((26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2))) + 2 * (Δ * (26 * Δ + 25)) * lb := by
        ring
      have h2 : 2 * (Δ * (26 * Δ + 25)) * lb ≤ G * (lb * P) := calc
        _ ≤ (5 * (fsz Δ + Δ + 3)) * (Δ * (26 * Δ + 25)) * (lb * P) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hlbP
        _ = G * (lb * P) := by rw [hG]; ring
      omega
    have hUw : i * (Km * P + (26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2)) + 1) ≤
        Δ * (Km * P) + Δ * ((26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2))) + Δ := by
      calc _ ≤ Δ * (Km * P + (26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2)) + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have hUb : i * (Km * (lb + 1) * P + (26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2) + 2 * lb) + 1) ≤
        Δ * (Km * (lb + 1) * P) + Δ * ((26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2) + 2 * lb)) + Δ := by
      calc _ ≤ Δ * (Km * (lb + 1) * P + (26 * Δ + 25) * (3 + 2 * (fb Δ j + Δ + j + 2) + 2 * lb) + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e1 : (fsz Δ + 1) * (j + 1) = fsz Δ * (j + 1) + (j + 1) := by ring
    have eK : (Δ * Km + G + 8 * fsz Δ + (fsz Δ + Δ + 3) + 2 * Δ + 20) * P =
        Δ * (Km * P) + G * P + 9 * (fsz Δ * P) + 3 * (Δ * P) + 23 * P := by ring
    have eKb : (Δ * Km + G + 8 * fsz Δ + (fsz Δ + Δ + 3) + 2 * Δ + 20) * (lb + 1) * P =
        Δ * (Km * (lb + 1) * P) + G * P + G * (lb * P) + 9 * (fsz Δ * P) + 9 * (fsz Δ * (lb * P)) +
          3 * (Δ * P) + 3 * (Δ * (lb * P)) + 23 * P + 23 * (lb * P) := by ring
    constructor
    · simp only [exec, jmpC, Cond.after, Cond.cw, Config.charge, Config.next, hst2, Nat.size_one]
      omega
    · simp only [exec, jmpC, Cond.after, Cond.cb, Config.charge, Config.next, hst2, Nat.size_one]
      omega

end HCLS

end

section
namespace HCLS
open HardCoreLocalSampling.Local

def bernBody : Stmt :=
  .seq (.ins (.flip 404))
   (.seq (.ins (.add 407 403 403))
     (.ite (.njlt 407 401)
        (.seq (.ins (.ncopy 403 407))
          (.ite (.njz 404) .skip
             (.seq (.ins (.nconst 402 0)) (.ins (.nconst 406 1)))))
        (.seq (.ins (.sub 403 407 401))
          (.ite (.njz 404)
             (.seq (.ins (.nconst 402 1)) (.ins (.nconst 406 1)))
             .skip))))

def bernCode : Stmt :=
  .seq (.ins (.ncopy 403 400)) (.seq (.ins (.nconst 406 0)) (.loop (.njz 406) bernBody))

section
variable (O : Oracle)

def bernOut (c : Config) (b : Bool) : Config :=
  let c1 := exec O (fun _ => b) noExt c (.flip 404)
  let c2 := exec O (fun _ => false) noExt c1 (.add 407 403 403)
  if (Cond.njlt 407 401).holds c2 then
    let c3 := exec O (fun _ => false) noExt ((Cond.njlt 407 401).after c2) (.ncopy 403 407)
    if (Cond.njz 404).holds c3 then (Cond.njz 404).after c3
    else jmpC (exec O (fun _ => false) noExt
      (exec O (fun _ => false) noExt ((Cond.njz 404).after c3) (.nconst 402 0)) (.nconst 406 1))
  else
    let c3 := exec O (fun _ => false) noExt ((Cond.njlt 407 401).after c2) (.sub 403 407 401)
    if (Cond.njz 404).holds c3 then
      jmpC (exec O (fun _ => false) noExt
        (exec O (fun _ => false) noExt ((Cond.njz 404).after c3) (.nconst 402 1)) (.nconst 406 1))
    else jmpC (jmpC ((Cond.njz 404).after c3))

theorem bern_sem_body (n : ℕ) (c : Config) :
    sem O noExt bernBody n c = .node (.leaf (.done (bernOut O c true)))
      (.leaf (.done (bernOut O c false))) := by
  have h1 : ∀ i, (∀ d, i ≠ Instr.flip d) → ∀ c, sem O noExt (.ins i) n c =
      .leaf (.done (exec O (fun _ => false) noExt c i)) :=
    fun i hi c => sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd)
  have ha := h1 (.add 407 403 403) (fun d h => by cases h)
  have hb := h1 (.ncopy 403 407) (fun d h => by cases h)
  have hc := h1 (.nconst 402 0) (fun d h => by cases h)
  have hd := h1 (.nconst 406 1) (fun d h => by cases h)
  have he := h1 (.sub 403 407 401) (fun d h => by cases h)
  have hf := h1 (.nconst 402 1) (fun d h => by cases h)
  simp only [bernBody, sem.eq_4, sem.eq_2, sem.eq_5, sem.eq_1, CT.bind, onDone, ha, hb, hc, hd, he,
    hf]
  simp only [bernOut]
  congr 1 <;> split_ifs <;> rfl

theorem bern_out_frame (c : Config) (b : Bool) :
    (∀ i, i / 100 ≠ 4 → (bernOut O c b).N i = c.N i) ∧ (bernOut O c b).N 401 = c.N 401 ∧
    (bernOut O c b).N 400 = c.N 400 ∧
    (bernOut O c b).L = c.L ∧ (bernOut O c b).A = c.A ∧ (bernOut O c b).Lm = c.Lm ∧
    (bernOut O c b).Nm = c.Nm ∧ (bernOut O c b).Am = c.Am ∧ (bernOut O c b).result = c.result := by
  by_cases h : c.N 403 + c.N 403 < c.N 401 <;> cases b <;>
    simp [bernOut, exec, Cond.after, Cond.holds, jmpC, Config.charge, Config.next,
      Function.update_apply, h] <;>
    intro i hi <;> split_ifs <;> omega

theorem bern_out_case (c : Config) :
    (c.N 403 + c.N 403 < c.N 401 →
      ((bernOut O c true).N 402 = 0 ∧ (bernOut O c true).N 406 = 1) ∧
      ((bernOut O c false).N 403 = c.N 403 + c.N 403 ∧ (bernOut O c false).N 406 = c.N 406)) ∧
    (¬ c.N 403 + c.N 403 < c.N 401 →
      ((bernOut O c true).N 403 = c.N 403 + c.N 403 - c.N 401 ∧
        (bernOut O c true).N 406 = c.N 406) ∧
      ((bernOut O c false).N 402 = 1 ∧ (bernOut O c false).N 406 = 1)) := by
  constructor <;> intro h <;> constructor <;>
    simp [bernOut, exec, Cond.after, Cond.holds, jmpC, Config.charge, Config.next, Function.update_apply, h]

theorem bern_out_cost (c : Config) (b : Bool) (hx : c.N 403 ≤ c.N 401) :
    (bernOut O c b).word ≤ c.word + (12 + 8 * Nat.size (2 * c.N 401)) ∧
    (bernOut O c b).bit ≤ c.bit + (12 + 8 * Nat.size (2 * c.N 401)) := by
  have s1 : Nat.size (c.N 403) ≤ Nat.size (2 * c.N 401) := Nat.size_le_size (by omega)
  have s2 : Nat.size (c.N 403 + c.N 403) ≤ Nat.size (2 * c.N 401) := Nat.size_le_size (by omega)
  have s3 : Nat.size (c.N 401) ≤ Nat.size (2 * c.N 401) := Nat.size_le_size (by omega)
  have s4 : Nat.size (c.N 403 + c.N 403 - c.N 401) ≤ Nat.size (2 * c.N 401) :=
    Nat.size_le_size (by omega)
  by_cases h : c.N 403 + c.N 403 < c.N 401 <;> cases b <;>
    simp [bernOut, exec, Cond.after, Cond.holds, Cond.cw, Cond.cb, jmpC, Config.charge,
      Config.next, Function.update_apply, h, sz] <;> omega

theorem bern_out_x (c : Config) (b : Bool) :
    (bernOut O c b).N 403 = if c.N 403 + c.N 403 < c.N 401 then c.N 403 + c.N 403
      else c.N 403 + c.N 403 - c.N 401 := by
  by_cases h : c.N 403 + c.N 403 < c.N 401 <;> cases b <;>
    simp [bernOut, exec, Cond.after, Cond.holds, jmpC, Config.charge, Config.next, h]

theorem bern_E_body (n : ℕ) (F G : Config → ENNReal) (c : Config) :
    E O noExt bernBody n F G c = (F (bernOut O c true) + F (bernOut O c false)) / 2 := by
  rw [rules_E_def, bern_sem_body]; rfl

theorem bern_Ep_body (F : Config → ENNReal) (c : Config) :
    Ep O noExt bernBody F c = (F (bernOut O c true) + F (bernOut O c false)) / 2 := by
  unfold Ep; simp only [bern_E_body, iSup_const]

def bernInit (c : Config) : Config :=
  exec O (fun _ => false) noExt (exec O (fun _ => false) noExt c (.ncopy 403 400)) (.nconst 406 0)

theorem bern_sem_code (n : ℕ) (c : Config) :
    sem O noExt bernCode n c = sem O noExt (.loop (.njz 406) bernBody) n (bernInit O c) := by
  have h1 : ∀ i, (∀ d, i ≠ Instr.flip d) → ∀ c, sem O noExt (.ins i) n c =
      .leaf (.done (exec O (fun _ => false) noExt c i)) :=
    fun i hi c => sem.eq_3 _ _ _ _ _ (fun d hd => hi d hd)
  have ha := h1 (.ncopy 403 400) (fun d h => by cases h)
  have hb := h1 (.nconst 406 0) (fun d h => by cases h)
  simp only [bernCode, sem.eq_4, ha, hb, CT.bind, onDone, bernInit]

theorem bern_sem_loop_succ (n : ℕ) (c : Config) :
    sem O noExt (.loop (.njz 406) bernBody) (n + 1) c =
      if c.N 406 = 0 then
        .node (sem O noExt (.loop (.njz 406) bernBody) n
            (jmpC (bernOut O ((Cond.njz 406).after c) true)))
          (sem O noExt (.loop (.njz 406) bernBody) n
            (jmpC (bernOut O ((Cond.njz 406).after c) false)))
      else .leaf (.done (jmpC ((Cond.njz 406).after c))) := by
  rw [sem.eq_7]
  by_cases h : c.N 406 = 0 <;> simp [Cond.holds, h, bern_sem_body, CT.bind, onDone]

theorem bern_init (c : Config) :
    (bernInit O c).N 403 = c.N 400 ∧ (bernInit O c).N 406 = 0 ∧
    (∀ i, i ≠ 403 → i ≠ 406 → (bernInit O c).N i = c.N i) ∧
    (bernInit O c).L = c.L ∧ (bernInit O c).A = c.A ∧ (bernInit O c).Lm = c.Lm ∧
    (bernInit O c).Nm = c.Nm ∧ (bernInit O c).Am = c.Am ∧ (bernInit O c).result = c.result ∧
    (bernInit O c).word = c.word + (2 + Nat.size (c.N 400)) ∧
    (bernInit O c).bit = c.bit + (2 + Nat.size (c.N 400)) := by
  simp [bernInit, exec, Config.charge, Config.next, Function.update_apply, sz]
  refine ⟨fun i h1 h2 => by simp [h1, h2], by omega, by omega⟩

theorem bern_avg (q : ℕ) (hq : 0 < q) (a1 b1 a2 b2 A B : ℕ) (F1 F0 : ENNReal)
    (ha : a1 + a2 = 2 * A) (hb : b1 + b2 = 2 * B) :
    ((a1 : ENNReal) / q * F1 + (b1 : ENNReal) / q * F0 +
        ((a2 : ENNReal) / q * F1 + (b2 : ENNReal) / q * F0)) / 2 =
      (A : ENNReal) / q * F1 + (B : ENNReal) / q * F0 := by
  have ha' : (a1 : ENNReal) + a2 = 2 * A := by exact_mod_cast ha
  have hb' : (b1 : ENNReal) + b2 = 2 * B := by exact_mod_cast hb
  have e : (a1 : ENNReal) / q * F1 + (b1 : ENNReal) / q * F0 +
        ((a2 : ENNReal) / q * F1 + (b2 : ENNReal) / q * F0) =
      2 * ((A : ENNReal) / q * F1 + (B : ENNReal) / q * F0) := by
    simp only [div_eq_mul_inv]
    calc _ = ((a1 : ENNReal) + a2) * (q : ENNReal)⁻¹ * F1 + ((b1 : ENNReal) + b2) * (q : ENNReal)⁻¹ * F0 := by ring
      _ = _ := by rw [ha', hb']; ring
  rw [e, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

theorem bern_one (q : ℕ) (hq : 0 < q) (F1 F0 : ENNReal) :
    F0 = ((0 : ℕ) : ENNReal) / q * F1 + (q : ENNReal) / q * F0 := by
  rw [ENNReal.div_self (by exact_mod_cast hq.ne') (by simp)]; simp

theorem bern_one' (q : ℕ) (hq : 0 < q) (F1 F0 : ENNReal) :
    F1 = (q : ENNReal) / q * F1 + ((0 : ℕ) : ENNReal) / q * F0 := by
  rw [ENNReal.div_self (by exact_mod_cast hq.ne') (by simp)]; simp

theorem bern_f_eq {lo : ℕ} {f : Config → ENNReal} (hf : Insens [bBern] [blk bBern 2] lo f)
    {c₁ c₂ : Config} (hN : ∀ i, i / 100 ≠ 4 → c₁.N i = c₂.N i) (h2 : c₁.N 402 = c₂.N 402)
    (hL : c₁.L = c₂.L) (hA : c₁.A = c₂.A) (hLm : c₁.Lm = c₂.Lm) (hNm : c₁.Nm = c₂.Nm)
    (hAm : c₁.Am = c₂.Am) : f c₁ = f c₂ := by
  apply hf
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun a _ => ?_⟩
  · simp only [List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact hN i hi
    · subst hi; exact h2
  · rw [hL, hA]; exact ⟨rfl, rfl⟩
  · rw [hLm, hNm, hAm]; exact ⟨rfl, rfl, rfl⟩

end

section Spec
variable (O : Oracle)
attribute [local irreducible] bernOut

def bernInv (c c' : Config) : Prop :=
  (∀ i, i / 100 ≠ 4 → c'.N i = c.N i) ∧ c'.L = c.L ∧ c'.A = c.A ∧ c'.Lm = c.Lm ∧
    c'.Nm = c.Nm ∧ c'.Am = c.Am ∧ c'.result = c.result ∧ (c'.N 406 ≠ 0 → c'.N 402 ≤ 1)

theorem bern_inv_step (c c' : Config) (h : bernInv c c') (h0 : c'.N 406 = 0) (b : Bool) :
    bernInv c (jmpC (bernOut O ((Cond.njz 406).after c') b)) := by
  obtain ⟨hN, hL, hA, hLm, hNm, hAm, hr, -⟩ := h
  set a := (Cond.njz 406).after c' with ha
  have haN : a.N = c'.N := rfl
  obtain ⟨fN, -, -, fL, fA, fLm, fNm, fAm, fr⟩ := bern_out_frame O a b
  have hc := bern_out_case O a
  rw [haN] at fN hc
  refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [jmpC, Config.charge]
  · rw [fN i hi, hN i hi]
  · rw [fL]; exact hL
  · rw [fA]; exact hA
  · rw [fLm]; exact hLm
  · rw [fNm]; exact hNm
  · rw [fAm]; exact hAm
  · rw [fr]; exact hr
  · by_cases hx : c'.N 403 + c'.N 403 < c'.N 401
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc.1 hx
      cases b
      · simp [h4, h0]
      · simp [h1]
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc.2 hx
      cases b
      · simp [h3]
      · simp [h2, h0]

theorem bern_alldone (c : Config) (n : ℕ) :
    AllDone (fun c' => RegFrame [bBern] [] c c' ∧ MemEq c c' ∧ c'.N (blk bBern 2) ≤ 1)
      (sem O noExt bernCode n c) := by
  rw [bern_sem_code]
  have key : ∀ n c', bernInv c c' → AllDone (fun c' => RegFrame [bBern] [] c c' ∧ MemEq c c' ∧
      c'.N (blk bBern 2) ≤ 1) (sem O noExt (.loop (.njz 406) bernBody) n c') := by
    intro n
    induction n with
    | zero => intro c' _; rw [sem.eq_6]; exact trivial
    | succ m ih =>
      intro c' hc'
      rw [bern_sem_loop_succ]
      split_ifs with h0
      · exact ⟨ih _ (bern_inv_step O c c' hc' h0 true), ih _ (bern_inv_step O c c' hc' h0 false)⟩
      · obtain ⟨hN, hL, hA, hLm, hNm, hAm, hr, h4⟩ := hc'
        refine ⟨⟨fun i hi _ => ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
          simp only [jmpC, Cond.after, Config.charge]
        · exact hN i (by simpa using hi)
        · exact fun i hi => ⟨by rw [hL], by rw [hA]⟩
        · exact hr
        · exact hLm
        · exact hNm
        · exact hAm
        · exact h4 h0
  apply key
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := bern_init O c
  refine ⟨fun i hi => h3 i (by omega) (by omega), h4, h5, h6, h7, h8, h9, fun h => absurd h2 h⟩

noncomputable def bernX (f : Config → ENNReal) (c : Config) : ENNReal :=
  if c.N 406 = 0 then
    (if c.N 403 ≤ c.N 401 ∧ 0 < c.N 401 then
      (c.N 403 : ENNReal) / (c.N 401 : ENNReal) * f (setN c 402 1) +
        ((c.N 401 - c.N 403 : ℕ) : ENNReal) / (c.N 401 : ENNReal) * f (setN c 402 0)
    else ⊤)
  else f c

theorem bernX_ne (f : Config → ENNReal) (c : Config) (h : c.N 406 ≠ 0) : bernX f c = f c := by
  unfold bernX; rw [if_neg h]

theorem bernX_pos (f : Config → ENNReal) (c : Config) (h0 : c.N 406 = 0)
    (hg : c.N 403 ≤ c.N 401 ∧ 0 < c.N 401) : bernX f c =
      (c.N 403 : ENNReal) / (c.N 401 : ENNReal) * f (setN c 402 1) +
        ((c.N 401 - c.N 403 : ℕ) : ENNReal) / (c.N 401 : ENNReal) * f (setN c 402 0) := by
  unfold bernX; rw [if_pos h0, if_pos hg]

theorem bern_law (c : Config) (hpq : c.N 400 ≤ c.N 401) (hq : 0 < c.N 401) (lo : ℕ)
    (f : Config → ENNReal) (hf : Insens [bBern] [blk bBern 2] lo f) :
    Ep O noExt bernCode f c ≤
      (c.N 400 : ENNReal) / (c.N 401 : ENNReal) * f (setN c 402 1) +
        ((c.N 401 - c.N 400 : ℕ) : ENNReal) / (c.N 401 : ENNReal) * f (setN c 402 0) := by
  have hE : Ep O noExt bernCode f c = Ep O noExt (.loop (.njz 406) bernBody) f (bernInit O c) := by
    simp only [Ep, E, bern_sem_code]

  have fset : ∀ (c₁ c₂ : Config) (v : ℕ), (∀ i, i / 100 ≠ 4 → c₁.N i = c₂.N i) → c₁.L = c₂.L →
      c₁.A = c₂.A → c₁.Lm = c₂.Lm → c₁.Nm = c₂.Nm → c₁.Am = c₂.Am →
      f (setN c₁ 402 v) = f (setN c₂ 402 v) := by
    intro c₁ c₂ v hN hL hA hLm hNm hAm
    apply bern_f_eq hf <;> simp [setN, Function.update_apply, hL, hA, hLm, hNm, hAm]
    intro i hi; have : i ≠ 402 := by omega
    simp [this, hN i hi]
  have fval : ∀ (c₁ c₂ : Config), (∀ i, i / 100 ≠ 4 → c₁.N i = c₂.N i) → c₁.L = c₂.L →
      c₁.A = c₂.A → c₁.Lm = c₂.Lm → c₁.Nm = c₂.Nm → c₁.Am = c₂.Am → ∀ v : ℕ, c₁.N 402 = v →
      f c₁ = f (setN c₂ 402 v) := by
    intro c₁ c₂ hN hL hA hLm hNm hAm v hv
    apply bern_f_eq hf <;> simp [setN, Function.update_apply, hL, hA, hLm, hNm, hAm, hv]
    intro i hi; have : i ≠ 402 := by omega
    simp [this, hN i hi]
  rw [hE]
  refine (Ep_loop_park (.njz 406) bernBody f (bernX f) ?_ ?_ (bernInit O c)).trans ?_
  · intro c' hh
    simp only [Cond.holds, decide_eq_true_eq] at hh
    rw [bern_Ep_body]
    by_cases hg : c'.N 403 ≤ c'.N 401 ∧ 0 < c'.N 401
    swap
    · unfold bernX; rw [if_pos hh, if_neg hg]; exact le_top
    rw [bernX_pos f c' hh hg]
    set a := (Cond.njz 406).after c' with ha
    have haN : a.N = c'.N := rfl
    obtain ⟨tN, tq, -, tL, tA, tLm, tNm, tAm, -⟩ := bern_out_frame O a true
    obtain ⟨fN', fq, -, fL, fA, fLm, fNm, fAm, -⟩ := bern_out_frame O a false
    have hc := bern_out_case O a
    have xt := bern_out_x O a true
    have xf := bern_out_x O a false
    rw [haN] at tq fq hc xt xf
    have aL : a.L = c'.L := rfl
    have aA : a.A = c'.A := rfl
    have aLm : a.Lm = c'.Lm := rfl
    have aNm : a.Nm = c'.Nm := rfl
    have aAm : a.Am = c'.Am := rfl
    have tN' : ∀ i, i / 100 ≠ 4 → (jmpC (bernOut O a true)).N i = c'.N i := fun i hi =>
      (tN i hi).trans (congrFun haN i)
    have fN'' : ∀ i, i / 100 ≠ 4 → (jmpC (bernOut O a false)).N i = c'.N i := fun i hi =>
      (fN' i hi).trans (congrFun haN i)
    have F1t := fset (jmpC (bernOut O a true)) c' 1 tN' (tL.trans aL) (tA.trans aA)
      (tLm.trans aLm) (tNm.trans aNm) (tAm.trans aAm)
    have F0t := fset (jmpC (bernOut O a true)) c' 0 tN' (tL.trans aL) (tA.trans aA)
      (tLm.trans aLm) (tNm.trans aNm) (tAm.trans aAm)
    have F1f := fset (jmpC (bernOut O a false)) c' 1 fN'' (fL.trans aL) (fA.trans aA)
      (fLm.trans aLm) (fNm.trans aNm) (fAm.trans aAm)
    have F0f := fset (jmpC (bernOut O a false)) c' 0 fN'' (fL.trans aL) (fA.trans aA)
      (fLm.trans aLm) (fNm.trans aNm) (fAm.trans aAm)
    have Vt := fval (jmpC (bernOut O a true)) c' tN' (tL.trans aL) (tA.trans aA)
      (tLm.trans aLm) (tNm.trans aNm) (tAm.trans aAm)
    have Vf := fval (jmpC (bernOut O a false)) c' fN'' (fL.trans aL) (fA.trans aA)
      (fLm.trans aLm) (fNm.trans aNm) (fAm.trans aAm)
    obtain ⟨hx, hq'⟩ := hg
    by_cases hlt : c'.N 403 + c'.N 403 < c'.N 401
    · obtain ⟨⟨h402, h406⟩, h403f, h406f⟩ := hc.1 hlt
      rw [if_pos hlt] at xf
      have e1 : bernX f (jmpC (bernOut O a true)) = f (setN c' 402 0) := by
        rw [bernX_ne f _ (by simp [jmpC, Config.charge, h406]), Vt 0 (by simpa [jmpC, Config.charge] using h402)]
      have e2 : bernX f (jmpC (bernOut O a false)) =
          ((c'.N 403 + c'.N 403 : ℕ) : ENNReal) / (c'.N 401 : ENNReal) * f (setN c' 402 1) +
          ((c'.N 401 - (c'.N 403 + c'.N 403) : ℕ) : ENNReal) / (c'.N 401 : ENNReal) *
            f (setN c' 402 0) := by
        have g1 : (jmpC (bernOut O a false)).N 406 = 0 := by simp [jmpC, Config.charge, h406f, hh]
        have g2 : (jmpC (bernOut O a false)).N 403 = c'.N 403 + c'.N 403 := by simpa [jmpC, Config.charge] using xf
        have g3 : (jmpC (bernOut O a false)).N 401 = c'.N 401 := by simpa [jmpC, Config.charge] using fq
        rw [bernX_pos f _ g1 (by rw [g2, g3]; omega), g2, g3, F1f, F0f]
      have := bern_avg (c'.N 401) hq' 0 (c'.N 401) (c'.N 403 + c'.N 403)
        (c'.N 401 - (c'.N 403 + c'.N 403)) (c'.N 403) (c'.N 401 - c'.N 403)
        (f (setN c' 402 1)) (f (setN c' 402 0)) (by omega) (by omega)
      rw [← bern_one (c'.N 401) hq' (f (setN c' 402 1)) (f (setN c' 402 0))] at this
      rw [e1, e2]; exact le_of_eq this
    · obtain ⟨⟨h403t, h406t⟩, h402f, h406f⟩ := hc.2 hlt
      rw [if_neg hlt] at xt
      have e1 : bernX f (jmpC (bernOut O a false)) = f (setN c' 402 1) := by
        rw [bernX_ne f _ (by simp [jmpC, Config.charge, h406f]), Vf 1 (by simpa [jmpC, Config.charge] using h402f)]
      have e2 : bernX f (jmpC (bernOut O a true)) =
          ((c'.N 403 + c'.N 403 - c'.N 401 : ℕ) : ENNReal) / (c'.N 401 : ENNReal) *
            f (setN c' 402 1) +
          ((c'.N 401 - (c'.N 403 + c'.N 403 - c'.N 401) : ℕ) : ENNReal) / (c'.N 401 : ENNReal) *
            f (setN c' 402 0) := by
        have g1 : (jmpC (bernOut O a true)).N 406 = 0 := by simp [jmpC, Config.charge, h406t, hh]
        have g2 : (jmpC (bernOut O a true)).N 403 = c'.N 403 + c'.N 403 - c'.N 401 := by
          simpa [jmpC, Config.charge] using xt
        have g3 : (jmpC (bernOut O a true)).N 401 = c'.N 401 := by simpa [jmpC, Config.charge] using tq
        rw [bernX_pos f _ g1 (by rw [g2, g3]; omega), g2, g3, F1t, F0t]
      have := bern_avg (c'.N 401) hq' (c'.N 403 + c'.N 403 - c'.N 401)
        (c'.N 401 - (c'.N 403 + c'.N 403 - c'.N 401)) (c'.N 401) 0 (c'.N 403) (c'.N 401 - c'.N 403)
        (f (setN c' 402 1)) (f (setN c' 402 0)) (by omega) (by omega)
      rw [← bern_one' (c'.N 401) hq' (f (setN c' 402 1)) (f (setN c' 402 0))] at this
      rw [e1, e2]; exact le_of_eq this
  · intro c' hh
    simp only [Cond.holds, decide_eq_false_iff_not] at hh
    rw [bernX_ne f c' hh]
    exact le_of_eq (bern_f_eq hf (fun i _ => rfl) rfl rfl rfl rfl rfl rfl)
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, -, -, -⟩ := bern_init O c
    have hN : ∀ i, i / 100 ≠ 4 → (bernInit O c).N i = c.N i :=
      fun i hi => i3 i (by omega) (by omega)
    rw [bernX_pos f _ i2 (by rw [i1, i3 401 (by omega) (by omega)]; exact ⟨hpq, hq⟩), i1,
      show (bernInit O c).N 401 = c.N 401 from i3 401 (by omega) (by omega),
      fset _ c 1 hN i4 i5 i6 i7 i8, fset _ c 0 hN i4 i5 i6 i7 i8]

theorem bern_acc (acc : Config → ℕ) (hacc : acc = Config.word ∨ acc = Config.bit) :
    (∀ y, acc (jmpC y) = acc y + 1) ∧
    (∀ y, acc ((Cond.njz 406).after y) = acc y + (1 + Nat.size (y.N 406))) ∧
    (∀ y b, y.N 403 ≤ y.N 401 → acc (bernOut O y b) ≤ acc y + (12 + 8 * Nat.size (2 * y.N 401))) ∧
    (∀ y, acc (bernInit O y) = acc y + (2 + Nat.size (y.N 400))) := by
  rcases hacc with rfl | rfl
  · refine ⟨fun y => rfl, fun y => rfl, fun y b h => (bern_out_cost O y b h).1,
      fun y => (bern_init O y).2.2.2.2.2.2.2.2.2.1⟩
  · refine ⟨fun y => rfl, fun y => rfl, fun y b h => (bern_out_cost O y b h).2,
      fun y => (bern_init O y).2.2.2.2.2.2.2.2.2.2⟩

theorem bern_half {X Y Z : ℕ} (h : X + Y ≤ 2 * Z) : ((X : ENNReal) + Y) / 2 ≤ Z := by
  refine ENNReal.div_le_of_le_mul ?_; rw [mul_comm]; exact_mod_cast h

def bernW (q : ℕ) : ℕ := 16 + 8 * Nat.size (2 * q)

noncomputable def bernY (acc : Config → ℕ) (q : ℕ) (c : Config) : ENNReal :=
  if c.N 403 ≤ c.N 401 ∧ c.N 401 = q then
    ((acc c + (if c.N 406 = 0 then 2 * bernW q + 4 else 2 + Nat.size (c.N 406)) : ℕ) : ENNReal)
  else ⊤

theorem bernY_pos (acc : Config → ℕ) (q : ℕ) (c : Config) (hg : c.N 403 ≤ c.N 401 ∧ c.N 401 = q) :
    bernY acc q c =
      ((acc c + (if c.N 406 = 0 then 2 * bernW q + 4 else 2 + Nat.size (c.N 406)) : ℕ) : ENNReal) := by
  unfold bernY; rw [if_pos hg]

theorem bern_cost (c : Config) (hpq : c.N 400 ≤ c.N 401) (acc : Config → ℕ)
    (hacc : acc = Config.word ∨ acc = Config.bit) (n : ℕ) :
    E O noExt bernCode n (fun x => (acc x : ENNReal)) (fun x => (acc x : ENNReal)) c ≤
      ((acc c + 3 * bernW (c.N 401) : ℕ) : ENNReal) := by
  obtain ⟨aj, aa, ao, ai⟩ := bern_acc O acc hacc
  set q := c.N 401 with hqdef
  have hE : E O noExt bernCode n (fun x => (acc x : ENNReal)) (fun x => (acc x : ENNReal)) c =
      E O noExt (.loop (.njz 406) bernBody) n (fun x => (acc x : ENNReal))
        (fun x => (acc x : ENNReal)) (bernInit O c) := by
    simp only [E, bern_sem_code]
  rw [hE]
  refine (E_loop_park (.njz 406) bernBody _ _ (bernY acc q) ?_ ?_ ?_ n (bernInit O c)).trans ?_
  · intro c'
    by_cases hg : c'.N 403 ≤ c'.N 401 ∧ c'.N 401 = q
    · rw [bernY_pos acc q c' hg]; exact_mod_cast Nat.le_add_right _ _
    · unfold bernY; rw [if_neg hg]; exact le_top
  · intro c' hh m
    simp only [Cond.holds, decide_eq_true_eq] at hh
    rw [bern_E_body]
    by_cases hg : c'.N 403 ≤ c'.N 401 ∧ c'.N 401 = q
    swap
    · unfold bernY; rw [if_neg hg]; exact le_top
    rw [bernY_pos acc q c' hg, if_pos hh]
    set a := (Cond.njz 406).after c' with ha
    have haN : a.N = c'.N := rfl
    have hacc_a : acc a = acc c' + 1 := by rw [ha, aa, hh]; simp
    obtain ⟨-, tq, -⟩ := bern_out_frame O a true
    obtain ⟨-, fq, -⟩ := bern_out_frame O a false
    have hc := bern_out_case O a
    have xt := bern_out_x O a true
    have xf := bern_out_x O a false
    rw [haN] at tq fq hc xt xf
    obtain ⟨hx, hq⟩ := hg
    have ct := ao a true (by rw [haN]; exact hx)
    have cf := ao a false (by rw [haN]; exact hx)
    rw [haN, hq] at ct cf
    have gt : (jmpC (bernOut O a true)).N 403 ≤ (jmpC (bernOut O a true)).N 401 ∧
        (jmpC (bernOut O a true)).N 401 = q := by
      show (bernOut O a true).N 403 ≤ (bernOut O a true).N 401 ∧ (bernOut O a true).N 401 = q
      rw [xt, tq, hq]; split_ifs <;> omega
    have gf : (jmpC (bernOut O a false)).N 403 ≤ (jmpC (bernOut O a false)).N 401 ∧
        (jmpC (bernOut O a false)).N 401 = q := by
      show (bernOut O a false).N 403 ≤ (bernOut O a false).N 401 ∧ (bernOut O a false).N 401 = q
      rw [xf, fq, hq]; split_ifs <;> omega
    rw [bernY_pos acc q _ gt, bernY_pos acc q _ gf, aj, aj]
    have eN : ∀ y, (jmpC y).N = y.N := fun _ => rfl
    simp only [eN]
    refine bern_half ?_
    rw [hacc_a] at ct cf
    unfold bernW at *
    by_cases hlt : c'.N 403 + c'.N 403 < c'.N 401
    · obtain ⟨⟨-, h406⟩, -, h406f⟩ := hc.1 hlt
      rw [h406, h406f, hh]; simp; omega
    · obtain ⟨⟨-, h406t⟩, -, h406f⟩ := hc.2 hlt
      rw [h406t, h406f, hh]; simp; omega
  · intro c' hh
    simp only [Cond.holds, decide_eq_false_iff_not] at hh
    by_cases hg : c'.N 403 ≤ c'.N 401 ∧ c'.N 401 = q
    · rw [bernY_pos acc q c' hg, if_neg hh, aj, aa]
      exact_mod_cast (by omega)
    · unfold bernY; rw [if_neg hg]; exact le_top
  · obtain ⟨i1, i2, i3, -⟩ := bern_init O c
    have h401 : (bernInit O c).N 401 = q := i3 401 (by omega) (by omega)
    rw [bernY_pos acc q _ (by rw [i1, h401]; exact ⟨hpq, rfl⟩), if_pos i2, ai]
    refine Nat.cast_le.mpr ?_
    have : Nat.size (c.N 400) ≤ Nat.size (2 * q) := Nat.size_le_size (by omega)
    unfold bernW; omega

end Spec

theorem bernCode_spec : BernSpec bernCode := by
  refine ⟨rfl, fun q => 3 * bernW q, ?_, fun O c hpq hq => ⟨fun n => bern_alldone O c n,
    fun lo f hf => bern_law O c hpq hq lo f hf, fun n => ⟨?_, ?_⟩⟩⟩
  · intro a b hab
    have : Nat.size (2 * a) ≤ Nat.size (2 * b) := Nat.size_le_size (by omega)
    simp only [bernW]; omega
  · exact bern_cost O c hpq Config.word (Or.inl rfl) n
  · exact bern_cost O c hpq Config.bit (Or.inr rfl) n

end HCLS

end


