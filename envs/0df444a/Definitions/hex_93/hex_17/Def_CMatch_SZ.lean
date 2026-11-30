-- Prove2me | Definitions.hex_93.hex_17.Def_CMatch_SZ
-- name    : CMatch_SZ
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:50:34.0471+00:00
-- url     : https://prove2.me/theorems/9317b972-5487-54e2-9eb8-613c7e68bd28
-- title:
--   Catalytic matching: matching number in CLP
-- statement:
--   Top-level program computing the matching number $\nu(G)$ (Phase 1 on the input graph, output of $\nu$ in binary, restoration) and its correctness, giving `matching_size_final : InCLP graphDomain matchingSizeRelation`. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_e8.hex_2b.Def_CMatch_TPA
import Definitions.hex_2e.hex_80.Def_CMatch_TPB
import Definitions.hex_31.hex_24.Def_CMatch_FINAL

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
def szEmitLoop : Prog NR :=
  .loop (.neg (.zero T0)) (.seq (.ite (.odd T0) (.op (.emit true)) (.op (.emit false))) (.op (.shr T0)))
def szEmitP : Prog NR := .seq (.op (.shr T0)) szEmitLoop
theorem sz_emit_loop (v : ℕ) : ∀ s : St NR, s.reg T0 = v →
    ∃ s' t, Exec x w szEmitLoop s s' t ∧ s'.out = s.out ++ natBits v ∧ s'.cat = s.cat ∧ t ≤ 4 * v + 1 := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro s hv
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · subst h0
      refine ⟨s, 1, Exec.loopF (by simp [Cond.eval, hv]), by simp [natBits], rfl, by omega⟩
    · set b : Bool := (v % 2 == 1) with hb
      have hb1 : Exec x w (.ite (.odd T0) (.op (.emit true)) (.op (.emit false))) s
          { s with out := s.out ++ [b] } 2 := by
        by_cases hodd : v % 2 = 1
        · have := Exec.iteT (x := x) (w := w) (q := (Prog.op (Op.emit false)))
            (show (Cond.odd T0).eval x s = true by simp [Cond.eval, hv, hodd]) (Exec.op (Op.emit true) s)
          rw [show b = true from by simp [hb, hodd]]; simpa [Op.sem] using this
        · have := Exec.iteF (x := x) (w := w) (p := (Prog.op (Op.emit true)))
            (show (Cond.odd T0).eval x s = false by simp [Cond.eval, hv, hodd]) (Exec.op (Op.emit false) s)
          rw [show b = false from by simp [hb, hodd]]; simpa [Op.sem] using this
      set s1 : St NR := { s with out := s.out ++ [b] } with hs1
      have hsh := Exec.op (x := x) (w := w) (Op.shr T0) s1
      set s2 := (Op.shr T0).sem x w s1 with hs2
      have hv2 : s2.reg T0 = v / 2 := by simp [hs2, Op.sem, setReg, hs1, hv]
      obtain ⟨s', t, he, ho, hc, ht⟩ := ih (v / 2) (Nat.div_lt_self hpos (by norm_num)) s2 hv2
      refine ⟨s', _, Exec.loopT (by simp [Cond.eval, hv]; omega) (Exec.seq hb1 hsh) he, ?_, ?_, ?_⟩
      · rw [ho]
        have hs2o : s2.out = s.out ++ [b] := by simp [hs2, Op.sem, setReg, hs1]
        rw [hs2o]
        have hd : natBits v = b :: natBits (v / 2) := by
          unfold natBits
          rw [Nat.digits_def' (by norm_num) hpos]
          simp [hb]
        rw [hd]; simp
      · rw [hc]; simp [hs2, Op.sem, setReg, hs1]
      · omega
theorem sz_emit (v : ℕ) (s : St NR) (hv : s.reg T0 = 2 * v) :
    ∃ s' t, Exec x w szEmitP s s' t ∧ s'.out = s.out ++ natBits v ∧ s'.cat = s.cat ∧ t ≤ 4 * v + 2 := by
  have h1 := Exec.op (x := x) (w := w) (Op.shr T0) s
  have hv1 : ((Op.shr T0).sem x w s).reg T0 = v := by simp [Op.sem, setReg, hv]
  obtain ⟨s', t, he, ho, hc, ht⟩ := sz_emit_loop (x := x) (w := w) v _ hv1
  refine ⟨s', _, Exec.seq h1 he, ?_, ?_, by omega⟩
  · rw [ho]; simp [Op.sem, setReg]
  · rw [hc]; simp [Op.sem, setReg]
def szMainP (L : LibOps) (P1 : P1Ops) : Prog NR :=
  .seq (slProg L preA) (.seq (P1.fwd 64) (.seq (slProg L saveR) (.seq (P1.restore 64) szEmitP)))
def szMainCost (n L C w : ℕ) : ℕ :=
  preA.length * (20 * (w + 2)) + (pc n L C w 40 + (saveR.length * (20 * (w + 2)) + (pc n L C w 40 +
    (4 * n + 2))))
theorem szMain_ok (L : LibOps) (hL : LibOK L) (P1 : P1Ops) (hP1 : P1OK P1) (hTN : TwoNuLe)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hx : x = graphBits G) (s : St NR) (hs : StdPre x w n s)
    (hout : s.out = []) :
    Terminates x w (szMainP L P1) s (fun s' => s'.cat = s.cat ∧ matchingSizeRelation x s'.out)
      (szMainCost n x.length s.cat.length w) := by
  have hs0 := hs
  obtain ⟨hn, hlen, hgl, hreg, hheads, hU, hW⟩ := hs0
  have hb := gBounds_of n s.cat.length w hn hW hU
  have hA := hb.hA
  have hw : w ≠ 0 := by intro h; subst h; have := hA 1 (by have := hb.hV; omega); simp at this
  have hp0 : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  have hnB : n < 2 ^ w := hA _ (by have := hb.hV; nlinarith)
  have hgRB : gRB n < 2 ^ w := hA _ (by have := hb.hRB; unfold gRB; omega)
  unfold szMainP szMainCost
  refine Terminates.seq (slProg_ok L hL preA s s.reg (fun _ _ => rfl) ?_ hreg hheads.1 hheads.2)
    fun s1 h1 => ?_
  · simp [preA, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff,
      scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0]
    exact hreg _
  obtain ⟨e1, c1, o1, r1, k1h, k1c⟩ := h1
  have k1 : HeadsOK x s1 := ⟨k1h, k1c⟩
  have g1 : ∀ q : Reg, q.val < 16 → s1.reg q = s.reg q := by
    intro q hq
    rw [e1 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [preA, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have v1 : s1.reg RDd = 0 ∧ s1.reg RDim = n ∧ s1.reg P1Base = 0 := by
    have hRN := hgl.1
    simp only [RN] at hRN
    refine ⟨?_, ?_, ?_⟩ <;> (rw [e1 _ (by unfold Scr; decide)]; simp [preA, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hRN])
  have std1 : StdPre x w n s1 := stdPre_of hs g1 r1 k1 (by rw [c1])
  refine Terminates.seq (Terminates.bnd (hP1.ok x w n G 0 0 64 s1 hx std1 v1.1 (by rw [v1.2.1]; rfl) (by omega)
    v1.2.2 (by unfold p1Size gEB; omega) (by norm_num) (by norm_num)) (le_of_eq (by rw [c1])))
    fun s2 h2 => ?_
  obtain ⟨hpost2, hrest2⟩ := h2
  obtain ⟨hr2, hrank2, hsw2, hsp2, hfld2, hval2, hlen2, hcat2, hfr2, hbase2, hout2, hreg2, hheads2⟩ := hpost2
  have g2 : ∀ q : Reg, q.val < 16 → s2.reg q = s1.reg q := fun q hq =>
    hfr2 q (by unfold ParamReg; omega) (by unfold P1Reg; omega) (by unfold Scr; omega)
  have hr : s2.reg P1Rank = 2 * matchingNumber G := by rw [hr2, matchingNumber_dummyG_zero]
  refine Terminates.seq (slProg_ok L hL saveR s2 s2.reg (fun _ _ => rfl) ?_ hreg2 hheads2.1 hheads2.2)
    fun s3 h3 => ?_
  · simp [saveR, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0]
    exact hreg2 _
  obtain ⟨e3, c3, o3, r3, k3h, k3c⟩ := h3
  have k3 : HeadsOK x s3 := ⟨k3h, k3c⟩
  have g3 : ∀ q : Reg, q.val < 16 → s3.reg q = s2.reg q := by
    intro q hq
    rw [e3 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [saveR, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have p3 : ∀ q : Reg, P1Reg q → s3.reg q = s2.reg q := by
    intro q hq
    unfold P1Reg at hq
    rw [e3 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 36 48 (by simp only [saveR, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) hq]
  have t3 : s3.reg T0 = 2 * matchingNumber G := by
    rw [e3 _ (by unfold Scr; decide)]; simp only [P1Rank, T0] at hr; simp [saveR, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hr]
  have std3 : StdPre x w n s3 :=
    stdPre_of hs (fun q hq => (g3 q hq).trans ((g2 q hq).trans (g1 q hq))) r3 k3 (by rw [c3, hlen2, c1])
  refine Terminates.seq (Terminates.bnd (hrest2 s3 std3 p3 (by rw [c3]) (fun i _ _ => by rw [c3]))
    (le_of_eq (by rw [c1]))) fun s4 h4 => ?_
  obtain ⟨hlen4, hcat4, hfr4, hout4, hreg4, hheads4⟩ := h4
  have g4 : ∀ q : Reg, q.val < 16 → s4.reg q = s3.reg q := fun q hq =>
    hfr4 q (by unfold ParamReg; omega) (by unfold P1Reg; omega) (by unfold Scr; omega)
  have t4 : s4.reg T0 = 2 * matchingNumber G := by
    rw [hfr4 T0 (by unfold ParamReg T0; decide) (by unfold P1Reg T0; decide) (by unfold Scr T0; decide), t3]
  have cat4 : s4.cat = s.cat := by
    apply list_ext_getD (by rw [hlen4, c3, hlen2, c1])
    intro i
    rw [hcat4 i]
    split_ifs with hi
    · rw [c1]
    · rw [c3, hcat2 i (by omega), c1]
  have gl4 : ∀ q : Reg, q.val < 16 → s4.reg q = s.reg q := fun q hq =>
    (g4 q hq).trans ((g3 q hq).trans ((g2 q hq).trans (g1 q hq)))
  have hRN4 : s4.reg (rg 1) = n := (gl4 (rg 1) (by rw [rg_val_eq]; omega)).trans hgl.1
  have hRRB4 : s4.reg (rg 12) = gRB n := (gl4 (rg 12) (by rw [rg_val_eq]; omega)).trans hgl.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s5, t5, he5, ho5, hc5, ht5⟩ := sz_emit (x := x) (w := w) (matchingNumber G) s4 t4
  refine ⟨s5, t5, he5, ⟨by rw [hc5, cat4], ?_⟩, ?_⟩
  · rw [ho5, hout4, o3, hout2, o1, hout, List.nil_append]
    exact ⟨n, G, hx, rfl⟩
  · have := hTN G; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
def szProg (L : LibOps) (P1 : P1Ops) : Prog NR :=
  .seq (cntP RN) (.ite (.zero RN) .skip (.seq (globP L) (szMainP L P1)))
theorem sz_main_of_gen (D : List Bool → Prop) (Rel : List Bool → List Bool → Prop) (hC : CompileCorrect)
    (hA : ∃ (P : Prog 512) (c Ct k : ℕ) (p : Polynomial ℕ), 1 ≤ c ∧
      ∀ x, D x → ∀ τ : List Bool, τ.length = p.eval x.length →
        ∃ (s' : St 512) (t : ℕ), Exec x (c * logBudget x.length) P (initSt x τ) s' t ∧
          s'.cat = τ ∧ Rel x s'.out ∧ t ≤ Ct * (x.length + 2) ^ k) :
    InCLP D Rel := by
  obtain ⟨P, c, Ct, k, p, hc, hP⟩ := hA
  obtain ⟨M, A, B, hM⟩ := hC 512 c (by norm_num) hc P
  refine ⟨M, 2 * A * (Ct + 1) + B + 1, k + 2, p, by omega, ?_⟩
  intro x hx τ hτ
  obtain ⟨s', t, hE, hcat, hR, ht⟩ := hP x hx τ hτ
  obtain ⟨t', ht', ⟨cfg, hrun, hst, hcc, hco⟩, hwb⟩ := hM x τ s' t hE
  have hlog : logBudget x.length + 1 ≤ 2 * (x.length + 2) := by
    unfold logBudget
    have h3 : Nat.log 2 (x.length + 2) < x.length + 2 := Nat.log_lt_self 2 (by omega)
    omega
  refine ⟨t', ?_, cfg, hrun, hst, hcc ▸ hcat ▸ rfl, hco ▸ hR, ?_⟩
  · set y := x.length + 2 with hy
    have hy1 : 1 ≤ y := by omega
    have hyk : 1 ≤ y ^ k := Nat.one_le_pow _ _ hy1
    have h1 : t + x.length + 2 ≤ (Ct + y) * y ^ k := by
      have : y ≤ y * y ^ k := Nat.le_mul_of_pos_right _ hyk
      nlinarith
    have h2 : A * (logBudget x.length + 1) * (t + x.length + 2) ≤ A * (2 * y) * ((Ct + y) * y ^ k) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog) h1
    have h3 : A * (2 * y) * ((Ct + y) * y ^ k) ≤ 2 * A * (Ct + 1) * y ^ (k + 2) := by
      have : (Ct + y) ≤ (Ct + 1) * y := by nlinarith
      calc A * (2 * y) * ((Ct + y) * y ^ k) = 2 * A * (Ct + y) * (y * y ^ k) := by ring
        _ ≤ 2 * A * ((Ct + 1) * y) * (y * y ^ k) := by gcongr
        _ = 2 * A * (Ct + 1) * y ^ (k + 2) := by ring
    have h4 : 2 * A * (Ct + 1) * y ^ (k + 2) ≤ (2 * A * (Ct + 1) + B + 1) * y ^ (k + 2) := by
      gcongr; omega
    omega
  · intro s hs c' hc'
    have := hwb s hs c' hc'
    calc c'.workHead < B * logBudget x.length := this
      _ ≤ (2 * A * (Ct + 1) + B + 1) * logBudget x.length := by gcongr; omega
theorem sz_algorithm_exists (L : LibOps) (P1 : P1Ops) (hL : LibOK L) (hP1 : P1OK P1)
    (hTN : TwoNuLe) :
    ∃ (P : Prog 512) (c Ct k : ℕ) (p : Polynomial ℕ), 1 ≤ c ∧
      ∀ x, graphDomain x → ∀ τ : List Bool, τ.length = p.eval x.length →
        ∃ (s' : St 512) (t : ℕ), Exec x (c * logBudget x.length) P (initSt x τ) s' t ∧
          s'.cat = τ ∧ matchingSizeRelation x s'.out ∧ t ≤ Ct * (x.length + 2) ^ k := by
  refine ⟨szProg L P1, 593, 2000, 4000, (Polynomial.X + 2) ^ 72, by norm_num, ?_⟩
  rintro x ⟨n, G, hx⟩ τ hτ
  rw [poly_eval] at hτ
  set w := 593 * logBudget x.length with hwdef
  have hlenx : x.length = n + 1 + n * n := by rw [hx, graphBits_length]
  have hx2 : x[n]? = some false := by rw [hx]; exact graphBits_get_n G
  have hx1 : ∀ k, k < n → x[k]? = some true := fun k hk => by rw [hx]; exact graphBits_get_lt G k hk
  have hRN0 : (initSt x τ : St NR).reg RN = 0 := by simp [initSt, RN, rg]
  have hX1 : 1 ≤ (x.length + 2) ^ 4000 := Nat.one_le_pow _ _ (by omega)
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · 
    subst hn0
    have hc := cnt_exec (w := w) RN 0 hx1 hx2 (Nat.pos_of_ne_zero (by positivity)) (initSt x τ) rfl hRN0
    refine ⟨_, _, .seq hc (.iteT (by simp [Cond.eval]) (.skip _)), rfl, ?_, by omega⟩
    show matchingSizeRelation x []
    refine ⟨0, G, hx, ?_⟩
    have := hTN G
    have h0 : matchingNumber G = 0 := by omega
    rw [h0]; rfl
  · obtain ⟨hU, hW, hpc⟩ := width_bounds n hn
    simp only [← hlenx] at hU hW hpc
    have hw' : 593 * (Nat.log 2 (x.length + 2) + 1) = w := rfl
    rw [hw', ← hτ] at hW hpc
    rw [← hτ] at hU
    have hb := gBounds_of n τ.length w hn hW hU
    have hA := hb.hA
    have hnB : n < 2 ^ w := hA _ (by have := hb.hV; omega)
    have hc := cnt_exec (w := w) RN n hx1 hx2 hnB (initSt x τ) rfl hRN0
    set sc : St NR := { setReg (initSt x τ) RN n with ih := n + 1 } with hsc
    have hregc : RegOK w sc := by
      intro q
      simp only [hsc, setReg, initSt]
      by_cases h : q = RN
      · subst h; simpa using hnB
      · rw [Function.update_of_ne h]
        split_ifs
        · apply hA
          have : x.length + 2 ≤ τ.length := by
            rw [hτ]; exact Nat.le_self_pow (by norm_num) _
          exact le_trans this (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _)
            (Nat.le_add_right _ _)))
        · exact Nat.pos_of_ne_zero (by positivity)
    have hhc : HeadsOK x sc :=
      ⟨show n + 1 ≤ x.length + 1 by rw [hlenx]; omega, show (0 : ℕ) ≤ τ.length from Nat.zero_le _⟩
    have hRNc : sc.reg RN = n := by simp [hsc]
    obtain ⟨s1, t1, he1, ⟨hg1, hc1, ho1, hr1, hh1⟩, ht1⟩ := glob_ok L hL hb sc hRNc hregc hhc
    have hc1' : s1.cat = τ := by rw [hc1, hsc]; rfl
    have ho1' : s1.out = [] := by rw [ho1, hsc]; rfl
    have hstd : StdPre x w n s1 := ⟨hn, hlenx, hg1, hr1, hh1, by rw [hc1']; exact hU, by rw [hc1']; exact hW⟩
    obtain ⟨s2, t2, he2, ⟨hc2, hm2⟩, ht2⟩ := szMain_ok L hL P1 hP1 hTN G hx s1 hstd ho1'
    refine ⟨s2, _, .seq hc (.iteF (by simp [Cond.eval, hsc, hn.ne']) (.seq he1 he2)),
      by rw [hc2, hc1'], hm2, ?_⟩
    rw [hc1'] at ht2
    have hb1 := hpc 1
    have hb40 := hpc 40
    have hb50 := hpc 50
    set Y := (x.length + 2) ^ 80 with hY
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
    have e40 : (x.length + 2) ^ (80 * 40) = Y ^ 40 := by rw [hY, ← pow_mul]
    have e50 : (x.length + 2) ^ (80 * 50) = Y ^ 50 := by rw [hY, ← pow_mul]
    rw [e40] at hb40; rw [e50] at hb50
    have hYY : Y ≤ Y ^ 50 := Nat.le_self_pow (by norm_num) Y
    have hY40 : Y ^ 40 ≤ Y ^ 50 := Nat.pow_le_pow_right hY1 (by norm_num)
    have hk : (x.length + 2) ^ 4000 = Y ^ 50 := by rw [hY, ← pow_mul]
    rw [hk]
    replace hb1 : 2 ^ gB n + x.length + τ.length + gK n + w + 16 ≤ Y := by
      have := hb1; simp only [pc, pow_one, Nat.mul_one] at this; exact this
    have hlgb : gLg n ≤ gB n := by unfold gB; omega
    have hb2 : gB n < 2 ^ gB n := Nat.lt_two_pow_self
    unfold szMainCost at ht2
    unfold globCost at ht1
    simp only [preA, saveR, List.length_cons, List.length_nil] at ht2
    have hnx : n ≤ x.length := by omega
    omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem matching_size_final : InCLP graphDomain matchingSizeRelation :=
  sz_main_of_gen graphDomain matchingSizeRelation compileCorrect
    (sz_algorithm_exists zfL zfP1 libOK zfP1_ok twoNuLe)
end CatalyticMatching.Impl
end


