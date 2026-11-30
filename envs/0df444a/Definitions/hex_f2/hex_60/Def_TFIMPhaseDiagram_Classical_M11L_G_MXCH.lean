-- Prove2me | Definitions.hex_f2.hex_60.Def_TFIMPhaseDiagram_Classical_M11L_G_MXCH
-- name    : TFIMPhaseDiagram_Classical_M11L_G_MXCH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:27:32.57106+00:00
-- url     : https://prove2.me/theorems/f260c5f8-3943-5933-bae2-228eb4186e16
-- title:
--   Theorem 11 program verification, module G_MXCH
-- statement:
--   Library module `G_MXCH` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_88.hex_1e.Def_TFIMPhaseDiagram_Classical_M11L_MB7c1a
import Definitions.hex_fb.hex_95.Def_TFIMPhaseDiagram_Classical_M11L_MB7c1b
import Definitions.hex_08.hex_f3.Def_TFIMPhaseDiagram_Classical_M11L_MB7c1c
import Definitions.hex_6c.hex_7a.Def_TFIMPhaseDiagram_Classical_M11L_MB7c2
import Definitions.hex_4c.hex_e6.Def_TFIMPhaseDiagram_Classical_M11L_MB7b
import Definitions.hex_19.hex_ee.Def_TFIMPhaseDiagram_Classical_M11L_MB7d
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma spec_pwb_d {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (i : ℕ) (k : ℕ) :
    ∀ R N, PWInv n inpf len i k (R, N) → DInv n inpf len i ((runList b_PWb0 ω t ⟨1051, R, N⟩).R, (runList b_PWb0 ω t ⟨1051, R, N⟩).N) := by
  intro R N h
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := spec_pwb_db ω t i k R N h
  obtain ⟨d1, d2, d3, d4, d5⟩ := spec_pwb_dc ω t i k R N h
  exact ⟨⟨⟨spec_pwb_da ω t i k R N h, t1, t2, t3, t4, t5, t6⟩, d1, d2⟩, d3, d4, d5⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_pwb {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) (i : ℕ) (k : ℕ) :
    Spec prog ω t 1051 (PWInv n inpf len i k) 37 1088
      (PWInv n inpf len i (k + 1)) := by
  refine blk split_PWb0 str_PWb0 prelen_PWb0 (by simp only [List.length_append, len_PWb0]) _ _ _ ?_
  intro R N h
  exact ⟨spec_pwb_d ω t i k R N h, spec_pwb_r ω t i k R N h⟩

lemma spec_pw {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t i : ℕ) :
    Spec prog ω t 1049 (PWInv n inpf len i 0) (2 + Mv n inpf * (1 + 38)) 1089 (PWInv n inpf len i (Mv n inpf)) := by
  have hinv : ∀ k ≤ Mv n inpf, ∀ x, PWInv n inpf len i k x → x.2 59 = k ∧ x.2 27 = Mv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun k _ x hx => ⟨hx.2.1, hx.1.1.1.2.2.2.1.1, hx.1.1.1.1.n3, hx.1.1.1.1.n2⟩
  have hbody : ∀ k < Mv n inpf, Spec prog ω (tau t (fun _ => 38) k + 1) 1051 (PWInv n inpf len i k) 38 1049
      (PWInv n inpf len i (k + 1)) := by
    intro k hk
    have hj : Spec prog ω (tau t (fun _ => 38) k + 1 + 37) 1088 (PWInv n inpf len i (k + 1)) 1 1049
        (PWInv n inpf len i (k + 1)) :=
      Spec.jmp _ 1088 1049 get_PWb1 _ (fun x hx => ⟨hx.1.1.1.1.n3, hx.1.1.1.1.n2⟩)
    exact Spec.seq' (spec_pwb (inpf := inpf) (len := len) ω _ i k) hj (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1049 1089 59 27 1051 get_PWh0 get_PWh1 (Mv n inpf) t (fun _ => 38)
    (PWInv n inpf len i) hinv hbody
  rwa [loopTime_const] at this

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma spec_dl {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) :
    Spec prog ω t 1004 (DInv n inpf len 0) (2 + n * (1 + (43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1))) 1116
      (DInv n inpf len n) := by
  have hinv : ∀ i ≤ n, ∀ x, DInv n inpf len i x → x.2 60 = i ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => ⟨hx.2.1, hx.1.1.1.n26, hx.1.1.1.n3, hx.1.1.1.n2⟩
  have hbody : ∀ i < n, Spec prog ω (tau t (fun _ => 43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1) i + 1) 1006
      (DInv n inpf len i) (43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1) 1004 (DInv n inpf len (i + 1)) := by
    intro i hi
    set t0 := tau t (fun _ => 43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1) i + 1
    have h1 := spec_dlb (inpf := inpf) (len := len) ω t0 i hi
    have h2 := spec_pw (n := n) (inpf := inpf) (len := len) ω (t0 + 43) i
    have h3 := spec_pwa (inpf := inpf) (len := len) ω (t0 + 43 + (2 + Mv n inpf * (1 + 38))) i hi
    have h4 : Spec prog ω (t0 + 43 + (2 + Mv n inpf * (1 + 38)) + 26) 1115 (DInv n inpf len (i + 1)) 1 1004
        (DInv n inpf len (i + 1)) :=
      Spec.jmp _ 1115 1004 get_PWa1 _ (fun x hx => ⟨hx.1.1.1.n3, hx.1.1.1.n2⟩)
    exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by ring)
  have := loop_gen (P := prog) (ω := ω) 1004 1116 60 26 1006 get_DLh0 get_DLh1 n t
    (fun _ => 43 + (2 + Mv n inpf * (1 + 38)) + 26 + 1) (DInv n inpf len) hinv hbody
  rwa [loopTime_const] at this

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section ChainDefs
variable (n : ℕ) (inpf : ℕ → ℝ)

def spv (d : ℝ) : ℝ := if d < 0 then -1 else 1

def Tbody : ℕ := 81 + Mv n inpf * (34 + 11 * n) + T9 (Mv n inpf)

def Tche : ℕ := 26 + n * (10 + n * (17 + 9 * Mv n inpf)) + 17 * n

def Tch : ℕ := 1 + (2 + (n + TTv n inpf) * (1 + Tbody n inpf)) + Tche n inpf

def uT (t j : ℕ) : ℕ := t + 2 + j * (1 + Tbody n inpf)

def sT (t j : ℕ) : ℕ := uT n inpf t j + 76 + Mv n inpf * (20 + 11 * n)

def siteOf (ω : Tape) (t j : ℕ) : ℕ :=
  if j < n then j else ⌊min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊

def suv (sc : ℝ) (j : ℕ) : ℝ := if j < n then 0 else sc

def fld (X : ℕ → ℕ → ℝ) (i k : ℕ) (su : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, Jf n inpf i j * X j k - Jf n inpf i i * X i k) * (su * (1 / (Mv n inpf : ℝ))) +
    hmv n inpf i

def cyc (cfa : ℕ → ℝ) (i : ℕ) : CycleParameters (Mv n inpf) :=
  .parity |ef n inpf i| (decide (cfa i = 1))

def wv (X : ℕ → ℕ → ℝ) (i : ℕ) (su : ℝ) : Fin (Mv n inpf) → Field :=
  fun k => .finite (fld n inpf X i k.val su)

def chX (cfa : ℕ → ℝ) (sc : ℝ) (ω : Tape) (t : ℕ) (X0 : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => X0
  | j + 1 =>
    fun a k => if a = siteOf n inpf ω t j then
        spv (dU (cyc n inpf cfa (siteOf n inpf ω t j))
          (wv n inpf (chX cfa sc ω t X0 j) (siteOf n inpf ω t j) (suv n sc j))
          (uOf ω (sT n inpf t j) (Mv n inpf)) k)
      else chX cfa sc ω t X0 j a k

def chFin (cfa : ℕ → ℝ) (sc : ℝ) (ω : Tape) (t : ℕ) : ℕ → ℕ → ℝ :=
  chX n inpf cfa sc ω t (fun _ _ => 0) (n + TTv n inpf)

def Wv (X : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      Jf n inpf i j * ∑ k ∈ Finset.range (Mv n inpf), X i k * X j k) * (1 / (Mv n inpf : ℝ)) / 2

def MSGv (X : ℕ → ℕ → ℝ) : ℝ := ∏ i ∈ Finset.range n, ((X i 0 - 1) * zv n inpf i + 1)

def chModN (r : ℕ) : Prop := r < 26 ∨ (57 ≤ r ∧ r ≤ 66) ∨ (72 ≤ r ∧ r ≤ 78)
def chModR (r : ℕ) : Prop :=
  r < 10 ∨ r = 15 ∨ r = 18 ∨ r = 19 ∨ r = 55 ∨ r = 59 ∨
    (XB n ≤ r ∧ r < XB n + n * Mv n inpf + Mv n inpf) ∨
    XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + (NBKv n inpf + 1) ≤ r

def FrCh (x y : Regs) : Prop :=
  (∀ r, ¬ chModN r → y.2 r = x.2 r) ∧ (∀ r, ¬ chModR n inpf r → y.1 r = x.1 r)

structure ChainPre (len : ℕ) (cfp : ℕ) (sc : ℝ) (ret : ℕ) (x : Regs) : Prop where
  hm2 : HM2 n inpf len (x.1, Function.update x.2 63 (T2 n))
  n67 : x.2 67 = cfp
  r14 : x.1 14 = sc
  n68 : x.2 68 = ret
  ret01 : ret = 0 ∨ ret = 1
  cfp_ge : 60 ≤ cfp
  cfp_lt : cfp + n ≤ XB n
  cf01 : ∀ i < n, x.1 (cfp + i) = 0 ∨ x.1 (cfp + i) = 1

end ChainDefs

section EstDefs
variable (n : ℕ) (inpf : ℕ → ℝ)

def NEL : ℕ := 2 * (RRv n inpf * (LLv n inpf * MSv n inpf))

def idxEL (e rho stg js : ℕ) : ℕ := ((e * RRv n inpf + rho) * LLv n inpf + stg) * MSv n inpf + js
def ceV (e : ℕ) : ℝ := if e = 0 then c1v n inpf else 1
def elE (c : ℕ) : ℕ := c / (RRv n inpf * (LLv n inpf * MSv n inpf))
def elStg (c : ℕ) : ℕ := c / MSv n inpf % LLv n inpf

def cfC (c : ℕ) : ℕ → ℝ :=
  if c < NEL n inpf then (if elE n inpf c = 0 then flv n inpf else fun _ => 0) else flv n inpf
def scC (c : ℕ) : ℝ :=
  if c < NEL n inpf then (elStg n inpf c : ℝ) * ceV n inpf (elE n inpf c) * (1 / Lr n inpf) else lamv n inpf

def Yv (Wc : ℕ → ℝ) (e rho : ℕ) : ℝ :=
  ∏ stg ∈ Finset.range (LLv n inpf),
    ((∑ js ∈ Finset.range (MSv n inpf),
        Real.exp (Wc (idxEL n inpf e rho stg js) * ceV n inpf e * (1 / Lr n inpf))) / (MSv n inpf : ℝ))

def bkv (y : ℝ) : ℕ := ⌊min ((Real.log y + Lr n inpf) / bwv n inpf) (NBKv n inpf : ℝ)⌋₊
def cntv (Wc : ℕ → ℝ) (e b : ℕ) : ℝ :=
  (((Finset.range (RRv n inpf)).filter (fun rho => bkv n inpf (Yv n inpf Wc e rho) = b)).card : ℝ)
def ansv (Wc : ℕ → ℝ) (e : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (NBKv n inpf),
    (if (∑ b' ∈ Finset.range (b + 1), cntv n inpf Wc e b') - ((CMv n inpf : ℝ) + 1) < 0 then 1 else 0)

def Ev (Wc : ℕ → ℝ) (e : ℕ) : ℝ := Real.exp (bwv n inpf * ansv n inpf Wc e - Lr n inpf)

def SAv (Wm Sm : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (NAv n inpf), Real.exp (Wm a * (1 / Lr n inpf)) * Sm a
def D0v : ℝ := ∏ k ∈ Finset.range n, trv n inpf k
def DFv : ℝ := ∏ k ∈ Finset.range n, dfv n inpf k

def Gv (E1 E2 SA : ℝ) : ℝ :=
  ((sigv n inpf n * DFv n inpf * E1) / (D0v n inpf * E2)) *
      ((SA / (NAv n inpf : ℝ) - 1) * ind2 (tg n inpf) + 1) * (1 - ind0 (tg n inpf)) +
    (D0v n inpf * E2) * ind0 (tg n inpf)

def OutG (Wc Sc : ℕ → ℝ) : ℝ :=
  Gv n inpf (Ev n inpf Wc 0) (Ev n inpf Wc 1)
    (SAv n inpf (fun a => Wc (NEL n inpf + a)) (fun a => Sc (NEL n inpf + a)))

end EstDefs

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section CH1
variable (n : ℕ) (inpf : ℕ → ℝ)

def HBv : ℕ := XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + (NBKv n inpf + 1)

lemma Mv_ge : 3 ≤ Mv n inpf := by unfold Mv; omega

structure GF (cfp : ℕ) (sc : ℝ) (ret : ℕ) (cfa : ℕ → ℝ) (x : Regs) : Prop where
  n26 : x.2 26 = n
  n27 : x.2 27 = Mv n inpf
  n35 : x.2 35 = AE n
  n38 : x.2 38 = ZF n
  n39 : x.2 39 = HM n
  n40 : x.2 40 = XB n
  n41 : x.2 41 = XB n + n * Mv n inpf
  n42 : x.2 42 = HBv n inpf
  n49 : x.2 49 = n + TTv n inpf
  n67 : x.2 67 = cfp
  n68 : x.2 68 = ret
  n70 : x.2 70 = 100
  n71 : x.2 71 = 100 + n
  n79 : x.2 79 = 2
  n80 : x.2 80 = 3
  n81 : x.2 81 = 4
  rowx : ∀ k < n, x.2 (100 + k) = XB n + k * Mv n inpf
  rowj : ∀ k < n, x.2 (100 + n + k) = JB n + k * n
  r14 : x.1 14 = sc
  r28 : x.1 28 = 1 / (Mv n inpf : ℝ)
  jf : ∀ i < n, ∀ j < n, x.1 (JB n + i * n + j) = Jf n inpf i j
  ae : ∀ k < n, x.1 (AE n + k) = |ef n inpf k|
  hm : ∀ k < n, x.1 (HM n + k) = hmv n inpf k
  zf : ∀ k < n, x.1 (ZF n + k) = zv n inpf k
  cf : ∀ i < n, x.1 (cfp + i) = cfa i

lemma FrCh.refl (x : Regs) : FrCh n inpf x x := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma FrCh.trans {x y z : Regs} (h1 : FrCh n inpf x y) (h2 : FrCh n inpf y z) : FrCh n inpf x z :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), fun r hr => (h2.2 r hr).trans (h1.2 r hr)⟩

lemma lt_sq {a b m : ℕ} (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  have : a * m + b < (a + 1) * m := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right m ha)

lemma gf_of {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 x : Regs} (h0 : ChainPre n inpf len cfp sc ret x0)
    (hf : FrCh n inpf x0 x) : GF n inpf cfp sc ret (fun i => x0.1 (cfp + i)) x := by
  obtain ⟨⟨⟨k2, k3, k79, k80, k81, k82, k26, k69, k33, k63, k29, k28, k30, k31, k32, k35, k36, k37, k38, k39, k40,
    k70, k71, copy, r10, r11, r49, r50, r51⟩, ⟨rowj, r25, r26, r27, ae, flf, zf, fl0⟩, ⟨a43, a29, a30, a12⟩,
    ⟨b27, b48, b28, b32, b44, b31⟩, ⟨c46, c45, c57⟩, ⟨d48, d49⟩, ⟨e47, e39, e52, e87, e58, e33⟩⟩,
    ⟨m41, m50, m51, m42, rowx⟩, hm⟩ := h0.hm2
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hu : ∀ r, r ≠ 63 → Function.update x0.2 63 (T2 n) r = x0.2 r := fun r hr => Function.update_of_ne hr _ _
  have NN : ∀ r, ¬ chModN r → r ≠ 63 → x.2 r = Function.update x0.2 63 (T2 n) r := by
    intro r hr h63; rw [hf.1 r hr, hu r h63]
  have RR : ∀ r, ¬ chModR n inpf r → x.1 r = x0.1 r := hf.2
  have hcp := h0.cfp_lt
  have hcfp := h0.cfp_ge
  simp only at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [NN 26 (by unfold chModN; omega) (by omega), k26]
  · rw [NN 27 (by unfold chModN; omega) (by omega), b27]
  · rw [NN 35 (by unfold chModN; omega) (by omega), k35]
  · rw [NN 38 (by unfold chModN; omega) (by omega), k38]
  · rw [NN 39 (by unfold chModN; omega) (by omega), k39]
  · rw [NN 40 (by unfold chModN; omega) (by omega), k40]
  · rw [NN 41 (by unfold chModN; omega) (by omega), m41]
  · rw [NN 42 (by unfold chModN; omega) (by omega), m42]; rfl
  · rw [NN 49 (by unfold chModN; omega) (by omega), d49]
  · rw [hf.1 67 (by unfold chModN; omega)]; exact h0.n67
  · rw [hf.1 68 (by unfold chModN; omega)]; exact h0.n68
  · rw [NN 70 (by unfold chModN; omega) (by omega), k70]
  · rw [NN 71 (by unfold chModN; omega) (by omega), k71]
  · rw [NN 79 (by unfold chModN; omega) (by omega), k79]
  · rw [NN 80 (by unfold chModN; omega) (by omega), k80]
  · rw [NN 81 (by unfold chModN; omega) (by omega), k81]
  · intro k hk; rw [NN (100 + k) (by unfold chModN; omega) (by omega), rowx k hk]
  · intro k hk; rw [NN (100 + n + k) (by unfold chModN; omega) (by omega), rowj k hk]
  · rw [RR 14 (by unfold chModR; omega)]; exact h0.r14
  · rw [RR 28 (by unfold chModR; omega), b28]
  · intro i hi j hj
    have hlt := lt_sq hi hj
    rw [RR _ (by unfold chModR; omega), show JB n + i * n + j = INB n + (3 + i * n + j) by omega,
      copy _ (by omega)]
    rfl
  · intro k hk; rw [RR _ (by unfold chModR; omega), ae k hk]
  · intro k hk; rw [RR _ (by unfold chModR; omega), hm k hk]
  · intro k hk; rw [RR _ (by unfold chModR; omega), zf k hk]
  · intro i hi; rw [RR _ (by unfold chModR; omega)]

lemma siteOf_lt (hn : 0 < n) (ω : Tape) (t j : ℕ) : siteOf n inpf ω t j < n := by
  unfold siteOf
  split_ifs with h
  · exact h
  · have h1 : min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1) ≤ (n : ℝ) - 1 := min_le_right _ _
    have h2 : (⌊min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by
      rcases le_or_gt 0 (min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)) with h0 | h0
      · exact (Nat.floor_le h0).trans h1
      · rw [Nat.floor_of_nonpos h0.le]; simp; exact_mod_cast hn
    have : (⌊min ((ω (uT n inpf t j)).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ : ℝ) < n := by linarith
    exact_mod_cast this

end CH1

section Cyc
variable {M : ℕ}

lemma valid_parity (η : ℝ) (p : Bool) (f : Fin M → ℝ) (hM : 0 < M) :
    ValidCycle (.parity |η| p) (fun k => Field.finite (f k)) := by
  refine ⟨abs_nonneg η, ?_⟩
  have hcomp : ∀ s : Spins M, compatible (fun k => Field.finite (f k)) s := fun s k => trivial
  have hnn : ∀ s : Spins M, 0 ≤ specWeight (.parity |η| p) (fun k => Field.finite (f k)) s := by
    intro s
    simp only [specWeight, pathCycleWeight, cycleWeight, hcomp, if_true]
    split_ifs
    · apply mul_nonneg _ (Real.exp_pos _).le
      unfold zeroCycleBase
      split_ifs <;> positivity
    · exact (Real.exp_pos _).le
  by_cases hη : |η| = 0
  · let s0 : Spins M := if p then oneJump false ⟨0, hM⟩ else fun _ => false
    apply Finset.sum_pos' (fun s _ => hnn s) ⟨s0, Finset.mem_univ _, ?_⟩
    simp only [specWeight, pathCycleWeight, hη, if_true, hcomp]
    apply mul_pos _ (Real.exp_pos _)
    unfold zeroCycleBase
    cases p
    · simp only [Bool.false_eq_true, if_false, s0]
      apply div_pos _ (by norm_num)
      apply lt_of_lt_of_le zero_lt_one
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun u : Bool => if (fun _ : Fin M => false) = (fun _ => u) then (1:ℝ) else 0)
        (fun u _ => by positivity) (Finset.mem_univ false))
      simp
    · simp only [if_true, s0]
      apply div_pos _ (by positivity)
      apply lt_of_lt_of_le zero_lt_one
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun u : Bool => ∑ r : Fin M, if oneJump false ⟨0, hM⟩ = oneJump u r then (1:ℝ) else 0)
        (fun u _ => Finset.sum_nonneg (fun r _ => by positivity)) (Finset.mem_univ false))
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun r : Fin M => if oneJump false ⟨0, hM⟩ = oneJump false r then (1:ℝ) else 0)
        (fun u _ => by positivity) (Finset.mem_univ ⟨0, hM⟩))
      simp
  · apply Finset.sum_pos' (fun s _ => hnn s) ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    simp only [specWeight, pathCycleWeight, hη, if_false, cycleWeight, hcomp, if_true]
    exact Real.exp_pos _

lemma cin_parity (η : ℝ) (p : Bool) (f : Fin M → ℝ) (i : ℕ) (hi : i < Lof (M := M) (.parity η p)) :
    (cycleInput (.parity η p) (fun k => Field.finite (f k))).getD i 0 =
      if i = 0 then (M : ℝ) else if i = 1 then 1 else if i = 2 then η else if i = 3 then (if p then 1 else 0)
      else if (i - 4) % 2 = 0 then 0 else (if h : (i - 4) / 2 < M then f ⟨(i - 4) / 2, h⟩ else 0) := by
  simp only [Lof] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h | h | h
  · subst h; rw [S15P.inp_0]; simp
  · subst h; rw [S15P.inp_1]; simp [tagOf]
  · subst h; rw [(S15P.inp_eta η p _).1]; simp
  · subst h; rw [(S15P.inp_eta η p _).2]; simp
  · have hk : (i - 4) / 2 < M := by omega
    have hF := S15P.inp_field (.parity η p) (fun k => Field.finite (f k)) ⟨(i - 4) / 2, hk⟩
    simp only [F0of] at hF
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos hk]
    split_ifs with h2
    · have e : 4 + 2 * ((i - 4) / 2) = i := by omega
      have := hF.1; rw [e] at this; rw [this]; rfl
    · have e : 4 + 2 * ((i - 4) / 2) + 1 = i := by omega
      have := hF.2; rw [e] at this; rw [this]; rfl

end Cyc

lemma spec_S {M : ℕ} (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hv : ValidCycle K w)
    (ω : Tape) (t : ℕ) (hb ob : ℕ) (x : Regs) (h24 : x.2 24 = hb) (h25 : x.2 25 = ob)
    (hinp : ∀ i < Lof K, x.1 (hb + i) = (cycleInput K w).getD i 0) (hob : 10 ≤ ob) (hobhb : ob + M ≤ hb) :
    Spec prog ω t 2 (fun y => y = x) (T9 M) 433
      (fun y => (∀ k < M, y.1 (ob + k) = dU K w (uOf ω t M) k) ∧
        (∀ r, 10 ≤ r → r < hb + Lof K → (r < ob ∨ ob + M ≤ r) → y.1 r = x.1 r) ∧
        (∀ r, 24 ≤ r → y.2 r = x.2 r) ∧ y.2 2 = 1 ∧ y.2 3 = 0) := by
  intro R N hx
  subst hx
  have hpre : SPre K w hb ob ⟨2, R, N⟩ := ⟨rfl, h24, h25, hinp, hob, hobhb⟩
  obtain ⟨hpc, hout, hfr, hN, h2, h3⟩ := sampler_run prog_agree K w hM hv ω t ⟨2, R, N⟩ hb ob hpre
  refine ⟨(exec prog ω t ⟨2, R, N⟩ (T9 M)).R, (exec prog ω t ⟨2, R, N⟩ (T9 M)).N, ?_, hout, hfr, hN, h2, h3⟩
  rw [← hpc]

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section CH2
variable (n : ℕ) (inpf : ℕ → ℝ)

def RowsEq (X : ℕ → ℕ → ℝ) (x : Regs) : Prop :=
  ∀ a < n, ∀ k < Mv n inpf, x.1 (XB n + a * Mv n inpf + k) = X a k

def Cpre (x0 : Regs) (X : ℕ → ℕ → ℝ) (j : ℕ) (x : Regs) : Prop :=
  FrCh n inpf x0 x ∧ x.2 57 = j ∧ x.2 2 = 1 ∧ x.2 3 = 0 ∧ RowsEq n inpf X x

lemma row_lt {a k m M : ℕ} (ha : a < m) (hk : k < M) : a * M + k < m * M := by
  have : a * M + k < (a + 1) * M := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_right M ha)

lemma HBv_eq : HBv n inpf = XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + (NBKv n inpf + 1) := rfl

def FLst (x0 : Regs) (cfp : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (kk : ℕ) (x : Regs) : Prop :=
  Cpre n inpf x0 X j x ∧ x.2 58 = s ∧ x.2 72 = JB n + s * n ∧ x.2 73 = XB n + s * Mv n inpf ∧ x.2 59 = kk ∧
    x.2 64 = HBv n inpf + 4 + 2 * kk ∧
    x.1 (HBv n inpf) = (Mv n inpf : ℝ) ∧ x.1 (HBv n inpf + 1) = 1 ∧ x.1 (HBv n inpf + 2) = |ef n inpf s| ∧
    x.1 (HBv n inpf + 3) = x0.1 (cfp + s) ∧ x.1 9 = hmv n inpf s ∧ x.1 8 = su * (1 / (Mv n inpf : ℝ)) ∧
    ∀ k < kk, x.1 (HBv n inpf + 4 + 2 * k) = 0 ∧ x.1 (HBv n inpf + 4 + 2 * k + 1) = fld n inpf X s k su

end CH2
end TFIMPhaseDiagram.Classical.M11

end
end


