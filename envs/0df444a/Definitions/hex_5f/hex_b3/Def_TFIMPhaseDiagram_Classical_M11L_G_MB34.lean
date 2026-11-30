-- Prove2me | Definitions.hex_5f.hex_b3.Def_TFIMPhaseDiagram_Classical_M11L_G_MB34
-- name    : TFIMPhaseDiagram_Classical_M11L_G_MB34
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:49.421684+00:00
-- url     : https://prove2.me/theorems/5fb32ab3-6649-58b1-8751-f7c05c556a2b
-- title:
--   Theorem 11 program verification, module G_MB34
-- statement:
--   Library module `G_MB34` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_40.hex_34.Def_TFIMPhaseDiagram_Classical_M11L_MB3b1
import Definitions.hex_72.hex_f5.Def_TFIMPhaseDiagram_Classical_M11L_MB3b21
import Definitions.hex_92.hex_21.Def_TFIMPhaseDiagram_Classical_M11L_MB3b22
import Definitions.hex_ea.hex_a2.Def_TFIMPhaseDiagram_Classical_M11L_MB3b23x
import Definitions.hex_13.hex_20.Def_TFIMPhaseDiagram_Classical_M11L_MB3b23y
import Definitions.hex_b1.hex_94.Def_TFIMPhaseDiagram_Classical_M11L_MB3b23z
import Definitions.hex_4f.hex_f5.Def_TFIMPhaseDiagram_Classical_M11L_MB3a
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma spec_stC {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t i : ℕ) (hi : i < n) :
    Spec prog ω t 649 (RSInv n inpf len i n) 128 777 (STInv n inpf len (i + 1)) := by
  have hP : prog = pre63 ++ ((b_RSa0c0 ++ (b_RSa0c1 ++ (b_RSa0c2 ++ b_RSa0c3))) ++ suf67) := by
    rw [split_RSa0c0, suf64, suf65, suf66]; simp only [List.append_assoc]
  have hstr : ∀ ins ∈ b_RSa0c0 ++ (b_RSa0c1 ++ (b_RSa0c2 ++ b_RSa0c3)), straight ins := by
    intro ins hins
    simp only [List.mem_append] at hins
    rcases hins with h | h | h | h
    · exact str_RSa0c0 ins h
    · exact str_RSa0c1 ins h
    · exact str_RSa0c2 ins h
    · exact str_RSa0c3 ins h
  refine blk hP hstr prelen_RSa0c0 (by simp only [List.length_append, len_RSa0c0, len_RSa0c1, len_RSa0c2,
    len_RSa0c3]) _ _ _ ?_
  intro R N h
  obtain ⟨a1, a2, a3, a4, a5⟩ := stC_stv1 ω t i hi R N h
  obtain ⟨b1, b2, b3, b4, b5⟩ := stC_stv2 ω t i hi R N h
  obtain ⟨d1, d2, d3⟩ := stC_stv3x ω t i hi R N h
  exact ⟨stC_core ω t i hi R N h, ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, d1, d2, stC_stv3y ω t i hi R N h,
    stC_stv3z ω t i hi R N h, d3⟩⟩

end TFIMPhaseDiagram.Classical.M11

end
end
section

end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

lemma spec_st {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (ω : Tape) (t : ℕ) :
    Spec prog ω t 547 (STInv n inpf len 0) (2 + n * (1 + (210 + n * 20))) 778 (STInv n inpf len n) := by
  have hinv : ∀ i ≤ n, ∀ x, STInv n inpf len i x → x.2 60 = i ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => ⟨hx.2.n60, hx.1.n26, hx.1.n3, hx.1.n2⟩
  have hbody : ∀ i < n, Spec prog ω (tau t (fun _ => 210 + n * 20) i + 1) 549 (STInv n inpf len i)
      (210 + n * 20) 547 (STInv n inpf len (i + 1)) := by
    intro i hi
    have h1 := spec_stA (inpf := inpf) (len := len) ω (tau t (fun _ => 210 + n * 20) i + 1) i hi
    have h2 := spec_rs (inpf := inpf) (len := len) ω (tau t (fun _ => 210 + n * 20) i + 1 + 79) i hi
    have h3 := spec_stC (inpf := inpf) (len := len) ω (tau t (fun _ => 210 + n * 20) i + 1 + 79 + (2 + n * 20)) i hi
    have h4 : Spec prog ω (tau t (fun _ => 210 + n * 20) i + 1 + 79 + (2 + n * 20) + 128) 777
        (STInv n inpf len (i + 1)) 1 547 (STInv n inpf len (i + 1)) :=
      Spec.jmp _ 777 547 get_RSa1 _ (fun x hx => ⟨hx.1.n3, hx.1.n2⟩)
    exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by ring)
  have := loop_gen (P := prog) (ω := ω) 547 778 60 26 549 get_STh0 get_STh1 n t (fun _ => 210 + n * 20)
    (STInv n inpf len) hinv hbody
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

section Par
variable (n : ℕ) (inpf : ℕ → ℝ)
set_option linter.unusedVariables false

def rnv : ℝ := rmax (fun k => rsv n inpf k n) n
def mfhv : ℝ := rmax (fun k => |hf n inpf k|) n
def mfev : ℝ := rmax (fun k => |ef n inpf k|) n
def setav : ℝ := ∑ k ∈ Finset.range n, |ef n inpf k|
def tcmv : ℝ := rmax (tcv n inpf) n

def LLv : ℕ := ⌊(n : ℝ) * rnv n inpf⌋₊ + 1
def Lr : ℝ := (LLv n inpf : ℝ)
def lamv : ℝ := 1 - 1 / Lr n inpf
def ncv : ℝ := (n : ℝ) * (rnv n inpf + mfhv n inpf + mfev n inpf)
def Bm : ℝ :=
  (tcmv n inpf + tcmv n inpf) * ((tcmv n inpf + tcmv n inpf + 1) * n + (setav n inpf + setav n inpf)) * 4 / inpf 1 +
    ncv n inpf * 30 / inpf 1 + (ncv n inpf * ncv n inpf * ncv n inpf * 2 / inpf 1 + 1) * 15 +
    (Lr n inpf + Lr n inpf) * mfev n inpf
def Mv : ℕ := ⌊Bm n inpf⌋₊ + 3
def bwv (n : ℕ) (inpf : ℕ → ℝ) : ℝ := inpf 1 / 100 / 5

def ceilg (x : ℝ) : ℕ := ⌊x⌋₊ + ⌊(if (⌊x⌋₊ : ℝ) - x < 0 then (1 : ℝ) else 0)⌋₊

def msx : ℝ := Real.exp 2 * 16 * Lr n inpf / (inpf 1 / 100 * (inpf 1 / 100))
def MSv : ℕ := ceilg (msx n inpf)
def cmx (n : ℕ) (inpf : ℕ → ℝ) : ℝ := Real.log (3 / inpf 2) * 16
def CMv (n : ℕ) (inpf : ℕ → ℝ) : ℕ := ceilg (cmx n inpf)
def RRv (n : ℕ) (inpf : ℕ → ℝ) : ℕ := CMv n inpf + CMv n inpf + 1
def epsp : ℝ := inpf 1 / (Lr n inpf * (MSv n inpf : ℝ) * 1920)
def TTv : ℕ := ⌊Real.log (((rnv n inpf + 1) * n + 1) / epsp n inpf) * 4 * Lr n inpf * n⌋₊ + 1
def NAv (n : ℕ) (inpf : ℕ → ℝ) : ℕ := ⌊Real.log (6 / inpf 2) * 6400 / (inpf 1 * inpf 1)⌋₊ + 1
def NBKv : ℕ := ⌊(Lr n inpf + Lr n inpf) / bwv n inpf⌋₊ + 2
def c1v : ℝ := (lamv n inpf - 1) * ind2 (tg n inpf) + 1

end Par

structure Arr (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop where
  rowj : ∀ k < n, x.2 (100 + n + k) = JB n + k * n
  r25 : x.1 25 = (reim n inpf n).1
  r26 : x.1 26 = (reim n inpf n).2
  r27 : x.1 27 = sigv n inpf n
  ae : ∀ k < n, x.1 (AE n + k) = |ef n inpf k|
  flf : ∀ k < n, x.1 (FLF n + k) = flv n inpf k
  zf : ∀ k < n, x.1 (ZF n + k) = zv n inpf k
  fl0 : ∀ k < n, x.1 (FL0 n + k) = 0

structure Stat (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop where
  r34 : x.1 34 = rnv n inpf
  r35 : x.1 35 = mfhv n inpf
  r36 : x.1 36 = mfev n inpf
  r37 : x.1 37 = setav n inpf
  r38 : x.1 38 = tcmv n inpf

def PA (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop :=
  x.2 43 = LLv n inpf ∧ x.1 29 = Lr n inpf ∧ x.1 30 = 1 / Lr n inpf ∧ x.1 12 = lamv n inpf
def PB (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop :=
  x.2 27 = Mv n inpf ∧ x.1 48 = (Mv n inpf : ℝ) ∧ x.1 28 = 1 / (Mv n inpf : ℝ) ∧ x.1 32 = bwv n inpf ∧
    x.2 44 = MSv n inpf ∧ x.1 31 = (MSv n inpf : ℝ)
def PC (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop :=
  x.2 46 = CMv n inpf ∧ x.2 45 = RRv n inpf ∧ x.1 57 = (CMv n inpf : ℝ) + 1
def PD (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop :=
  x.2 48 = TTv n inpf ∧ x.2 49 = n + TTv n inpf
def PE (n : ℕ) (inpf : ℕ → ℝ) (x : Regs) : Prop :=
  x.2 47 = NAv n inpf ∧ x.1 39 = (NAv n inpf : ℝ) ∧ x.2 52 = NBKv n inpf ∧ x.2 87 = NBKv n inpf + 1 ∧
    x.1 58 = (NBKv n inpf : ℝ) ∧ x.1 33 = c1v n inpf

lemma post_st {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (x : Regs) (h : STInv n inpf len n x) :
    Core n inpf len x ∧ Arr n inpf x ∧ Stat n inpf x :=
  ⟨h.1, ⟨h.2.rowj, h.2.r25, h.2.r26, h.2.r27, h.2.ae, h.2.flf, h.2.zf, h.2.fl0⟩,
    ⟨h.2.r34, h.2.r35, h.2.r36, h.2.r37, h.2.r38⟩⟩

end TFIMPhaseDiagram.Classical.M11

end
end


