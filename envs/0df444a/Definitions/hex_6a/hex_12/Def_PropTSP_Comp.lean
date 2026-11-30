-- Prove2me | Definitions.hex_6a.hex_12.Def_PropTSP_Comp
-- name    : PropTSP_Comp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:30:51.399814+00:00
-- url     : https://prove2.me/theorems/6a124336-4147-46ca-add0-6cdd467244eb
-- title:
--   Proportional TSP: verified compiler from HL to the RAM model
-- statement:
--   A verified compiler from the structured language HL to the platform RAM model of Fang–Guo–Lu–Yao. Every terminating HL execution with clock value $c$ is simulated by a halting RAM run of at most $16c+16$ steps with the same output.
--
--   On rational inputs, each register holds a sum of at most $W$ input values. Hence the bit cost of every step is bounded by a polynomial in the program length, the input bit size, the bound $M$ on natural-number values, and $W$.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_85.hex_11.Def_PropTSP_Base
section
namespace PTSP
open ProportionalTSP.Exact
namespace Comp
open RAM
def tst : Cond → ℕ → Instruction
  | .nle a b, t => .nle a b t
  | .nlt a b, t => .nle b a t
  | .rle a b, t => .rle a b t
  | .rlt a b, t => .rle b a t
def pos : Cond → Bool
  | .nle _ _ => true
  | .rle _ _ => true
  | .nlt _ _ => false
  | .rlt _ _ => false
def addrCode (A i : ℕ) : List Instruction :=
  [.nadd 1001 i i, .nadd 1001 1001 1001, .nadd 1001 1001 1001, .nadd 1001 1001 1001,
   .nadd 1001 1001 1001, .nadd 1001 1001 1001, .nconst 1000 (1024 + A), .nadd 1000 1000 1001]
def clen : Stmt → ℕ
  | .skip => 0
  | .nconst .. => 1
  | .nadd .. => 1
  | .naddi .. => 2
  | .nsub .. => 1
  | .nsubi .. => 2
  | .nhalf .. => 1
  | .ncopy .. => 2
  | .nget .. => 9
  | .nset .. => 9
  | .nin .. => 1
  | .rzero .. => 1
  | .radd .. => 1
  | .rcopy .. => 2
  | .rin .. => 1
  | .emit .. => 1
  | .seq s t => clen s + clen t
  | .ite _ s t => clen s + clen t + 2
  | .loop c s => if pos c then clen s + 3 else clen s + 2
def compile : Stmt → ℕ → Program
  | .skip, _ => []
  | .nconst x v, _ => [.nconst x v]
  | .nadd x y z, _ => [.nadd x y z]
  | .naddi x y c, _ => [.nconst 1000 c, .nadd x y 1000]
  | .nsub x y z, _ => [.nsub x y z]
  | .nsubi x y c, _ => [.nconst 1000 c, .nsub x y 1000]
  | .nhalf x y, _ => [.nhalf x y]
  | .ncopy x y, _ => [.nconst 1000 0, .nadd x y 1000]
  | .nget x A i, _ => addrCode A i ++ [.nload x 1000]
  | .nset A i y, _ => addrCode A i ++ [.nstore 1000 y]
  | .nin x i, _ => [.nread x i]
  | .rzero x, _ => [.rzero x]
  | .radd x y z, _ => [.radd x y z]
  | .rcopy x y, _ => [.rzero 1023, .radd x y 1023]
  | .rin x i, _ => [.rread x i]
  | .emit x, _ => [.emit x]
  | .seq s t, b => compile s b ++ compile t (b + clen s)
  | .ite c s t, b =>
      if pos c then
        tst c (b + clen t + 2) :: (compile t (b + 1) ++
          (.jump (b + clen s + clen t + 2) :: compile s (b + clen t + 2)))
      else
        tst c (b + clen s + 2) :: (compile s (b + 1) ++
          (.jump (b + clen s + clen t + 2) :: compile t (b + clen s + 2)))
  | .loop c s, b =>
      if pos c then
        tst c (b + 2) :: .jump (b + clen s + 3) :: (compile s (b + 2) ++ [.jump b])
      else
        tst c (b + clen s + 2) :: (compile s (b + 1) ++ [.jump b])
theorem compile_length (s : Stmt) (b : ℕ) : (compile s b).length = clen s := by
  induction s generalizing b with
  | seq s t ihs iht => simp [compile, clen, ihs, iht]
  | ite c s t ihs iht => cases h : pos c <;> simp [compile, clen, h, ihs, iht] <;> omega
  | loop c s ih => cases h : pos c <;> simp [compile, clen, h, ih]
  | _ => simp [compile, clen, addrCode]
def CodeAt (P : Program) (b : ℕ) (code : List Instruction) : Prop :=
  ∀ i (h : i < code.length), P[b + i]? = some code[i]
theorem CodeAt.cons {P : Program} {b : ℕ} {x : Instruction} {L : List Instruction}
    (h : CodeAt P b (x :: L)) : P[b]? = some x ∧ CodeAt P (b + 1) L := by
  refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
  have := h (i + 1) (by simp; omega)
  simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
theorem CodeAt.append {P : Program} {b : ℕ} {L₁ L₂ : List Instruction}
    (h : CodeAt P b (L₁ ++ L₂)) : CodeAt P b L₁ ∧ CodeAt P (b + L₁.length) L₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := h i (by simp; omega)
    rw [this, List.getElem_append_left hi]
  · have := h (L₁.length + i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem_append_right (by omega)]
    simp
section steps
variable {K : Type} [Zero K] [Add K] [LE K] [DecidableLE K] {P : Program} {I : Input K}
  {c : Config K}
theorem step_nconst {d v : ℕ} (h : P[c.pc]? = some (.nconst d v)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat d v } := by
  simp only [step, h]
theorem step_nadd {d a b : ℕ} (h : P[c.pc]? = some (.nadd d a b)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat d (c.nat a + c.nat b) } := by
  simp only [step, h]
theorem step_nsub {d a b : ℕ} (h : P[c.pc]? = some (.nsub d a b)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat d (c.nat a - c.nat b) } := by
  simp only [step, h]
theorem step_nhalf {d a : ℕ} (h : P[c.pc]? = some (.nhalf d a)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat d (c.nat a / 2) } := by
  simp only [step, h]
theorem step_nload {d a : ℕ} (h : P[c.pc]? = some (.nload d a)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat d (c.nat (c.nat a)) } := by
  simp only [step, h]
theorem step_nstore {a b : ℕ} (h : P[c.pc]? = some (.nstore a b)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat (c.nat a) (c.nat b) } := by
  simp only [step, h]
theorem step_nread {d a : ℕ} (h : P[c.pc]? = some (.nread d a)) :
    step P I c = { c with pc := c.pc + 1, nat := Function.update c.nat d (I.naturals.getD (c.nat a) 0) } := by
  simp only [step, h]
theorem step_rzero {d : ℕ} (h : P[c.pc]? = some (.rzero d)) :
    step P I c = { c with pc := c.pc + 1, reg := Function.update c.reg d 0 } := by
  simp only [step, h]
theorem step_radd {d a b : ℕ} (h : P[c.pc]? = some (.radd d a b)) :
    step P I c = { c with pc := c.pc + 1, reg := Function.update c.reg d (c.reg a + c.reg b) } := by
  simp only [step, h]
theorem step_rread {d a : ℕ} (h : P[c.pc]? = some (.rread d a)) :
    step P I c = { c with pc := c.pc + 1, reg := Function.update c.reg d (I.values.getD (c.nat a) 0) } := by
  simp only [step, h]
theorem step_emit {a : ℕ} (h : P[c.pc]? = some (.emit a)) :
    step P I c = { c with pc := c.pc + 1, out := c.nat a :: c.out } := by
  simp only [step, h]
theorem step_jump {t : ℕ} (h : P[c.pc]? = some (.jump t)) :
    step P I c = { c with pc := t } := by
  simp only [step, h]
theorem step_nle {a b t : ℕ} (h : P[c.pc]? = some (.nle a b t)) :
    step P I c = if c.nat a ≤ c.nat b then { c with pc := t } else { c with pc := c.pc + 1 } := by
  simp only [step, h]
theorem step_rle {a b t : ℕ} (h : P[c.pc]? = some (.rle a b t)) :
    step P I c = if c.reg a ≤ c.reg b then { c with pc := t } else { c with pc := c.pc + 1 } := by
  simp only [step, h]
end steps
end Comp
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
namespace Comp
open RAM
def RGood (I : Input ℝ) (W : ℕ) (x : ℝ) : Prop :=
  ∃ l : List ℕ, l.length ≤ W ∧ x = (l.map (fun j => I.values.getD j 0)).sum
def HInv (ctx : Ctx) (σ : HState) : Prop :=
  (∀ a, σ.nat a ≤ ctx.M) ∧ (∀ a, σ.wt a ≤ ctx.W) ∧
  ∀ a, ∃ l : List ℕ, l.length ≤ σ.wt a ∧ σ.reg a = (l.map (fun j => ctx.I.values.getD j 0)).sum
variable {ctx : Ctx}
theorem HInv.init : HInv ctx HState.init :=
  ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => ⟨[], by simp [HState.init]⟩⟩
theorem HInv.tick {σ : HState} (h : HInv ctx σ) : HInv ctx σ.tick := h
theorem HInv.setN {σ : HState} (h : HInv ctx σ) {x v : ℕ} (hv : v ≤ ctx.M) :
    HInv ctx (σ.setN x v).tick := by
  refine ⟨fun a => ?_, h.2.1, h.2.2⟩
  simp only [tick_nat, setN_nat]; split_ifs
  · exact hv
  · exact h.1 a
theorem HInv.setR {σ : HState} (h : HInv ctx σ) {x : ℕ} {v : ℝ} {w : ℕ} (hw : w ≤ ctx.W)
    (hl : ∃ l : List ℕ, l.length ≤ w ∧ v = (l.map (fun j => ctx.I.values.getD j 0)).sum) :
    HInv ctx (σ.setR x v w).tick := by
  refine ⟨h.1, fun a => ?_, fun a => ?_⟩
  · simp only [tick_wt, setR_wt]; split_ifs
    · exact hw
    · exact h.2.1 a
  · simp only [tick_wt, tick_reg, setR_wt, setR_reg]; split_ifs
    · exact hl
    · exact h.2.2 a
theorem _root_.PTSP.Exec.hinv {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') (hI : HInv ctx σ) :
    HInv ctx σ' := by
  induction h with
  | skip => exact hI
  | nconst σ x v hx hv => exact hI.setN hv
  | nadd σ x y z hx hy hz hb => exact hI.setN hb
  | naddi σ x y c hx hy hb => exact hI.setN hb
  | nsub σ x y z hx hy hz => exact hI.setN (le_trans (Nat.sub_le _ _) (hI.1 y))
  | nsubi σ x y c hx hy hc => exact hI.setN (le_trans (Nat.sub_le _ _) (hI.1 y))
  | nhalf σ x y hx hy => exact hI.setN (le_trans (Nat.div_le_self _ _) (hI.1 y))
  | ncopy σ x y hx hy => exact hI.setN (hI.1 y)
  | nget σ x A i hx hA hi => exact hI.setN (hI.1 _)
  | nset σ A i y hA hi hy => exact hI.setN (hI.1 y)
  | nin σ x i hx hi hb => exact hI.setN hb
  | rzero σ x hx => exact hI.setR (Nat.zero_le _) ⟨[], by simp⟩
  | radd σ x y z hx hy hz hb =>
    obtain ⟨l₁, h₁, e₁⟩ := hI.2.2 y
    obtain ⟨l₂, h₂, e₂⟩ := hI.2.2 z
    exact hI.setR hb ⟨l₁ ++ l₂, by simp; omega, by simp [e₁, e₂]⟩
  | rcopy σ x y hx hy => exact hI.setR (hI.2.1 y) (hI.2.2 y)
  | rin σ x i hx hi hW => exact hI.setR hW ⟨[σ.nat i], by simp⟩
  | emit σ x hx => exact hI
  | seq _ _ _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hI)
  | iteT _ _ _ _ _ _ _ _ ih => exact ih hI.tick
  | iteF _ _ _ _ _ _ _ _ ih => exact ih hI.tick
  | loopT _ _ _ _ _ _ _ _ _ ih₁ ih₂ => exact ih₂ (ih₁ hI.tick)
  | loopF _ _ _ _ _ => exact hI.tick
def Rel (ctx : Ctx) (c : Config ℝ) (σ : HState) : Prop :=
  (∀ a, (a < 1000 ∨ 1024 ≤ a) → c.nat a = σ.nat a) ∧
  (∀ a, 1000 ≤ a → a < 1024 → c.nat a ≤ 64 * ctx.M + 4096) ∧
  (∀ a, a ≠ 1023 → c.reg a = σ.reg a) ∧ c.reg 1023 = 0 ∧ c.out = σ.out
def InsOK (M L : ℕ) : Instruction → Prop
  | .nconst d v => d < 1024 ∧ v ≤ M + 1088
  | .nadd d a b => d < 1024 ∧ a < 1024 ∧ b < 1024
  | .nsub d a b => d < 1024 ∧ a < 1024 ∧ b < 1024
  | .nhalf d a => d < 1024 ∧ a < 1024
  | .nload d a => d < 1024 ∧ a < 1024
  | .nstore a b => a < 1024 ∧ b < 1024
  | .nread d a => d < 1024 ∧ a < 1024
  | .rzero d => d < 1024
  | .radd d a b => d < 1024 ∧ a < 1024 ∧ b < 1024
  | .rload d a => d < 1024 ∧ a < 1024
  | .rstore a b => a < 1024 ∧ b < 1024
  | .rread d a => d < 1024 ∧ a < 1024
  | .nle a b t => a < 1024 ∧ b < 1024 ∧ t ≤ L
  | .rle a b t => a < 1024 ∧ b < 1024 ∧ t ≤ L
  | .jump t => t ≤ L
  | .emit a => a < 1024
  | .emitR a => a < 1024
  | .halt => True
def Good (ctx : Ctx) (P : Program) (c : Config ℝ) : Prop :=
  (∀ a, c.nat a ≤ 64 * ctx.M + 4096) ∧ (∀ a, RGood ctx.I ctx.W (c.reg a)) ∧
  ∃ ins, P[c.pc]? = some ins ∧ InsOK ctx.M P.length ins
variable {P : Program} {c : Config ℝ} {σ : HState}
theorem good_of_rel (hR : Rel ctx c σ) (hI : HInv ctx σ) {ins : Instruction}
    (hP : P[c.pc]? = some ins) (hok : InsOK ctx.M P.length ins) : Good ctx P c := by
  refine ⟨fun a => ?_, fun a => ?_, ins, hP, hok⟩
  · by_cases ha : a < 1000 ∨ 1024 ≤ a
    · rw [hR.1 a ha]; have := hI.1 a; omega
    · exact hR.2.1 a (by omega) (by omega)
  · by_cases ha : a = 1023
    · subst ha; exact ⟨[], by simp, by simp [hR.2.2.2.1]⟩
    · obtain ⟨l, hl, e⟩ := hI.2.2 a
      exact ⟨l, le_trans hl (hI.2.1 a), by rw [hR.2.2.1 a ha]; exact e⟩
theorem Rel.pc (hR : Rel ctx c σ) (p : ℕ) : Rel ctx { c with pc := p } σ := hR
theorem Rel.setN (hR : Rel ctx c σ) {a v p : ℕ} (ha : a < 1000 ∨ 1024 ≤ a) :
    Rel ctx { c with pc := p, nat := Function.update c.nat a v } (σ.setN a v).tick := by
  refine ⟨fun b hb => ?_, fun b hb1 hb2 => ?_, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
  · simp only [tick_nat, setN_nat, Function.update_apply]
    split_ifs
    · rfl
    · exact hR.1 b hb
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact hR.2.1 b hb1 hb2
theorem Rel.scr (hR : Rel ctx c σ) {a v p : ℕ} (ha : 1000 ≤ a ∧ a < 1024)
    (hv : v ≤ 64 * ctx.M + 4096) :
    Rel ctx { c with pc := p, nat := Function.update c.nat a v } σ := by
  refine ⟨fun b hb => ?_, fun b hb1 hb2 => ?_, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact hR.1 b hb
  · simp only [Function.update_apply]
    split_ifs
    · exact hv
    · exact hR.2.1 b hb1 hb2
theorem Rel.setR (hR : Rel ctx c σ) {x p w : ℕ} {v : ℝ} (hx : x < 1000) :
    Rel ctx { c with pc := p, reg := Function.update c.reg x v } (σ.setR x v w).tick := by
  refine ⟨hR.1, hR.2.1, fun b hb => ?_, ?_, hR.2.2.2.2⟩
  · simp only [tick_reg, setR_reg, Function.update_apply]
    split_ifs
    · rfl
    · exact hR.2.2.1 b hb
  · simp only [Function.update_apply]
    rw [if_neg (by omega)]; exact hR.2.2.2.1
theorem Rel.zero1023 (hR : Rel ctx c σ) {p : ℕ} :
    Rel ctx { c with pc := p, reg := Function.update c.reg 1023 0 } σ := by
  refine ⟨hR.1, hR.2.1, fun b hb => ?_, by simp, hR.2.2.2.2⟩
  simp only [Function.update_apply]; rw [if_neg hb]; exact hR.2.2.1 b hb
def Run (ctx : Ctx) (P : Program) (c : Config ℝ) (T : ℕ) (c' : Config ℝ) : Prop :=
  (step P ctx.I)^[T] c = c' ∧ ∀ i < T, Good ctx P ((step P ctx.I)^[i] c)
theorem Run.zero : Run ctx P c 0 c := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Run.trans {c₁ c₂ : Config ℝ} {T₁ T₂ : ℕ} (h₁ : Run ctx P c T₁ c₁)
    (h₂ : Run ctx P c₁ T₂ c₂) : Run ctx P c (T₁ + T₂) c₂ := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, h₁.1, h₂.1]
  · by_cases h : i < T₁
    · exact h₁.2 i h
    · have := h₂.2 (i - T₁) (by omega)
      rw [← h₁.1, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
      exact this
theorem Run.one (hg : Good ctx P c) : Run ctx P c 1 (step P ctx.I c) :=
  ⟨rfl, fun i hi => by obtain rfl : i = 0 := by omega
                       exact hg⟩
theorem run1 (hR : Rel ctx c σ) (hI : HInv ctx σ) {ins : Instruction}
    (hP : P[c.pc]? = some ins) (hok : InsOK ctx.M P.length ins) :
    Run ctx P c 1 (step P ctx.I c) := Run.one (good_of_rel hR hI hP hok)
theorem addr_run (hR : Rel ctx c σ) (hI : HInv ctx σ) {A i : ℕ}
    (hcode : CodeAt P c.pc (addrCode A i)) (hA : A < 64) (hi : i < 1000) :
    ∃ c', Run ctx P c 8 c' ∧ c'.pc = c.pc + 8 ∧ Rel ctx c' σ ∧ c'.nat 1000 = arrAddr A (σ.nat i) := by
  have hM := hI.1 i
  have ci : c.nat i = σ.nat i := hR.1 i (Or.inl hi)
  set i0 := σ.nat i with hi0
  have code : ∀ j (h : j < (addrCode A i).length), P[c.pc + j]? = some (addrCode A i)[j] := hcode
  have P1 : P[c.pc]? = some (.nadd 1001 i i) := by
    have := code 0 (by simp [addrCode]); simpa [addrCode] using this
  have e1 := step_nadd (I := ctx.I) P1
  set c1 := step P ctx.I c
  have r1 : Run ctx P c 1 c1 := run1 hR hI P1 ⟨by omega, by omega, by omega⟩
  have R1 : Rel ctx c1 σ := by rw [e1]; exact hR.scr ⟨by omega, by omega⟩ (by omega)
  have pc1 : c1.pc = c.pc + 1 := by rw [e1]
  have v1 : c1.nat 1001 = 2 * i0 := by rw [e1]; simp [ci]; omega
  have dbl : ∀ (d : Config ℝ) (j : ℕ), 1 ≤ j → j ≤ 5 → Rel ctx d σ → d.pc = c.pc + j →
      d.nat 1001 ≤ 32 * i0 →
      Run ctx P d 1 (step P ctx.I d) ∧ Rel ctx (step P ctx.I d) σ ∧
        (step P ctx.I d).pc = d.pc + 1 ∧ (step P ctx.I d).nat 1001 = 2 * d.nat 1001 := by
    intro d j hj1 hj5 Rd pd hb
    have Pd : P[d.pc]? = some (.nadd 1001 1001 1001) := by
      rw [pd, code j (by simp [addrCode]; omega)]
      interval_cases j <;> rfl
    have e := step_nadd (I := ctx.I) Pd
    refine ⟨run1 Rd hI Pd ⟨by omega, by omega, by omega⟩, ?_, by rw [e], by rw [e]; simp; omega⟩
    rw [e]; exact Rd.scr ⟨by omega, by omega⟩ (by omega)
  obtain ⟨r2, R2, pc2, v2⟩ := dbl c1 1 (by omega) (by omega) R1 pc1 (by omega)
  set c2 := step P ctx.I c1
  obtain ⟨r3, R3, pc3, v3⟩ := dbl c2 2 (by omega) (by omega) R2 (by omega) (by omega)
  set c3 := step P ctx.I c2
  obtain ⟨r4, R4, pc4, v4⟩ := dbl c3 3 (by omega) (by omega) R3 (by omega) (by omega)
  set c4 := step P ctx.I c3
  obtain ⟨r5, R5, pc5, v5⟩ := dbl c4 4 (by omega) (by omega) R4 (by omega) (by omega)
  set c5 := step P ctx.I c4
  obtain ⟨r6, R6, pc6, v6⟩ := dbl c5 5 (by omega) (by omega) R5 (by omega) (by omega)
  set c6 := step P ctx.I c5
  have P7 : P[c6.pc]? = some (.nconst 1000 (1024 + A)) := by
    rw [show c6.pc = c.pc + 6 by omega]
    have := code 6 (by simp [addrCode]); simpa [addrCode] using this
  have e7 := step_nconst (I := ctx.I) P7
  have r7 : Run ctx P c6 1 (step P ctx.I c6) := run1 R6 hI P7 ⟨by omega, by omega⟩
  set c7 := step P ctx.I c6
  have R7 : Rel ctx c7 σ := by rw [e7]; exact R6.scr ⟨by omega, by omega⟩ (by omega)
  have pc7 : c7.pc = c6.pc + 1 := by rw [e7]
  have v7a : c7.nat 1000 = 1024 + A := by rw [e7]; simp
  have v7b : c7.nat 1001 = 64 * i0 := by rw [e7]; simp; omega
  have P8 : P[c7.pc]? = some (.nadd 1000 1000 1001) := by
    rw [show c7.pc = c.pc + 7 by omega]
    have := code 7 (by simp [addrCode]); simpa [addrCode] using this
  have e8 := step_nadd (I := ctx.I) P8
  have r8 : Run ctx P c7 1 (step P ctx.I c7) := run1 R7 hI P8 ⟨by omega, by omega, by omega⟩
  refine ⟨step P ctx.I c7, ?_, ?_, ?_, ?_⟩
  · exact ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8
  · rw [e8]; simp only; omega
  · rw [e8]; exact R7.scr ⟨by omega, by omega⟩ (by rw [v7a, v7b]; omega)
  · rw [e8]; simp [v7a, v7b, arrAddr]; omega
end Comp
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
namespace Comp
open RAM
variable {ctx : Ctx} {P : Program} {cf : Config ℝ} {σ : HState}
theorem CodeAt.single {b : ℕ} {x : Instruction} (h : CodeAt P b [x]) : P[b]? = some x :=
  h.cons.1
theorem CodeAt.two {b : ℕ} {x y : Instruction} (h : CodeAt P b [x, y]) :
    P[b]? = some x ∧ P[b + 1]? = some y :=
  ⟨h.cons.1, h.cons.2.cons.1⟩
theorem Rel.emit (hR : Rel ctx cf σ) {x p : ℕ} (hx : x < 1000) :
    Rel ctx { cf with pc := p, out := cf.nat x :: cf.out } { σ.tick with out := σ.nat x :: σ.out } := by
  refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, ?_⟩
  simp only; rw [hR.1 x (Or.inl hx), hR.2.2.2.2]
theorem tst_step (hR : Rel ctx cf σ) {cnd : Cond} (hwf : cnd.wf) {t : ℕ}
    (hP : P[cf.pc]? = some (tst cnd t)) :
    step P ctx.I cf = if (cnd.eval σ ↔ pos cnd = true) then { cf with pc := t }
      else { cf with pc := cf.pc + 1 } := by
  cases cnd with
  | nle a b =>
    obtain ⟨ha, hb⟩ := hwf
    rw [step_nle hP, hR.1 a (Or.inl ha), hR.1 b (Or.inl hb)]; simp [Cond.eval, pos]
  | nlt a b =>
    obtain ⟨ha, hb⟩ := hwf
    rw [step_nle hP, hR.1 a (Or.inl ha), hR.1 b (Or.inl hb)]; simp [Cond.eval, pos]
  | rle a b =>
    obtain ⟨ha, hb⟩ := hwf
    rw [step_rle hP, hR.2.2.1 a (by omega), hR.2.2.1 b (by omega)]; simp [Cond.eval, pos]
  | rlt a b =>
    obtain ⟨ha, hb⟩ := hwf
    rw [step_rle hP, hR.2.2.1 a (by omega), hR.2.2.1 b (by omega)]; simp [Cond.eval, pos]
theorem tst_ok {M L : ℕ} {cnd : Cond} (hwf : cnd.wf) {t : ℕ} (ht : t ≤ L) : InsOK M L (tst cnd t) := by
  cases cnd <;> obtain ⟨ha, hb⟩ := hwf <;> exact ⟨by omega, by omega, ht⟩
theorem sim : ∀ {s : Stmt} {σ σ' : HState}, Exec ctx s σ σ' → HInv ctx σ →
    ∀ (P : Program) (b : ℕ), CodeAt P b (compile s b) → b + clen s ≤ P.length →
    ∀ cf : Config ℝ, Rel ctx cf σ → cf.pc = b →
    ∃ T cf', Run ctx P cf T cf' ∧ cf'.pc = b + clen s ∧ Rel ctx cf' σ' ∧
      T + 16 * σ.clk ≤ 16 * σ'.clk := by
  intro s σ σ' h
  induction h with
  | skip σ =>
    intro hI P b _ _ cf hR hc
    exact ⟨0, cf, Run.zero, by simp [clen, hc], hR, by omega⟩
  | nconst σ x v hx hv =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.nconst x v) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_nconst hP]; simp [clen, hc]
    · rw [step_nconst hP]; exact hR.setN (Or.inl hx)
  | nadd σ x y z hx hy hz hb =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.nadd x y z) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_nadd hP]; simp [clen, hc]
    · rw [step_nadd hP, hR.1 y (Or.inl hy), hR.1 z (Or.inl hz)]; exact hR.setN (Or.inl hx)
  | nsub σ x y z hx hy hz =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.nsub x y z) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_nsub hP]; simp [clen, hc]
    · rw [step_nsub hP, hR.1 y (Or.inl hy), hR.1 z (Or.inl hz)]; exact hR.setN (Or.inl hx)
  | nhalf σ x y hx hy =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.nhalf x y) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_nhalf hP]; simp [clen, hc]
    · rw [step_nhalf hP, hR.1 y (Or.inl hy)]; exact hR.setN (Or.inl hx)
  | nin σ x i hx hi hb =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.nread x i) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_nread hP]; simp [clen, hc]
    · rw [step_nread hP, hR.1 i (Or.inl hi)]; exact hR.setN (Or.inl hx)
  | rzero σ x hx =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.rzero x) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP (by show x < 1024; omega), ?_, ?_, by simp; omega⟩
    · rw [step_rzero hP]; simp [clen, hc]
    · rw [step_rzero hP]; exact hR.setR hx
  | radd σ x y z hx hy hz hb =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.radd x y z) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_radd hP]; simp [clen, hc]
    · rw [step_radd hP, hR.2.2.1 y (by omega), hR.2.2.1 z (by omega)]; exact hR.setR hx
  | rin σ x i hx hi hW =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.rread x i) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP ⟨by omega, by omega⟩, ?_, ?_, by simp; omega⟩
    · rw [step_rread hP]; simp [clen, hc]
    · rw [step_rread hP, hR.1 i (Or.inl hi)]; exact hR.setR hx
  | emit σ x hx =>
    intro hI P b hcode _ cf hR hc
    have hP : P[cf.pc]? = some (.emit x) := by rw [hc]; exact CodeAt.single hcode
    refine ⟨1, _, run1 hR hI hP (by show x < 1024; omega), ?_, ?_, by simp; omega⟩
    · rw [step_emit hP]; simp [clen, hc]
    · rw [step_emit hP]; exact hR.emit hx
  | naddi σ x y c hx hy hb =>
    intro hI P b hcode _ cf hR hc
    obtain ⟨h1, h2⟩ := CodeAt.two hcode
    have hP1 : P[cf.pc]? = some (.nconst 1000 c) := by rw [hc]; exact h1
    have e1 := step_nconst (I := ctx.I) hP1
    have R1 : Rel ctx (step P ctx.I cf) σ := by
      rw [e1]; exact hR.scr ⟨by omega, by omega⟩ (by omega)
    have hP2 : P[(step P ctx.I cf).pc]? = some (.nadd x y 1000) := by rw [e1]; simp [hc, h2]
    have v1 : (step P ctx.I cf).nat 1000 = c := by rw [e1]; simp
    have vy : (step P ctx.I cf).nat y = σ.nat y := R1.1 y (Or.inl hy)
    refine ⟨1 + 1, _, (run1 hR hI hP1 ⟨by omega, by omega⟩).trans
      (run1 R1 hI hP2 ⟨by omega, by omega, by omega⟩), ?_, ?_, by simp; omega⟩
    · rw [step_nadd hP2, e1]; simp [clen, hc]
    · rw [step_nadd hP2, v1, vy]; exact R1.setN (Or.inl hx)
  | nsubi σ x y c hx hy hcM =>
    intro hI P b hcode _ cf hR hc
    obtain ⟨h1, h2⟩ := CodeAt.two hcode
    have hP1 : P[cf.pc]? = some (.nconst 1000 c) := by rw [hc]; exact h1
    have e1 := step_nconst (I := ctx.I) hP1
    have R1 : Rel ctx (step P ctx.I cf) σ := by
      rw [e1]; exact hR.scr ⟨by omega, by omega⟩ (by omega)
    have hP2 : P[(step P ctx.I cf).pc]? = some (.nsub x y 1000) := by rw [e1]; simp [hc, h2]
    have v1 : (step P ctx.I cf).nat 1000 = c := by rw [e1]; simp
    have vy : (step P ctx.I cf).nat y = σ.nat y := R1.1 y (Or.inl hy)
    refine ⟨1 + 1, _, (run1 hR hI hP1 ⟨by omega, by omega⟩).trans
      (run1 R1 hI hP2 ⟨by omega, by omega, by omega⟩), ?_, ?_, by simp; omega⟩
    · rw [step_nsub hP2, e1]; simp [clen, hc]
    · rw [step_nsub hP2, v1, vy]; exact R1.setN (Or.inl hx)
  | ncopy σ x y hx hy =>
    intro hI P b hcode _ cf hR hc
    obtain ⟨h1, h2⟩ := CodeAt.two hcode
    have hP1 : P[cf.pc]? = some (.nconst 1000 0) := by rw [hc]; exact h1
    have e1 := step_nconst (I := ctx.I) hP1
    have R1 : Rel ctx (step P ctx.I cf) σ := by
      rw [e1]; exact hR.scr ⟨by omega, by omega⟩ (by omega)
    have hP2 : P[(step P ctx.I cf).pc]? = some (.nadd x y 1000) := by rw [e1]; simp [hc, h2]
    have v1 : (step P ctx.I cf).nat 1000 = 0 := by rw [e1]; simp
    have vy : (step P ctx.I cf).nat y = σ.nat y := R1.1 y (Or.inl hy)
    refine ⟨1 + 1, _, (run1 hR hI hP1 ⟨by omega, by omega⟩).trans
      (run1 R1 hI hP2 ⟨by omega, by omega, by omega⟩), ?_, ?_, by simp; omega⟩
    · rw [step_nadd hP2, e1]; simp [clen, hc]
    · rw [step_nadd hP2, v1, vy, Nat.add_zero]; exact R1.setN (Or.inl hx)
  | rcopy σ x y hx hy =>
    intro hI P b hcode _ cf hR hc
    obtain ⟨h1, h2⟩ := CodeAt.two hcode
    have hP1 : P[cf.pc]? = some (.rzero 1023) := by rw [hc]; exact h1
    have e1 := step_rzero (I := ctx.I) hP1
    have R1 : Rel ctx (step P ctx.I cf) σ := by rw [e1]; exact hR.zero1023
    have hP2 : P[(step P ctx.I cf).pc]? = some (.radd x y 1023) := by rw [e1]; simp [hc, h2]
    have v1 : (step P ctx.I cf).reg 1023 = 0 := R1.2.2.2.1
    have vy : (step P ctx.I cf).reg y = σ.reg y := R1.2.2.1 y (by omega)
    refine ⟨1 + 1, _, (run1 hR hI hP1 (by show 1023 < 1024; omega)).trans
      (run1 R1 hI hP2 ⟨by omega, by omega, by omega⟩), ?_, ?_, by simp; omega⟩
    · rw [step_radd hP2, e1]; simp [clen, hc]
    · rw [step_radd hP2, v1, vy, add_zero]; exact R1.setR hx
  | nget σ x A i hx hA hi =>
    intro hI P b hcode _ cf hR hc
    simp only [compile] at hcode
    obtain ⟨ha, hl⟩ := hcode.append
    obtain ⟨c8, r8, pc8, R8, v8⟩ := addr_run hR hI (hc ▸ ha) hA hi
    have hP : P[c8.pc]? = some (.nload x 1000) := by
      rw [pc8, hc]; have := hl.single; simpa [addrCode] using this
    have vv : c8.nat (c8.nat 1000) = σ.nat (arrAddr A (σ.nat i)) := by
      rw [v8]; exact R8.1 _ (Or.inr (by unfold arrAddr; omega))
    refine ⟨8 + 1, _, r8.trans (run1 R8 hI hP ⟨by omega, by omega⟩), ?_, ?_, by simp; omega⟩
    · rw [step_nload hP]; simp [clen, pc8, hc]
    · rw [step_nload hP, vv]; exact R8.setN (Or.inl hx)
  | nset σ A i y hA hi hy =>
    intro hI P b hcode _ cf hR hc
    simp only [compile] at hcode
    obtain ⟨ha, hl⟩ := hcode.append
    obtain ⟨c8, r8, pc8, R8, v8⟩ := addr_run hR hI (hc ▸ ha) hA hi
    have hP : P[c8.pc]? = some (.nstore 1000 y) := by
      rw [pc8, hc]; have := hl.single; simpa [addrCode] using this
    have vy : c8.nat y = σ.nat y := R8.1 y (Or.inl hy)
    refine ⟨8 + 1, _, r8.trans (run1 R8 hI hP ⟨by omega, by omega⟩), ?_, ?_, by simp; omega⟩
    · rw [step_nstore hP]; simp [clen, pc8, hc]
    · rw [step_nstore hP, vy, v8]; exact R8.setN (Or.inr (by unfold arrAddr; omega))
  | seq σ σ₁ σ₂ s t h₁ h₂ ih₁ ih₂ =>
    intro hI P b hcode hfit cf hR hc
    simp only [compile] at hcode
    obtain ⟨ha, hb⟩ := hcode.append
    rw [compile_length] at hb
    simp only [clen] at hfit
    obtain ⟨T₁, c₁, r₁, pc₁, R₁, k₁⟩ := ih₁ hI P b ha (by omega) cf hR hc
    obtain ⟨T₂, c₂, r₂, pc₂, R₂, k₂⟩ := ih₂ (h₁.hinv hI) P (b + clen s) hb (by omega) c₁ R₁ pc₁
    exact ⟨T₁ + T₂, c₂, r₁.trans r₂, by simp [clen, pc₂]; omega, R₂, by omega⟩
  | iteT σ σ' c s t hcw hce hs ih =>
    intro hI P b hcode hfit cf hR hc
    simp only [clen] at hfit
    have hst := hs.hinv hI.tick
    cases hp : pos c with
    | true =>
      rw [compile, if_pos hp] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨_, hj⟩ := hrest.append
      obtain ⟨_, hsc⟩ := hj.cons
      rw [compile_length] at hsc
      have e0 := tst_step (P := P) hR hcw (t := b + clen t + 2) (hc ▸ h0)
      rw [if_pos (by simp [hp, hce])] at e0
      obtain ⟨T, c', r, pc', R', k⟩ := ih hI.tick P (b + clen t + 2)
        (by rw [show b + 1 + clen t + 1 = b + clen t + 2 by omega] at hsc; exact hsc)
        (by omega) _ (hR.pc _) rfl
      refine ⟨1 + T, c', (run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans (e0 ▸ r),
        by rw [pc']; simp [clen]; omega, R', by simp at k; omega⟩
    | false =>
      rw [compile, if_neg (by simp [hp])] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨hsc, _⟩ := hrest.append
      have e0 := tst_step (P := P) hR hcw (t := b + clen s + 2) (hc ▸ h0)
      rw [if_neg (by simp [hp, hce])] at e0
      have hrest' := hrest.append.2
      rw [compile_length] at hrest'
      obtain ⟨hj, _⟩ := hrest'.cons
      obtain ⟨T, c', r, pc', R', k⟩ := ih hI.tick P (b + 1) hsc (by omega) (step P ctx.I cf) (by rw [e0]; exact hR.pc _) (by rw [e0]; simp [hc])
      have hPj : P[c'.pc]? = some (.jump (b + clen s + clen t + 2)) := by rw [pc']; exact hj
      refine ⟨1 + T + 1, _, ((run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans r).trans
        (run1 R' hst hPj (show _ ≤ _ by omega)), by rw [step_jump hPj]; simp [clen]; omega,
        by rw [step_jump hPj]; exact R'.pc _, by simp at k; omega⟩
  | iteF σ σ' c s t hcw hce ht ih =>
    intro hI P b hcode hfit cf hR hc
    simp only [clen] at hfit
    have hst := ht.hinv hI.tick
    cases hp : pos c with
    | false =>
      rw [compile, if_neg (by simp [hp])] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨_, hj⟩ := hrest.append
      obtain ⟨_, htc⟩ := hj.cons
      rw [compile_length] at htc
      have e0 := tst_step (P := P) hR hcw (t := b + clen s + 2) (hc ▸ h0)
      rw [if_pos (by simp [hp, hce])] at e0
      obtain ⟨T, c', r, pc', R', k⟩ := ih hI.tick P (b + clen s + 2)
        (by rw [show b + 1 + clen s + 1 = b + clen s + 2 by omega] at htc; exact htc)
        (by omega) _ (hR.pc _) rfl
      refine ⟨1 + T, c', (run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans (e0 ▸ r),
        by rw [pc']; simp [clen]; omega, R', by simp at k; omega⟩
    | true =>
      rw [compile, if_pos hp] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨htc, _⟩ := hrest.append
      have e0 := tst_step (P := P) hR hcw (t := b + clen t + 2) (hc ▸ h0)
      rw [if_neg (by simp [hp, hce])] at e0
      have hrest' := hrest.append.2
      rw [compile_length] at hrest'
      obtain ⟨hj, _⟩ := hrest'.cons
      obtain ⟨T, c', r, pc', R', k⟩ := ih hI.tick P (b + 1) htc (by omega) (step P ctx.I cf) (by rw [e0]; exact hR.pc _) (by rw [e0]; simp [hc])
      have hPj : P[c'.pc]? = some (.jump (b + clen s + clen t + 2)) := by rw [pc']; exact hj
      refine ⟨1 + T + 1, _, ((run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans r).trans
        (run1 R' hst hPj (show _ ≤ _ by omega)), by rw [step_jump hPj]; simp [clen]; omega,
        by rw [step_jump hPj]; exact R'.pc _, by simp at k; omega⟩
  | loopT σ σ₁ σ₂ c s hcw hce hs hl ih₁ ih₂ =>
    intro hI P b hcode hfit cf hR hc
    have hI₁ := hs.hinv hI.tick
    have hcode0 := hcode
    cases hp : pos c with
    | true =>
      simp only [clen, hp, reduceIte, Bool.false_eq_true] at hfit
      rw [compile, if_pos hp] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨_, hrest2⟩ := hrest.cons
      obtain ⟨hsc, hjb⟩ := hrest2.append
      rw [compile_length] at hjb
      have e0 := tst_step (P := P) hR hcw (t := b + 2) (hc ▸ h0)
      rw [if_pos (by simp [hp, hce])] at e0
      obtain ⟨T₁, c₁, r₁, pc₁, R₁, k₁⟩ := ih₁ hI.tick P (b + 2)
        (by rw [show b + 1 + 1 = b + 2 by omega] at hsc; exact hsc) (by omega) _ (hR.pc _) rfl
      have hPj : P[c₁.pc]? = some (.jump b) := by
        rw [pc₁]; have := hjb.single; rwa [show b + 1 + 1 + clen s = b + 2 + clen s by omega] at this
      obtain ⟨T₂, c₂, r₂, pc₂, R₂, k₂⟩ := ih₂ hI₁ P b hcode0 (by simp [clen, hp]; omega)
        (step P ctx.I c₁) (by rw [step_jump hPj]; exact R₁.pc _) (by rw [step_jump hPj])
      refine ⟨1 + T₁ + 1 + T₂, c₂,
        (((run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans (e0 ▸ r₁)).trans
          (run1 R₁ hI₁ hPj (show b ≤ _ by omega))).trans r₂, pc₂, R₂, by simp at k₁; omega⟩
    | false =>
      simp only [clen, hp, reduceIte, Bool.false_eq_true] at hfit
      rw [compile, if_neg (by simp [hp])] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨hsc, hjb⟩ := hrest.append
      rw [compile_length] at hjb
      have e0 := tst_step (P := P) hR hcw (t := b + clen s + 2) (hc ▸ h0)
      rw [if_neg (by simp [hp, hce])] at e0
      obtain ⟨T₁, c₁, r₁, pc₁, R₁, k₁⟩ := ih₁ hI.tick P (b + 1) hsc (by omega)
        (step P ctx.I cf) (by rw [e0]; exact hR.pc _) (by rw [e0]; simp [hc])
      have hPj : P[c₁.pc]? = some (.jump b) := by rw [pc₁]; exact hjb.single
      obtain ⟨T₂, c₂, r₂, pc₂, R₂, k₂⟩ := ih₂ hI₁ P b hcode0 (by simp only [clen, hp, Bool.false_eq_true, if_false]; omega)
        (step P ctx.I c₁) (by rw [step_jump hPj]; exact R₁.pc _) (by rw [step_jump hPj])
      refine ⟨1 + T₁ + 1 + T₂, c₂,
        (((run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans r₁).trans
          (run1 R₁ hI₁ hPj (show b ≤ _ by omega))).trans r₂, pc₂, R₂, by simp at k₁; omega⟩
  | loopF σ c s hcw hce =>
    intro hI P b hcode hfit cf hR hc
    cases hp : pos c with
    | true =>
      simp only [clen, hp, reduceIte, Bool.false_eq_true] at hfit ⊢
      rw [compile, if_pos hp] at hcode
      obtain ⟨h0, hrest⟩ := hcode.cons
      obtain ⟨h1, _⟩ := hrest.cons
      have e0 := tst_step (P := P) hR hcw (t := b + 2) (hc ▸ h0)
      rw [if_neg (by simp [hp, hce])] at e0
      have hP1 : P[(step P ctx.I cf).pc]? = some (.jump (b + clen s + 3)) := by
        rw [e0]; simp [hc, h1]
      refine ⟨1 + 1, _, (run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega))).trans
        (run1 (by rw [e0]; exact hR.pc _) hI hP1 (show _ ≤ _ by omega)),
        by rw [step_jump hP1]; simp only; omega, by rw [step_jump hP1, e0]; exact hR, by simp; omega⟩
    | false =>
      simp only [clen, hp, reduceIte, Bool.false_eq_true] at hfit ⊢
      rw [compile, if_neg (by simp [hp])] at hcode
      obtain ⟨h0, _⟩ := hcode.cons
      have e0 := tst_step (P := P) hR hcw (t := b + clen s + 2) (hc ▸ h0)
      rw [if_pos (by simp [hp, hce])] at e0
      refine ⟨1, _, run1 hR hI (hc ▸ h0) (tst_ok hcw (by omega)),
        by rw [e0]; simp only; omega, by rw [e0]; exact hR, by simp; omega⟩
end Comp
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
def mkProgram (s : Stmt) : RAM.Program := Comp.compile s 0 ++ [.halt]
namespace Comp
open RAM
theorem mk_codeAt (s : Stmt) : CodeAt (mkProgram s) 0 (compile s 0) := by
  intro i hi
  simp [mkProgram, List.getElem?_append_left hi]
theorem mk_fit (s : Stmt) : 0 + clen s ≤ (mkProgram s).length := by
  simp [mkProgram, compile_length]
theorem mk_halt (s : Stmt) : (mkProgram s)[clen s]? = some .halt := by
  simp [mkProgram, List.getElem?_append_right, compile_length]
theorem rel_init (ctx : Ctx) : Rel ctx (RAM.initial : Config ℝ) HState.init := by
  refine ⟨fun a _ => rfl, fun a _ _ => Nat.zero_le _, fun a _ => rfl, rfl, rfl⟩
theorem sim_top {ctx : Ctx} {s : Stmt} {σ' : HState} (h : Exec ctx s HState.init σ') :
    ∃ T, T ≤ 16 * σ'.clk ∧ RAM.Halts (mkProgram s) ctx.I T ∧
      (RAM.run (mkProgram s) ctx.I T).out = σ'.out ∧
      ∀ i < T, Good ctx (mkProgram s) (RAM.run (mkProgram s) ctx.I i) := by
  obtain ⟨T, c', r, pc', R', k⟩ :=
    sim h HInv.init (mkProgram s) 0 (mk_codeAt s) (mk_fit s) RAM.initial (rel_init ctx) rfl
  have hrun : RAM.run (mkProgram s) ctx.I T = c' := r.1
  refine ⟨T, by simp [HState.init] at k; omega, ?_, ?_, fun i hi => r.2 i hi⟩
  · unfold RAM.Halts; rw [hrun, pc', Nat.zero_add]; exact mk_halt s
  · rw [hrun]; exact R'.2.2.2.2
end Comp
theorem compileReal_pf : CompileReal mkProgram := by
  intro s I M W σ' h
  obtain ⟨T, hT, hh, ho, -⟩ := Comp.sim_top (ctx := ⟨I, M, W⟩) h
  exact ⟨T, by omega, hh, ho⟩
end PTSP

end
section
namespace PTSP
namespace Comp
open ProportionalTSP.Exact
theorem den_list_sum_le (xs : List ℚ) : xs.sum.den ≤ (xs.map Rat.den).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have h1 := Nat.le_of_dvd (Nat.mul_pos x.den_pos xs.sum.den_pos) (Rat.add_den_dvd x xs.sum)
    exact le_trans h1 (Nat.mul_le_mul_left _ ih)
theorem prod_le_pow (xs : List ℚ) (E : ℕ) (h : ∀ x ∈ xs, x.den < 2 ^ E) :
    (xs.map Rat.den).prod ≤ 2 ^ (E * xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (E * xs.length))]
    exact Nat.mul_le_mul (by omega) this
theorem abs_le_num (x : ℚ) : |x| ≤ (x.num.natAbs : ℚ) := by
  have h := Rat.mul_den_eq_num x
  have hd : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have : (x.num.natAbs : ℚ) = |x| * x.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← h, abs_mul, abs_of_pos (by positivity : (0:ℚ) < x.den)]
  rw [this]; nlinarith [abs_nonneg x]
theorem abs_list_sum_le (xs : List ℚ) (E : ℕ) (h : ∀ x ∈ xs, x.num.natAbs < 2 ^ E) :
    |xs.sum| ≤ xs.length * (2 ^ E : ℚ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have hx : |x| ≤ (2 ^ E : ℚ) := by
      have := abs_le_num x
      have h2 : (x.num.natAbs : ℚ) ≤ 2 ^ E := by exact_mod_cast (h x (by simp)).le
      linarith
    have := ih (fun y hy => h y (by simp [hy]))
    calc |x + xs.sum| ≤ |x| + |xs.sum| := abs_add_le _ _
      _ ≤ 2 ^ E + xs.length * 2 ^ E := by linarith
      _ = ((xs.length + 1 : ℕ) : ℚ) * 2 ^ E := by push_cast; ring
theorem ratBits_list_sum (xs : List ℚ) (E W : ℕ) (hW : xs.length ≤ W)
    (h : ∀ x ∈ xs, x.num.natAbs < 2 ^ E ∧ x.den < 2 ^ E) :
    RAM.ratBits xs.sum ≤ 3 + W + E + 2 * E * W := by
  unfold RAM.ratBits
  set s := xs.sum
  have hD : s.den ≤ 2 ^ (E * W) :=
    le_trans (den_list_sum_le xs) (le_trans (prod_le_pow xs E (fun x hx => (h x hx).2))
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hW)))
  have hDs : s.den.size ≤ E * W + 1 := by
    rw [Nat.size_le]; rw [pow_succ]; have : 0 < 2 ^ (E * W) := by positivity
    omega
  have habs := abs_list_sum_le xs E (fun x hx => (h x hx).1)
  have hN : (s.num.natAbs : ℚ) = |s| * s.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num s, abs_mul,
      abs_of_pos (by positivity : (0:ℚ) < s.den)]
  have hN2 : s.num.natAbs ≤ W * 2 ^ (E + E * W) := by
    have h1 : (s.num.natAbs : ℚ) ≤ (W * 2 ^ E : ℚ) * (2 ^ (E * W) : ℕ) := by
      rw [hN]
      have hl : (xs.length : ℚ) ≤ W := by exact_mod_cast hW
      have hDq : (s.den : ℚ) ≤ ((2 ^ (E * W) : ℕ) : ℚ) := by exact_mod_cast hD
      apply mul_le_mul _ hDq (by positivity) (by positivity)
      calc |s| ≤ xs.length * (2 ^ E : ℚ) := habs
        _ ≤ W * 2 ^ E := by gcongr
    have : (s.num.natAbs : ℚ) ≤ ((W * 2 ^ (E + E * W) : ℕ) : ℚ) := by
      rw [pow_add]; push_cast at h1 ⊢; linarith
    exact_mod_cast this
  have hNs : s.num.natAbs.size ≤ W + E + E * W := by
    rw [Nat.size_le]
    have hWp : W < 2 ^ W := Nat.lt_two_pow_self
    calc s.num.natAbs ≤ W * 2 ^ (E + E * W) := hN2
      _ < 2 ^ W * 2 ^ (E + E * W) := by
          apply Nat.mul_lt_mul_of_pos_right hWp (by positivity)
      _ = 2 ^ (W + E + E * W) := by rw [← pow_add]; ring_nf
  have : E * W * 2 = 2 * E * W := by ring
  omega
end Comp
end PTSP

end
section
namespace PTSP
namespace Comp
open ProportionalTSP.Exact
open RAM
def cmap (c : Config ℚ) : Config ℝ :=
  ⟨c.pc, c.nat, (Rat.cast : ℚ → ℝ) ∘ c.reg, c.out, c.realOut.map (Rat.cast : ℚ → ℝ)⟩
def Iℝ (I : Input ℚ) : Input ℝ := ⟨I.naturals, I.values.map (fun q : ℚ => (q : ℝ))⟩
theorem getD_cast (l : List ℚ) (j : ℕ) :
    (l.map (fun q : ℚ => (q : ℝ))).getD j 0 = ((l.getD j 0 : ℚ) : ℝ) := by
  have := List.getD_map (l := l) (n := j) (d := (0 : ℚ)) (fun q : ℚ => (q : ℝ))
  simpa using this
theorem step_map (P : Program) (I : Input ℚ) (c : Config ℚ) :
    cmap (step P I c) = step P (Iℝ I) (cmap c) := by
  unfold step
  simp only [cmap]
  cases h : P[c.pc]? with
  | none => rfl
  | some ins =>
    cases ins with
    | rle a b t =>
      by_cases hc : c.reg a ≤ c.reg b
      · simp [hc]
      · simp [hc]
    | nle a b t =>
      by_cases hc : c.nat a ≤ c.nat b
      · simp [hc]
      · simp [hc]
    | rzero d => simp [Function.comp_update]
    | radd d a b => simp [Function.comp_update]
    | rload d a => simp [Function.comp_update]
    | rstore a b => simp [Function.comp_update]
    | rread d a => simp only [Function.comp_update, Iℝ, getD_cast]
    | emitR a => simp
    | _ => rfl
theorem cmap_initial : cmap (initial : Config ℚ) = (initial : Config ℝ) := by
  simp only [cmap, initial, List.map_nil]
  congr 1
  funext x; simp
theorem run_map (P : Program) (I : Input ℚ) (t : ℕ) :
    cmap (run P I t) = run P (Iℝ I) t := by
  induction t with
  | zero => exact cmap_initial
  | succ t ih =>
    simp only [run, Function.iterate_succ_apply'] at ih ⊢
    rw [step_map, ih]
theorem rat_of_rgood {I : Input ℚ} {W : ℕ} {q : ℚ} (h : RGood (Iℝ I) W (q : ℝ)) :
    ∃ l : List ℕ, l.length ≤ W ∧ q = (l.map fun j => I.values.getD j 0).sum := by
  obtain ⟨l, hl, e⟩ := h
  refine ⟨l, hl, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [e, Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Iℝ, Function.comp_apply]
  exact getD_cast _ _
theorem val_bound (I : Input ℚ) (j : ℕ) :
    (I.values.getD j 0).num.natAbs < 2 ^ inputBits I ∧
      (I.values.getD j 0).den < 2 ^ inputBits I := by
  have hB1 : 1 ≤ inputBits I := by unfold inputBits; omega
  have hmem : ∀ x ∈ I.values, x.num.natAbs < 2 ^ inputBits I ∧ x.den < 2 ^ inputBits I := by
    intro x hx
    have h1 : ratBits x ≤ (I.values.map ratBits).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hx)
    have h2 : ratBits x < inputBits I := by unfold inputBits; omega
    unfold ratBits at h2
    constructor
    · exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [List.getD_eq_getElem?_getD]
  cases hx : I.values[j]? with
  | none =>
    simp only [Option.getD_none, Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    exact ⟨by positivity, Nat.one_lt_two_pow (by omega)⟩
  | some x =>
    simp only [Option.getD_some]
    exact hmem x (List.mem_of_getElem? hx)
theorem ratBits_reg {I : Input ℚ} {W : ℕ} {q : ℚ} (h : RGood (Iℝ I) W (q : ℝ)) :
    ratBits q ≤ 3 + W + inputBits I + 2 * inputBits I * W := by
  obtain ⟨l, hl, rfl⟩ := rat_of_rgood h
  apply ratBits_list_sum _ _ _ (by simpa using hl)
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact val_bound I j
theorem size_le_of_le {x N : ℕ} (h : x ≤ N) : x.size ≤ N.size := Nat.size_le_size h
theorem size_le_self' {t L : ℕ} (h : t ≤ L) : t.size ≤ L := by
  rw [Nat.size_le]
  exact lt_of_le_of_lt h Nat.lt_two_pow_self
theorem opBits_le {I : Input ℚ} {c : Config ℚ} {M L R : ℕ} {ins : Instruction}
    (hok : InsOK M L ins) (hn : ∀ a, c.nat a ≤ 64 * M + 4096) (hr : ∀ a, ratBits (c.reg a) ≤ R) :
    operandBits I c ins ≤ 5 * (64 * M + 4096).size + L + inputBits I + 2 * R := by
  set S := (64 * M + 4096).size
  have hs : ∀ x, x ≤ 64 * M + 4096 → x.size ≤ S := fun x hx => size_le_of_le hx
  have hid : ∀ x, x < 1024 → x.size ≤ S := fun x hx => hs x (by omega)
  have hv : ∀ a, (c.nat a).size ≤ S := fun a => hs _ (hn a)
  cases ins with
  | nconst d v =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hs v (by omega); omega
  | nadd d a b =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2.1; have := hid b hok.2.2
    have := hv a; have := hv b; omega
  | nsub d a b =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2.1; have := hid b hok.2.2
    have := hv a; have := hv b; omega
  | nhalf d a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2; have := hv a; omega
  | nload d a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2; have := hv a; have := hv (c.nat a); omega
  | nstore a b =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid a hok.1; have := hid b hok.2; have := hv a; have := hv b; omega
  | nread d a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2; have := hv a; omega
  | rzero d =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok; omega
  | radd d a b =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2.1; have := hid b hok.2.2
    have := hr a; have := hr b; omega
  | rload d a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2; have := hv a; have := hr (c.nat a); omega
  | rstore a b =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid a hok.1; have := hid b hok.2; have := hv a; have := hr b; omega
  | rread d a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid d hok.1; have := hid a hok.2; have := hv a; omega
  | nle a b t =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid a hok.1; have := hid b hok.2.1; have := size_le_self' hok.2.2
    have := hv a; have := hv b; omega
  | rle a b t =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid a hok.1; have := hid b hok.2.1; have := size_le_self' hok.2.2
    have := hr a; have := hr b; omega
  | jump t =>
    simp only [InsOK, operandBits] at hok ⊢
    have := size_le_self' hok; omega
  | emit a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid a hok; have := hv a; omega
  | emitR a =>
    simp only [InsOK, operandBits] at hok ⊢
    have := hid a hok; have := hr a; omega
  | halt => simp only [operandBits]; omega
theorem stepBitCost_le {s : Stmt} {I : Input ℚ} {M W : ℕ} {c : Config ℚ}
    (hg : Good ⟨Iℝ I, M, W⟩ (mkProgram s) (cmap c)) :
    stepBitCost (mkProgram s) I c ≤
      stepCostBound (mkProgram s).length (inputBits I) M W := by
  obtain ⟨hn, hr, ins, hP, hok⟩ := hg
  have hP' : (mkProgram s)[c.pc]? = some ins := hP
  have hr' : ∀ a, ratBits (c.reg a) ≤ 3 + W + inputBits I + 2 * inputBits I * W :=
    fun a => ratBits_reg (hr a)
  have hop := opBits_le (I := I) (c := c) hok hn hr'
  have hpc : c.pc < (mkProgram s).length := by
    rcases List.getElem?_eq_some_iff.1 hP' with ⟨h, -⟩; exact h
  have hpcs : c.pc.size ≤ (mkProgram s).length := size_le_self' hpc.le
  unfold stepBitCost stepCostBound
  rw [hP']
  apply Nat.pow_le_pow_left
  set B := inputBits I
  set L := (mkProgram s).length
  set S := (64 * M + 4096).size
  have e1 : 2 * B * W = 2 * (W * B) := by ring
  have e2 : 16 * (W + 1) * (B + 1) = 16 * (W * B) + 16 * W + 16 * B + 16 := by ring
  rw [e1] at hop; rw [e2]
  omega
end Comp
open ProportionalTSP.Exact in
theorem compileRat_pf : CompileRat mkProgram := by
  intro s I M W σ' h
  obtain ⟨T, hT, hh, ho, hg⟩ := Comp.sim_top (ctx := ⟨Comp.Iℝ I, M, W⟩) h
  refine ⟨T, by omega, ?_, ?_, ?_⟩
  · unfold RAM.Halts at hh ⊢
    rw [← Comp.run_map] at hh
    exact hh
  · rw [← Comp.run_map] at ho
    exact ho
  · unfold RAM.bitTime
    have : ∀ i ∈ Finset.range T, RAM.stepBitCost (mkProgram s) I (RAM.run (mkProgram s) I i) ≤
        stepCostBound (mkProgram s).length (RAM.inputBits I) M W := by
      intro i hi
      apply Comp.stepBitCost_le
      rw [Comp.run_map]
      exact hg i (Finset.mem_range.1 hi)
    have := Finset.sum_le_card_nsmul _ _ _ this
    simpa using this
end PTSP

end
section
namespace PTSP
example : CompileReal mkProgram := compileReal_pf
example : CompileRat mkProgram := compileRat_pf
end PTSP

end


