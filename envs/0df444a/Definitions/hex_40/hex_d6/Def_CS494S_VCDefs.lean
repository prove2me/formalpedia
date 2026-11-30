-- Prove2me | Definitions.hex_40.hex_d6.Def_CS494S_VCDefs
-- name    : CS494S_VCDefs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:24:19.631745+00:00
-- url     : https://prove2.me/theorems/40d6f882-f39f-4743-82d8-9620b0813ce0
-- title:
--   Vector circuits of symmetric gates and Cook's register recursion
-- statement:
--   Layered **vector circuits** of symmetric gates, together with the integer-register form of Cook's recursion that evaluates them catalytically.
--
--   A vector circuit $C$ has levels $0,\dots,D$. Level $\ell$ has nodes $0,\dots,\mathrm{size}(\ell)-1$. Each node is either a *vector* node with $F$ lanes or an *item* node with one lane. Every node of level $\ell\ge 1$ is a gate $i$ with inputs $\mathrm{src}(\ell,i,k)$ on level $\ell-1$, for $k$ below its fan-in. At output lane $s$, an input edge contributes according to its selector:
--
--   1. `al`: lane $s$ of a vector source, or the bit of an item source;
--   2. `sum`: the number of true lanes of the source;
--   3. `lane t`: lane $t$ of a vector source.
--
--   The gate's value at lane $s$ is $\mathrm{tbl}(\mathrm{count}\bmod m)$, where $m=\mathrm{md}(\ell,i)$ and the table has a single exceptional residue $e$ and polarity $p$:
--   $$\mathrm{tbl}(t)=[t=e]\oplus p .$$
--   Every symmetric gate used in the paper's sorting circuit (AND, OR, NOR, XOR, EXACT$_q$, copy) has this form. `valAt` gives the values of all nodes.
--
--   Registers are integers. There is an output register $R[\ell,i,s]$ for every lane, and helper registers $H[\ell,i,v,s]$ for $v<m$. On level $\ell$, the steps are:
--
--   1. step i: $R \mathrel{-}= \sigma H[\mathrm{idx}]$, where $\mathrm{idx}$ is the register count of the gate's inputs modulo $m$;
--   2. step iii: $H[v]\mathrel{+}=\sigma\,\mathrm{tbl}(\mathrm{idx}-v \bmod m)$;
--   3. step v: $R\mathrel{+}=\sigma H[\mathrm{idx}]$;
--   4. the input step, which adds the input values on level $0$.
--
--   Cook's recursion then reads
--   $$A_{\ell+1}= \mathrm{v}\circ A_\ell^{-1}\circ \mathrm{iii}\circ A_\ell\circ \mathrm{i}.$$
--   This is the register algorithm of Section 3.1 of the source (proof of Theorem 1.1), extended from scalar gates to SIMD vector nodes.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1, proof of Theorem 1.1

import Mathlib
set_option autoImplicit false
namespace CS494S
inductive Sel where
  | al
  | sum
  | lane (t : ℕ)
deriving DecidableEq
structure VC where
  F : ℕ
  depth : ℕ
  size : ℕ → ℕ
  vec : ℕ → ℕ → Bool
  fanin : ℕ → ℕ → ℕ
  src : ℕ → ℕ → ℕ → ℕ
  sel : ℕ → ℕ → ℕ → Sel
  md : ℕ → ℕ → ℕ
  ex : ℕ → ℕ → ℕ
  pol : ℕ → ℕ → Bool
namespace VC
variable (C : VC)
def lanes (ℓ i : ℕ) : ℕ := if C.vec ℓ i then C.F else 1
def tbl (ℓ i t : ℕ) : Bool := decide (t = C.ex ℓ i) != C.pol ℓ i
def edgeVal (srcVec : Bool) (v : ℕ → Bool) (sl : Sel) (s : ℕ) : ℕ :=
  match sl with
  | .al => if srcVec then (v s).toNat else (v 0).toNat
  | .sum => if srcVec then ∑ t ∈ Finset.range C.F, (v t).toNat else (v 0).toNat
  | .lane t => (v t).toNat
def count (v : ℕ → ℕ → Bool) (ℓ i s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (C.fanin ℓ i),
    C.edgeVal (C.vec (ℓ - 1) (C.src ℓ i k)) (v (C.src ℓ i k)) (C.sel ℓ i k) s
def valAt (iv : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0 => iv
  | ℓ + 1 => fun i s => C.tbl (ℓ + 1) i (C.count (valAt iv ℓ) (ℓ + 1) i s % C.md (ℓ + 1) i)
def WF : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ C.depth → ∀ i, i < C.size ℓ →
    0 < C.md ℓ i ∧ C.ex ℓ i < C.md ℓ i ∧
    ∀ k, k < C.fanin ℓ i → C.src ℓ i k < C.size (ℓ - 1) ∧
      match C.sel ℓ i k with
      | .al => C.vec (ℓ - 1) (C.src ℓ i k) = true → C.vec ℓ i = true
      | .sum => True
      | .lane t => C.vec (ℓ - 1) (C.src ℓ i k) = true ∧ t < C.F
end VC
inductive RN where
  | out (ℓ i s : ℕ)
  | hlp (ℓ i v s : ℕ)
deriving DecidableEq
abbrev Regs := RN → ℤ
namespace VC
variable (C : VC)
def edgeReg (ρ : Regs) (ℓ j : ℕ) (sl : Sel) (s : ℕ) : ℤ :=
  match sl with
  | .al => if C.vec (ℓ - 1) j then ρ (.out (ℓ - 1) j s) else ρ (.out (ℓ - 1) j 0)
  | .sum => if C.vec (ℓ - 1) j then ∑ t ∈ Finset.range C.F, ρ (.out (ℓ - 1) j t)
      else ρ (.out (ℓ - 1) j 0)
  | .lane t => ρ (.out (ℓ - 1) j t)
def rcount (ρ : Regs) (ℓ i s : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (C.fanin ℓ i), C.edgeReg ρ ℓ (C.src ℓ i k) (C.sel ℓ i k) s
def idx (ρ : Regs) (ℓ i s : ℕ) : ℕ := (C.rcount ρ ℓ i s % (C.md ℓ i : ℤ)).toNat
def Live (ℓ i s : ℕ) : Bool := decide (i < C.size ℓ) && decide (s < C.lanes ℓ i)
def stepI (σ : ℤ) (ℓ : ℕ) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out ℓ' i s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true then ρ r - σ * ρ (.hlp ℓ i (C.idx ρ ℓ i s) s) else ρ r
  | .hlp _ _ _ _ => ρ r
def stepIII (σ : ℤ) (ℓ : ℕ) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out _ _ _ => ρ r
  | .hlp ℓ' i v s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true ∧ v < C.md ℓ i then
        ρ r + σ * (if C.tbl ℓ i ((C.idx ρ ℓ i s + C.md ℓ i - v) % C.md ℓ i) then 1 else 0)
      else ρ r
def stepV (σ : ℤ) (ℓ : ℕ) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out ℓ' i s =>
      if ℓ' = ℓ ∧ C.Live ℓ i s = true then ρ r + σ * ρ (.hlp ℓ i (C.idx ρ ℓ i s) s) else ρ r
  | .hlp _ _ _ _ => ρ r
def stepIn (σ : ℤ) (iv : ℕ → ℕ → Bool) (ρ : Regs) : Regs := fun r =>
  match r with
  | .out ℓ' i s =>
      if ℓ' = 0 ∧ C.Live 0 i s = true then ρ r + σ * (if iv i s then 1 else 0) else ρ r
  | .hlp _ _ _ _ => ρ r
def cookA (iv : ℕ → ℕ → Bool) : ℕ → Bool → Regs → Regs
  | 0, false => C.stepIn 1 iv
  | 0, true => C.stepIn (-1) iv
  | ℓ + 1, false => fun ρ =>
      C.stepV 1 (ℓ + 1) (cookA iv ℓ true (C.stepIII 1 (ℓ + 1) (cookA iv ℓ false
        (C.stepI 1 (ℓ + 1) ρ))))
  | ℓ + 1, true => fun ρ =>
      C.stepI (-1) (ℓ + 1) (cookA iv ℓ true (C.stepIII (-1) (ℓ + 1) (cookA iv ℓ false
        (C.stepV (-1) (ℓ + 1) ρ))))
def RN.lvl : RN → ℕ
  | .out ℓ _ _ => ℓ
  | .hlp ℓ _ _ _ => ℓ
end VC
end CS494S


