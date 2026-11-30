-- Prove2me | Definitions.hex_f0.hex_9d.Def_BN_M_Elim
-- name    : BN_M_Elim
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:41:26.572544+00:00
-- url     : https://prove2.me/theorems/f09d307e-c432-5c73-87e7-5ce9833cabda
-- title:
--   Elim
-- statement:
--   Definitions and structural lemmas for Elim, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
namespace BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
def schurComplementEntry (A : Matrix ι ι ℝ) (e : Fin r → ι) (α j : ι) : ℝ :=
  A α j - (fun i ↦ A α (e i)) ⬝ᵥ ((A.submatrix e e)⁻¹ *ᵥ fun i ↦ A (e i) j)
variable {k p : ℕ}
def zKron (s t : Fin k → ℝ) : Matrix (Fin k) (Fin 2 × Fin 2) ℝ :=
  fun i p ↦ zVec s t i p.1 * zVec s t i p.2
open Finset
def elimKernelZZ (t : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun a b ↦ (1 + t a * t b) ^ 2
def elimKernelZY (t : Fin k → ℝ) (x : ℝ) : Fin k → ℝ :=
  fun a ↦ (max (t a - x) 0) ^ 2
def elimSnoc {m : ℕ} (e : Fin m → Fin k) (z : Fin k) : Fin m.succ → Fin k :=
  fun a ↦ if h : a = Fin.last m then z else e (a.castPred h)
def elimI (m : ℕ) : Finset (Fin m.succ) :=
  univ.map Fin.castSuccEmb
def elimIDiag (s d : Fin k → ℝ) {m : ℕ} (e : Fin m → Fin k) : Fin m.succ → ℝ :=
  fun a ↦ if h : a = Fin.last m then 0 else s (e (a.castPred h)) * d (e (a.castPred h))
def elimGramZZ (s t : Fin k → ℝ) {m : ℕ} (e : Fin m → Fin k) (αidx jidx : Fin k) :
    Matrix (Fin m.succ) (Fin m.succ) ℝ :=
  of fun a b ↦
    s (elimSnoc e αidx a) * s (elimSnoc e jidx b) *
      (1 + t (elimSnoc e αidx a) * t (elimSnoc e jidx b)) ^ 2
def elimLastDiag (s : Fin k → ℝ) (d : Fin k → ℝ) {m : ℕ} (αidx jidx : Fin k) :
    Fin m.succ → ℝ :=
  fun a ↦ if a = Fin.last m ∧ αidx = jidx then s αidx * d αidx else 0
def elimGramZY (s t : Fin k → ℝ) (ρval xval : ℝ) {m : ℕ} (e : Fin m → Fin k)
    (jidx : Fin k) : Matrix (Fin m.succ) (Fin m.succ) ℝ :=
  of fun a b ↦
    if a = Fin.last m then
      s (elimSnoc e jidx b) * ρval * (max (t (elimSnoc e jidx b) - xval) 0) ^ 2
    else
      s (elimSnoc e jidx a) * s (elimSnoc e jidx b) *
        (1 + t (elimSnoc e jidx a) * t (elimSnoc e jidx b)) ^ 2
def elimRowY {m : ℕ} (e : Fin m → Fin k) (ℓ : Fin p) : Fin m.succ → ConfigIdx k p :=
  fun a ↦ if h : a = Fin.last m then idxY ℓ else idxZ (p := p) (e (a.castPred h))
def elimKernelMinorZY (t : Fin k → ℝ) (xval : ℝ) {m : ℕ}
    (e : Fin m → Fin k) (jidx : Fin k) : Matrix (Fin m.succ) (Fin m.succ) ℝ :=
  of fun a b ↦
    if a = Fin.last m then
      elimKernelZY t xval (elimSnoc e jidx b)
    else
      elimKernelZZ t (elimSnoc e jidx a) (elimSnoc e jidx b)
def elimRowArg (t : Fin k → ℝ) (xval : ℝ) {m : ℕ}
    (e : Fin m → Fin k) (jidx : Fin k) : Fin m.succ → ℝ :=
  fun a ↦ if a = Fin.last m then xval else -1 / t (elimSnoc e jidx a)
def elimColArg (t : Fin k → ℝ) {m : ℕ}
    (e : Fin m → Fin k) (jidx : Fin k) : Fin m.succ → ℝ :=
  fun b ↦ t (elimSnoc e jidx b)
def elimEEmbed : Option (Fin k) → ConfigIdx k p
  | none => idxZ0
  | some i => idxZ i
def elimT : Fin p → ConfigIdx k p := idxY
def elimEE (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  (M (Xconfig s t ρ x)).submatrix elimEEmbed elimEEmbed
def elimET (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (Option (Fin k)) (Fin p) ℝ :=
  (M (Xconfig s t ρ x)).submatrix elimEEmbed elimT
def elimTE (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (Fin p) (Option (Fin k)) ℝ :=
  (M (Xconfig s t ρ x)).submatrix elimT elimEEmbed
def elimTT (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (M (Xconfig s t ρ x)).submatrix elimT elimT
def elimSchurR (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  elimTT s t ρ x - elimTE s t ρ x * (elimEE s t ρ x)⁻¹ * elimET s t ρ x
def extendByZeroT (R : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ :=
  fun α β =>
    match configIdxEquiv k p α, configIdxEquiv k p β with
    | Sum.inr j, Sum.inr ℓ => R j ℓ
    | _, _ => 0
def elimRes (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin k)
    (α : ConfigIdx k p) : ℝ :=
  schurComplementEntry (M (Xconfig s t ρ x))
    (idxZ (p := p) ∘ Fin.castLE (Nat.le_of_lt j.isLt)) α (idxZ j)
def elimPivot (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin k) : ℝ :=
  schurComplementEntry
    ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))
    (Fin.castLE (Nat.le_of_lt j.isLt)) j j
def elimVec0 (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) : ConfigIdx k p → ℝ :=
  fun α =>
    M (Xconfig s t ρ x) α idxZ0 /
      Real.sqrt (M (Xconfig s t ρ x) idxZ0 idxZ0)
def elimVec (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin k) :
    ConfigIdx k p → ℝ :=
  fun α => elimRes s t ρ x j α / Real.sqrt (elimPivot s t ρ x j)
def elimC0Factor (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Fin (k + 1) → ConfigIdx k p → ℝ :=
  Fin.cons (elimVec0 s t ρ x) (elimVec s t ρ x)
def elimC0 (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ :=
  ∑ a : Fin (k + 1), vecMulVec (elimC0Factor s t ρ x a) (elimC0Factor s t ρ x a)
def elimColE (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (α : ConfigIdx k p) :
    Option (Fin k) → ℝ :=
  fun a => M (Xconfig s t ρ x) α (elimEEmbed a)
def elimGramE (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ :=
  fun α β =>
    elimColE s t ρ x α ⬝ᵥ (elimEE s t ρ x)⁻¹ *ᵥ elimColE s t ρ x β
def elimZLead (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) {m : ℕ} (hm : m ≤ k) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p))).submatrix
    (Fin.castLE hm) (Fin.castLE hm)
def elimColZLead (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) {m : ℕ} (hm : m ≤ k)
    (α : ConfigIdx k p) : Fin m → ℝ :=
  fun i => M (Xconfig s t ρ x) α (idxZ (Fin.castLE hm i))
def elimGramZLead (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) {m : ℕ} (hm : m ≤ k) :
    Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ :=
  fun α β =>
    elimColZLead s t ρ x hm α ⬝ᵥ
      (elimZLead s t ρ x hm)⁻¹ *ᵥ elimColZLead s t ρ x hm β
def elimEEInv (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  fun a b =>
    match a, b with
    | none, none => (M (Xconfig s t ρ x) idxZ0 idxZ0)⁻¹
    | none, some _ => 0
    | some _, none => 0
    | some i, some h =>
        ((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p)))⁻¹ i h
end
end BN


