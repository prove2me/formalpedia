-- Prove2me | Definitions.hex_48.hex_02.Def_BN_M_Config
-- name    : BN_M_Config
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:17:47.986145+00:00
-- url     : https://prove2.me/theorems/4802c471-fe9c-533b-8378-00fcf2d71a38
-- title:
--   Config
-- statement:
--   Definitions and structural lemmas for Config, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
set_option autoImplicit true
namespace BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
abbrev ConfigIdx (k p : ℕ) := Fin (k + 1 + p)
def configIdxEquiv (k p : ℕ) : ConfigIdx k p ≃ Option (Fin k) ⊕ Fin p :=
  (finSumFinEquiv (m := k + 1) (n := p)).symm.trans
    (Equiv.sumCongr (finSuccEquiv k) (Equiv.refl _))
def idxZ0 : ConfigIdx k p := (configIdxEquiv k p).symm (Sum.inl none)
def idxZ (i : Fin k) : ConfigIdx k p := (configIdxEquiv k p).symm (Sum.inl (some i))
def idxY (j : Fin p) : ConfigIdx k p := (configIdxEquiv k p).symm (Sum.inr j)
def z0 : Fin 2 → ℝ := ![1, 0]
def zVec (s t : Fin k → ℝ) (i : Fin k) : Fin 2 → ℝ :=
  ![ -Real.sqrt (s i), Real.sqrt (s i) * t i ]
def yVec (ρ x : Fin p → ℝ) (j : Fin p) : Fin 2 → ℝ :=
  ![ Real.sqrt (ρ j) * x j, Real.sqrt (ρ j) ]
def configVec (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    ConfigIdx k p → Fin 2 → ℝ :=
  fun α =>
    match configIdxEquiv k p α with
    | Sum.inl none => z0
    | Sum.inl (some i) => zVec s t i
    | Sum.inr j => yVec ρ x j
def configMat (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (ConfigIdx k p) (Fin 2) ℝ :=
  fun α c => configVec s t ρ x α c
def Xconfig (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ :=
  fun a b => configVec s t ρ x a ⬝ᵥ configVec s t ρ x b
def configH (t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) : ℝ :=
  ∑ j, ρ j * (max (x j - t i) 0) ^ 2
def configD (t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) : ℝ :=
  1 + configH t ρ x i
def configσ (s : Fin k → ℝ) : ℝ :=
  ∑ i, s i
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
end
end BN


