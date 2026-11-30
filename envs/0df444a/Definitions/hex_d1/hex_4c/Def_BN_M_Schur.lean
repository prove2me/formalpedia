-- Prove2me | Definitions.hex_d1.hex_4c.Def_BN_M_Schur
-- name    : BN_M_Schur
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:48:08.349213+00:00
-- url     : https://prove2.me/theorems/d14cafb7-0f36-5610-a802-227be951dea1
-- title:
--   Schur
-- statement:
--   Definitions and structural lemmas for Schur, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix
open scoped Matrix
namespace BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
end
noncomputable section
open Finset
variable {k p : ℕ}
def configQ (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) : ℝ :=
  s i / configD t ρ x i
def configγ (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) : ℝ :=
  configσ s - ∑ i, configQ s t ρ x i
def configF (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (ConfigIdx k p) (Fin 3) ℝ :=
  fun α =>
    match configIdxEquiv k p α with
    | Sum.inl none => e (0 : Fin 3)
    | Sum.inl (some i) => s i • v (t i)
    | Sum.inr j => ρ j • b (x j)
def configL (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Matrix (ConfigIdx k p) (ConfigIdx k p) ℝ :=
  ∑ i, s i • vecMulVec
      (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i))
      (e (idxZ0 : ConfigIdx k p) - e (idxZ (p := p) i))
    + ∑ i, ∑ j, (s i * ρ j * truncSq (t i) (x j)) •
        vecMulVec (e (idxZ (p := p) i) - e (idxY (k := k) j))
          (e (idxZ (p := p) i) - e (idxY (k := k) j))
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
def configEEmbed : Option (Fin k) → ConfigIdx k p
  | none => idxZ0
  | some i => idxZ i
def configLEE : Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  (configL s t ρ x).submatrix configEEmbed configEEmbed
def configW : Option (Fin k) → ℝ
  | none => 1
  | some i => (configD t ρ x i)⁻¹
def configLEE_invDiag : Matrix (Option (Fin k)) (Option (Fin k)) ℝ :=
  diagonal fun
    | none => 0
    | some i => (s i * configD t ρ x i)⁻¹
def configLTT : Matrix (Fin p) (Fin p) ℝ :=
  (configL s t ρ x).submatrix idxY idxY
def configLTE : Matrix (Fin p) (Option (Fin k)) ℝ :=
  (configL s t ρ x).submatrix idxY (configEEmbed (p := p))
def configLET : Matrix (Option (Fin k)) (Fin p) ℝ :=
  (configL s t ρ x).submatrix (configEEmbed (p := p)) idxY
def configFE : Matrix (Option (Fin k)) (Fin 3) ℝ :=
  (configF s t ρ x).submatrix (configEEmbed (p := p)) id
def configFT : Matrix (Fin p) (Fin 3) ℝ :=
  (configF s t ρ x).submatrix idxY id
def configLred (_hs : ∀ i, 0 < s i) (_hρ : ∀ j, 0 < ρ j)
    (_hγ : 0 < configγ s t ρ x) : Matrix (Fin p) (Fin p) ℝ :=
  configLTT s t ρ x -
    configLTE s t ρ x * (configLEE s t ρ x)⁻¹ * configLET s t ρ x
def configU (_hs : ∀ i, 0 < s i) (_hρ : ∀ j, 0 < ρ j)
    (_hγ : 0 < configγ s t ρ x) : Matrix (Fin p) (Fin 3) ℝ :=
  configFT s t ρ x -
    configLTE s t ρ x * (configLEE s t ρ x)⁻¹ * configFE s t ρ x
def configInvFE : Matrix (Option (Fin k)) (Fin 3) ℝ :=
  (configLEE s t ρ x)⁻¹ * configFE s t ρ x
def configC1 : Matrix (Fin p) (Fin p) ℝ :=
  fun j ℓ =>
    ρ j *
      (U t (configQ s t ρ x) (configγ s t ρ x) (x j) ⬝ᵥ
        𝒦 t (configQ s t ρ x) (configγ s t ρ x) *ᵥ
          U t (configQ s t ρ x) (configγ s t ρ x) (x ℓ)) *
      ρ ℓ
def configLredWeights (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) : ConfigIdx k p → ConfigIdx k p → ℝ :=
  fun α β =>
    match configIdxEquiv k p α, configIdxEquiv k p β with
    | Sum.inr j, Sum.inr ℓ =>
        if j < ℓ then -(configLred s t ρ x hs hρ hγ j ℓ) else 0
    | _, _ => 0
section PairCopy
variable {n : Type*} [Fintype n] [DecidableEq n]
def pairLeft (p : n → ℝ) (i j : n) : n → ℝ :=
  fun k => if k = i then p i + p j else if k = j then 0 else p k
def pairRight (p : n → ℝ) (i j : n) : n → ℝ :=
  fun k => if k = i then 0 else if k = j then p i + p j else p k
variable [LinearOrder n]
def offDiagLt : Finset (n × n) :=
  Finset.univ.offDiag.filter (fun p => p.1 < p.2)
def weightedLaplacian (ℓ : n → n → ℝ) : Matrix n n ℝ :=
  ∑ p ∈ offDiagLt, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)
end PairCopy
end
end BN


