-- Prove2me | Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:27:08.796087+00:00
-- url     : https://prove2.me/theorems/4baa3c7d-4d81-4d70-a6f9-94b5805b5e16
-- title:
--   Hermitian Combination Z
-- statement:
--   Definitions and structural lemmas for Hermitian Combination Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
structure Frame (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (w : Fin k → Fin n → ℂ) : Prop where
  ee : ∀ a b, hJ ε (e a) (e b) = 0
  ef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0
  ff : ∀ a b, hJ ε (f a) (f b) = 0
  ez : ∀ a, hJ ε (e a) z = 0
  fz : ∀ a, hJ ε (f a) z = 0
  ew : ∀ a b, hJ ε (e a) (w b) = 0
  fw : ∀ a b, hJ ε (f a) (w b) = 0
  zw : ∀ b, hJ ε z (w b) = 0
  ww : ∀ a b, hJ ε (w a) (w b) = if a = b then 1 else 0
  zz : hJ ε z z ≠ 0
  card : r + r + 1 + k = n
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
abbrev Xs (e : Fin r → Fin n → ℂ) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range e)
def cmb (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (w : Fin k → Fin n → ℂ) (α β : Fin r → ℂ) (γ : ℂ)
    (δ : Fin k → ℂ) : Fin n → ℂ :=
  ∑ a, α a • e a + ∑ a, β a • f a + γ • z + ∑ b, δ b • w b
section U
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
def Mm (w : Fin k → Fin n → ℂ) (a b : Fin k) : ℂ := hJ ε (w a) ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ w b)
def uu (w : Fin k → Fin n → ℂ) (b : Fin k) : Fin n → ℂ := ∑ a, Mm (ε := ε) U w a b • w a
def Vm (w : Fin k → Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ∑ b, vecMulVec (uu (ε := ε) U w b - w b) (star (w b) ᵥ* Formalism.REAL.Jm ε)
variable {U}
end U
end PI.SchurPlaces.LeviLA


