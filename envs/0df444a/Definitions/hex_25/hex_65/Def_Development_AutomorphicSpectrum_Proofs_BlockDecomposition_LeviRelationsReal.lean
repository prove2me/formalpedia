-- Prove2me | Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:53:39.73194+00:00
-- url     : https://prove2.me/theorems/25652248-3bb0-5304-8358-da3b07b99af1
-- title:
--   Levi Relations Real
-- statement:
--   Definitions and structural lemmas for Levi Relations Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
namespace GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
section Abstract
variable {L R : Type*} [Fintype L] [DecidableEq L] [Ring R] [Algebra ℂ R]
def quadA (u : L → L → R) (M : L → L → ℂ) : R := ∑ l : L, ∑ k : L, M l k • u k l
end Abstract
section Matrix
def adG (s : Bool) (p q : Fin n) (u : Bool) (x y : Fin n) (k : Lt n) : ℂ :=
  (if q = x ∧ k.1 = xor s u ∧ k.2.1 = (p, y) then 1 else 0) -
    (if y = p ∧ k.1 = xor s u ∧ k.2.1 = (x, q) then 1 else 0)
def Mx (lev : Fin n → ℕ) (s : Bool) (p q : Fin n) (l k : Lt n) : ℂ :=
  if inUU lev l then adCL s p q l k else 0
end Matrix
section Ops
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def xS (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool) (p q : Fin n) : Module.End ℂ V :=
  if s then pA E1 E2 p q else kA E1 E2 p q
def Tc (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) (s : Bool) (p q : Fin n) : Module.End ℂ (Cq n V) :=
  (liftL n (xS E1 E2 s p q) : Module.End ℂ (Cq n V)) + adLL lev s p q
end Ops
section Final
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end Final
end GlobalTheory.CompanionTheory.LevChainRel


