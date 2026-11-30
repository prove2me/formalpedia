-- Prove2me | Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:06:49.676536+00:00
-- url     : https://prove2.me/theorems/420299fd-3957-5b2b-9451-6532de3b277c
-- title:
--   Dominant Elements Gl Valued
-- statement:
--   Definitions and structural lemmas for Dominant Elements Gl Valued, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantElementsGlValued.lean

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct
open scoped Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.DomGLVal
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
def Integ (g : GL (Fin n) L) : Prop :=
  (∀ i j, Valued.v ((g : Matrix (Fin n) (Fin n) L) i j) ≤ 1) ∧
    ∀ i j, j < i → Valued.v ((g : Matrix (Fin n) (Fin n) L) i j) < 1
def cc : WithZero (Multiplicative ℤ) := ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
section Top
open Filter Topology
end Top
section Main
variable (D : CassData (GL (Fin n) L))
end Main
end GlobalTheory.CompanionTheory.DomGLVal


