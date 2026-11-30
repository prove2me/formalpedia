-- Prove2me | Definitions.hex_08.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriOrbitalComparison
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:30.818223+00:00
-- url     : https://prove2.me/theorems/081bd5ad-ea9e-4a07-b4fe-7809e718f5e9
-- title:
--   Iwahori Orbital Comparison
-- statement:
--   Definitions and structural lemmas for Iwahori Orbital Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriOrbitalComparison.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.NormElem
noncomputable section
section Abstract
variable {G : Type*} [Group G]
end Abstract
section Matrices
variable {F : Type*} [Field F] {n : ℕ}
def DiagGL (g : GL (Fin n) F) : Prop := ∀ i j : Fin n, i ≠ j → (g : Matrix (Fin n) (Fin n) F) i j = 0
end Matrices
section Galois
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] {n : ℕ}
end Galois
end
end GlobalTheory.CompanionTheory.NormElem


