-- Prove2me | Definitions.hex_56.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurEquivariantIsometryScalar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurEquivariantIsometryScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:35.756741+00:00
-- url     : https://prove2.me/theorems/56decc76-efff-47c6-bfbc-1f5b9b4d8440
-- title:
--   Schur Equivariant Isometry Scalar
-- statement:
--   Definitions and structural lemmas for Schur Equivariant Isometry Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchurEquivariantIsometryScalar.lean

import Mathlib
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open MeasureTheory GlobalTheory.RealWeil
noncomputable section
open Complex
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Real FourierTransform ContDiff SchwartzMap
namespace GlobalTheory.RealWeil.FourierConjProductVanishing
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {l : Type} [Fintype l]
def pt (p q : EuclideanSpace ℝ l) : l ⊕ l → ℝ := Sum.elim (fun i => p i) (fun i => q i)
def opSet (l : Type) [Fintype l] : Set (L2 l →L[ℂ] L2 l) :=
  Set.range fun cw : ℂ × (l ⊕ l → ℝ) => cw.1 • ((rho cw.2).toContinuousLinearEquiv : L2 l →L[ℂ] L2 l)
end GlobalTheory.RealWeil.FourierConjProductVanishing
namespace GlobalTheory.RealWeil
end GlobalTheory.RealWeil


