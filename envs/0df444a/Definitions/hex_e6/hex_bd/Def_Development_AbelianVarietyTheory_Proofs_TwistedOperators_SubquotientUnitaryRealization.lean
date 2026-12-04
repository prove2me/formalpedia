-- Prove2me | Definitions.hex_e6.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubquotientUnitaryRealization
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubquotientUnitaryRealization
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:05.341624+00:00
-- url     : https://prove2.me/theorems/e6bd10d2-9845-51b0-be0f-aaca6a33a5a7
-- title:
--   Subquotient Unitary Realization
-- statement:
--   Definitions and structural lemmas for Subquotient Unitary Realization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SubquotientUnitaryRealization.lean

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmooth
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClosureGKSubmoduleStatement
import Definitions.hex_c3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspace
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep CcMat IsBiFinite IsUnitEquiv IsCharFn IsRegSS cent HasOrbInt quotMeas)
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.Published.Langlands
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace GlobalTheory.SubquotRep
variable {n : ℕ} {ε : Fin n → Bool} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
def sqSpace (Z Y : Submodule ℂ X) : Submodule ℂ X := Y.topologicalClosure ⊓ (Z.topologicalClosure)ᗮ
theorem isClosed_sqSpace (Z Y : Submodule ℂ X) : IsClosed (sqSpace Z Y : Set X) :=
  Y.isClosed_topologicalClosure.inter (Submodule.isClosed_orthogonal _)
instance (Z Y : Submodule ℂ X) : CompleteSpace (sqSpace Z Y) := (isClosed_sqSpace Z Y).completeSpace_coe
def sqRep (ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)) (Z Y : Submodule ℂ X) :
    Matrix (Fin n) (Fin n) ℂ → (sqSpace Z Y →L[ℂ] sqSpace Z Y) :=
  fun g => (sqSpace Z Y).orthogonalProjectionOnto ∘L ρ g ∘L (sqSpace Z Y).subtypeL
variable {Z Y : Submodule ℂ X}
variable {ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)}
end GlobalTheory.SubquotRep
namespace GlobalTheory.SubquotRep
variable {n : ℕ} {ε : Fin n → Bool} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {Z Y : Submodule ℂ X} {ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)}
end GlobalTheory.SubquotRep
namespace GlobalTheory.SubquotRep
section Transfer
variable {n : ℕ} {ε : Fin n → Bool} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {ρ : Matrix (Fin n) (Fin n) ℂ → (X →L[ℂ] X)} {H : Submodule ℂ X}
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Transfer
section Exists
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
end Exists
end GlobalTheory.SubquotRep
namespace GlobalTheory.SubquotRep
end GlobalTheory.SubquotRep


