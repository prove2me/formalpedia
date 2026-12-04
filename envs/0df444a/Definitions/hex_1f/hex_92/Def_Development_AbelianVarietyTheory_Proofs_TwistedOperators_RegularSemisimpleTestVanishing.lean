-- Prove2me | Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:01:28.813377+00:00
-- url     : https://prove2.me/theorems/1f925b65-dca4-529b-a340-61ce154e2f85
-- title:
--   Regular Semisimple Test Vanishing
-- statement:
--   Definitions and structural lemmas for Regular Semisimple Test Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleTestVanishing.lean

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_aa.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralTypeTestVanishStatement
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplittingStatement
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
namespace GlobalTheory.TypesFactor
section Split
variable {ι : Type} [DecidableEq ι] (i : ι) (G : ι → Type) [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
def splitEquiv : (∀ j, G j) ≃ₜ* G i × ∀ j : {j // j ≠ i}, G j :=
  { Homeomorph.piSplitAt i G with map_mul' := fun _ _ => rfl }
variable {i G}
end Split
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
end Gen
end GlobalTheory.TypesFactor
namespace GlobalTheory.TypesFactor
section Gen2
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
def splitAt (S : Finset (HeightOneSpectrum (𝓞 F))) [DecidableEq S] (v₀ : S) :
    GLoc σ J v₀ × (∀ j : {j : S // j ≠ v₀}, GLoc σ J j) ≃ₜ* ∀ v : S, GLoc σ J v :=
  (splitEquiv v₀ fun v : S => GLoc σ J v).symm
variable {σ J}
end Gen2
end GlobalTheory.TypesFactor
namespace GlobalTheory.TypesFactor
section Gen3
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
end Gen3
end GlobalTheory.TypesFactor
namespace GlobalTheory.TypesFactor
end GlobalTheory.TypesFactor


