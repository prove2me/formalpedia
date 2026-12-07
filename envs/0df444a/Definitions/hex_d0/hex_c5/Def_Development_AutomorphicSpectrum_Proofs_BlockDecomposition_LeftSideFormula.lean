-- Prove2me | Definitions.hex_d0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftSideFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftSideFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:08.410511+00:00
-- url     : https://prove2.me/theorems/d0c5c6ae-9ba7-556a-b0b3-b71435131258
-- title:
--   Left Side Formula
-- statement:
--   Definitions and structural lemmas for Left Side Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftSideFormula.lean

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_a0.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjectionsStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_2f.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSetsStatement
import Definitions.hex_b3.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryActionPreservesHaarLocalStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_82.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasures
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Mass
open scoped TensorProduct ENNReal NNReal Matrix Classical
namespace GlobalTheory.CompanionTheory.SW.LS
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def Phi (θ : ℝ →+* Ainf F) (ε : ℝ) (φ : (Fin 1 → Fin 2 → Ainf F ⊗[F] E) → ℝ)
    (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin 1 → Fin 2 → Fv F v ⊗[F] E))
    (X : Fin 1 → Fin 2 → AF F ⊗[F] E) : ℝ≥0∞ :=
  {X : Fin 1 → Fin 2 → AF F ⊗[F] E | ∀ v, projV v (projFin X) ∈ A v}.indicator
    (fun X => ENNReal.ofReal (φ (dil θ ε (projInf X)))) X
def term (σ : E →ₐ[F] E) (J : Matrix (Fin 2) (Fin 2) E) (θ : ℝ →+* Ainf F) (ε : ℝ)
    (φ : (Fin 1 → Fin 2 → Ainf F ⊗[F] E) → ℝ)
    (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin 1 → Fin 2 → Fv F v ⊗[F] E))
    (ginf : HA (Ainf F) σ J) (g : ∀ v : HeightOneSpectrum (𝓞 F), HA (Fv F v) σ J)
    (X : Fin 1 → Fin 2 → E) : ℝ≥0∞ :=
  {X : Fin 1 → Fin 2 → E | ∀ v, actW (Fv F v) σ J (g v) (ratTup (Fv F v) X) ∈ A v}.indicator
    (fun X => ENNReal.ofReal (φ (dil θ ε (actW (Ainf F) σ J ginf (ratTup (Ainf F) X))))) X
end
end GlobalTheory.CompanionTheory.SW.LS
namespace GlobalTheory.CompanionTheory.SW.LS
open GlobalTheory.CompanionTheory.SW.WBox (cK)
section Coord
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] {d : ℕ}
  (b : Module.Basis (Fin d) F E)
end Coord
section Scale
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Scale
section Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {J : Matrix (Fin 2) (Fin 2) E}
end Dil
end GlobalTheory.CompanionTheory.SW.LS
namespace GlobalTheory.CompanionTheory.SW.LS
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)
end GlobalTheory.CompanionTheory.SW.LS
namespace GlobalTheory.CompanionTheory.SW.LS
open GlobalTheory.CompanionTheory.SW.WBox (cK eW)
end GlobalTheory.CompanionTheory.SW.LS
namespace GlobalTheory.CompanionTheory.SW.LS
open GlobalTheory.CompanionTheory.SW.WBox (cK)
end GlobalTheory.CompanionTheory.SW.LS
namespace GlobalTheory.CompanionTheory.SW.LS
end GlobalTheory.CompanionTheory.SW.LS
namespace GlobalTheory.CompanionTheory.SW.LS
end GlobalTheory.CompanionTheory.SW.LS
end


