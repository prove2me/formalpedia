-- Prove2me | Definitions.hex_4f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBounds
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeReferenceLatticeStabiliserBounds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:11:50.998051+00:00
-- url     : https://prove2.me/theorems/4f7a14af-0851-59a0-80a4-893a79642335
-- title:
--   Covolume Reference Lattice Stabiliser Bounds
-- statement:
--   Definitions and structural lemmas for Covolume Reference Lattice Stabiliser Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumeReferenceLatticeStabiliserBounds.lean

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Definitions.hex_72.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundIpow
import Definitions.hex_d3.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundSkew
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Definitions.hex_8f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayersStatement
import Definitions.hex_48.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueMulMemBoxTriangularLayersStatement
import Definitions.hex_b4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerFromCoordinatesProductLawStatement
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPlStatement
import Definitions.hex_76.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureCommonStabilizerCoordsBoxImageStatement
import Definitions.hex_bb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealFrameAutomorphismUnitriangularRowsCoordsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelMatrixSkewCoordinatesRationalAutStatement
import Definitions.hex_a1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpaceStatement
import Definitions.hex_75.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLiftStatement
import Definitions.hex_b5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalSetRowsMiddleSpaceStatement
import Definitions.hex_a5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerCovolumeProductPowTwoSidedBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegVol.RefCov
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {N : NF H r} {k : ℕ} {ι : Type}
  {σ : ι → (K →+* ℂ)} {ρ : ℝ} {β : Fin r → ℕ} {Φ : ι → V → Fin (2 * r + k + 1) → ℂ} {z z' : ι → Fin (2 * r + k + 1) → ℂ}
  {g : ι → Mat k r}
end GlobalTheory.DegVol.RefCov


