-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.FibN.rmulHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:09:37.40064+00:00
-- url     : https://prove2.me/submissions/4589a4b9-668f-44fb-aaec-0856c90bd987

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_11.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightActionIdentities
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_6c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUniqueSquareRootNearOneStatement
import Definitions.hex_49.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLowerBoundNearInjectiveStatement
import Definitions.hex_0e.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralUniformNearParameterStatement
import Definitions.hex_e8.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBumpWithNonzeroIntegralStatement
import Definitions.hex_15.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibrationUniqueStatement
import Definitions.hex_75.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
namespace GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
theorem _root_.solution (R : Type) {F E : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] {M n : ℕ}
    (g : Matrix (Fin n) (Fin n) (R ⊗[F] E)) (X : Fin n → Fin M → R ⊗[F] E) :
    rmulHom R g X = GlobalTheory.CompanionTheory.SW.rmul R X g := rfl
end GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
