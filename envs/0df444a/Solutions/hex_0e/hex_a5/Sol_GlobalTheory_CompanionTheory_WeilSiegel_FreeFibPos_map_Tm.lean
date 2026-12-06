-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos.map_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:01:46.82854+00:00
-- url     : https://prove2.me/submissions/886f52cf-6ec6-4739-8483-6aa0e3535772

import Mathlib
import Definitions.hex_03.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFormPrimitiveVectorPairingStatement
import Definitions.hex_84.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMeasureByInvariantSubgroupStatement
import Definitions.hex_ee.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationHaarBaseStatement
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_b6.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpen
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_08.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneFibreMeasureLocal
import Theorems.hex_49.hex_27.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_cS_add_jx
import Theorems.hex_64.hex_3b.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_continuous_jx
import Theorems.hex_f5.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_map_shift_eq
import Theorems.hex_98.hex_87.Thm_GlobalTheory_CompanionTheory_WeilSiegel_FreeFibPos_measurable_cS
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
theorem _root_.solution (hU : IsOpenEmbedding (Units.val : Kˣ → K)) {s : K →+* K}
    (hsc : Continuous s) {M : ℕ} (J : Matrix (Fin M) (Fin M) K) (x : Fin M → K)
    (hxx : hform s J x x = 0) (h r : K) (μ : Measure (Fin 1 → Fin M → K)) [μ.IsAddHaarMeasure] :
    μ.map (Tm s J x h r) = μ := by
  obtain ⟨C, hCc, hC0⟩ := exists_compact_mem_nhds (0 : K)
  let lam : Measure K := Measure.addHaar
  exact map_shift_eq μ lam (jx x) (continuous_jx x).measurable (cS s J x h r)
    (measurable_cS hU hsc J x h r) (fun Y a => cS_add_jx hxx h r Y a) C hCc.measurableSet
    (Measure.measure_pos_of_mem_nhds lam hC0).ne' hCc.measure_lt_top.ne
end GlobalTheory.CompanionTheory.WeilSiegel.FreeFibPos
