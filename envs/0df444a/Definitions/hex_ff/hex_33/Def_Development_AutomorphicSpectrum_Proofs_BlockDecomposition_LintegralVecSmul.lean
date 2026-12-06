-- Prove2me | Definitions.hex_ff.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralVecSmul
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralVecSmul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:19:35.867983+00:00
-- url     : https://prove2.me/theorems/ff339987-ea30-5579-a607-ac9ed467ffbd
-- title:
--   Lintegral Vec Smul
-- statement:
--   Definitions and structural lemmas for Lintegral Vec Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralVecSmul.lean

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_a9.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CountingPairs
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS PositivityTheory.AdelicQuotientData
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CompanionTheory.UnipotentNormalizer
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
def locId (w : Pl E) : (w.adicCompletion E)ˣ →* (Ad E)ˣ := (finId E).comp (Units.map (corner (sLoc E w)))
end GlobalTheory.CompanionTheory.UnipotentNormalizer
namespace GlobalTheory.CompanionTheory.UnipotentNormalizer
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
def colS (e : Fin k → ℤ) (j : ℕ) : ℤ := ∑ p : UnipotentBlockColumnIndex k j j, (e p.1.1 - e p.1.2)
def totS (e : Fin k → ℤ) (d : ℕ) : ℤ := ∑ i ∈ Finset.range d, colS e (k - (i + 1))
variable [IsTotallyComplex E]
end GlobalTheory.CompanionTheory.UnipotentNormalizer
end


