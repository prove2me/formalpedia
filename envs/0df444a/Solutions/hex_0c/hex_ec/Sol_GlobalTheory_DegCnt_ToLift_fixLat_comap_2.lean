-- Prove2me | solution 2 for GlobalTheory.DegCnt.ToLift.fixLat_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:34.154498+00:00
-- url     : https://prove2.me/submissions/c37249e7-0ea4-44f0-acd2-b2878259695f

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_3e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefinitePartLatticeDiscriminantEqQuotienStatement
import Definitions.hex_86.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIotaStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.ToLift
open GlobalTheory.Mass GlobalTheory.DegCnt.DelScale
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {S I C : Submodule K V}
omit [NumberField K] [StarRing K]
theorem solution (Γ : Submodule (𝓞 K) (V × V)) :
    fixLat (Γ.comap ((C.subtype.prodMap C.subtype).restrictScalars (𝓞 K))) = latIn C (fixLat Γ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
