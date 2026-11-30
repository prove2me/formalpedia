-- Prove2me | solution 1 for GlobalTheory.IdeleCovolume.continuous_toGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:19.396395+00:00
-- url     : https://prove2.me/submissions/b43808b6-0495-4059-a1bc-3b06ef39a9ee

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_67.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitOfSumEqZero
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.IdeleCovolume
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]
namespace GlobalTheory.IdeleCovolume
theorem _root_.solution : Continuous (toGL E) :=
  Continuous.units_map _ (by
    change Continuous fun x : Ad E => Matrix.diagonal fun _ : Fin 1 => x
    exact (continuous_pi fun _ => continuous_id).matrix_diagonal)
end GlobalTheory.IdeleCovolume
