-- Prove2me | solution 1 for GlobalTheory.Published.cohomologicalCsdTempered_of_caraianiTempered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:51:24.480206+00:00
-- url     : https://prove2.me/submissions/dc0db22f-b3e8-4017-90a4-65a277271e27

import Mathlib
import Definitions.hex_49.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiTempered_ce47a9e481d5e65e
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrableStatement
import Definitions.hex_fc.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CohomologicalCsdTemperedOfSegments
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b4.hex_3b.Thm_GlobalTheory_T_unitarisable_of_square_integrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (hCar : CaraianiTempered) (hJac : TemperedProductOfSquareIntegrable)
    (hBer : EssSquareIntegrableSegments) : CohomologicalCsdTempered := by
  intro L _ _ _ n hn π hcsd hcoh y σ hloc
  haveI : CharZero (y.adicCompletion L) :=
    charZero_of_injective_algebraMap (algebraMap L (y.adicCompletion L)).injective
  have ht := hCar L n hn π hcsd hcoh y σ hloc
  obtain ⟨h, δ, hd, hδ, he⟩ :=
    (hJac (y.adicCompletion L) n (by omega) σ.V σ.ρ σ.smooth σ.irred).1 ht
  refine ⟨h, δ, hd, fun i => ⟨?_, ?_⟩, he⟩
  · refine (hBer (y.adicCompletion L) (δ i) (hδ i).1).1 ⟨1, isSmoothChar_one, ?_⟩
    rw [IrrGL.tw_one]
    exact (hδ i).2
  · exact GlobalTheory.T.unitarisable_of_square_integrable _ (δ i).1 _ (δ i).rep (δ i).2.rep.smooth (δ i).2.rep.irr (hδ i).2
end GlobalTheory.Published
