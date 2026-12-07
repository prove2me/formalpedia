-- Prove2me | solution 1 for GlobalTheory.RowReal.compAt_kappa_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:49:14.200364+00:00
-- url     : https://prove2.me/submissions/e02828f0-13e2-40b2-ae3a-6e38d69a80fc

import Mathlib
import Definitions.hex_71.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowSizesNR
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitVacuumStandardLatticesDefinitePair
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_3f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealMeasureUniformInTupleOfThetaLiftScalar
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Theorems.hex_d0.hex_92.Thm_GlobalTheory_RowReal_compAt_vtxPt
import Theorems.hex_1c.hex_c1.Thm_GlobalTheory_RowReal_colU_coe
import Theorems.hex_e7.hex_52.Thm_GlobalTheory_RowReal_kappa_snd
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowReal
theorem _root_.solution {W : G.Weil} (g : Gc D.what₂.Tau (rowSizes D)) (i : Fin (D.R.m + 1))
    (hW : PosOnb W (.grid i D.R.m)) (τ : D.what₂.Tau) : compAt W.θ τ (mt (G.V (.grid i D.R.m)) ((kappa W g).2 i)) =
      W.onb (.grid i D.R.m) τ * ((g.2 i τ : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ).submatrix
        (Fin.cast (rank_gridM G (i := i) (Nat.lt_succ_iff.1 i.2)))
        (Fin.cast (rank_gridM G (i := i) (Nat.lt_succ_iff.1 i.2))) * (W.onb (.grid i D.R.m) τ)⁻¹ := by
  rw [kappa_snd, compAt_vtxPt hW, colU_coe]
end GlobalTheory.RowReal
