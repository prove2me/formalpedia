-- Prove2me | solution 1 for GlobalTheory.RowReal.kappa_snd_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:04:49.635545+00:00
-- url     : https://prove2.me/submissions/d65de4b1-535e-472b-ad24-78a07a832b58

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
import Theorems.hex_3b.hex_8a.Thm_GlobalTheory_RowReal_kappa_snd_mem
import Theorems.hex_b2.hex_57.Thm_GlobalTheory_RowReal_neg_eq_zero_of_defNode
import Theorems.hex_13.hex_12.Thm_GlobalTheory_RowReal_measurePreserving_mul_right
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_RowReal_measurable_mul_inv_right
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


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
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowReal
theorem _root_.solution (W : G.Weil) (g : Gc D.what₂.Tau (rowSizes D)) (i : Fin (D.R.m + 1)) {M : Vol G}
    {K : Subgroup (GL (Fin (G.V (.grid i D.R.m)).rank) (Lev.EAf D))} (hM : M.IsAt (.grid i D.R.m) K) :
    MeasurePreserving (fun h : GA D (G.V (.grid i D.R.m)) => h * (kappa W g).2 i) (M.ν (.grid i D.R.m))
        (M.ν (.grid i D.R.m)) ∧
      Measurable (fun h : GA D (G.V (.grid i D.R.m)) => h * ((kappa W g).2 i)⁻¹) :=
  ⟨measurePreserving_mul_right hM (neg_eq_zero_of_defNode (X := .grid i D.R.m) ⟨Nat.lt_succ_iff.1 i.2, rfl⟩)
    (kappa_snd_mem W g i), measurable_mul_inv_right _ _⟩
end GlobalTheory.RowReal
