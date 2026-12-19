-- Prove2me | Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T07:21:21.446556+00:00
-- url     : https://prove2.me/theorems/c216dcdb-ae9a-549e-86fa-e65c0225ec20
-- title:
--   Column Layer Conditions True Columns Later Stages
-- statement:
--   Definitions and structural lemmas for Column Layer Conditions True Columns Later Stages, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ColumnLayerConditionsTrueColumnsLaterStages.lean

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRangeOfPowG
import Definitions.hex_ff.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColsReLev0
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_93.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieTrF
import Definitions.hex_d4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermEqExtraTied
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_e0.hex_3b.Thm_GlobalTheory_LevelHecke_Main_herm
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_T_exists_standardColumnComparisons_trueColumns
import Theorems.hex_a6.hex_8a.Thm_PI_TwNormLat_W_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top.ColOwe
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Re
variable {B : Base} {C : Cols B} {Z : Later B C} (Z' : Later B C)
set_option maxHeartbeats 4000000 in

def forms0Re {u : B.Word} (T : Forms0 (recOf Z) u) : Forms0 (recOf Z') u :=
  { T with
    atT := atTTRe Z' T.atT
    cls0 := clsRe Z' T.cls0
    val0 := valRe Z' T.val0
    lv0 := lvRe Z' T.lv0 }
end Re
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
section Std
variable (l : I.Laws) {Z : Later B (I.cols l)} (Z' : Later B (I.cols l))
end Std
variable (h : I.Ok) (p : TC.Pins B X) (l : I.Laws)
def tieBase (hZ : Nonempty (Later B (I.cols l))) : ColsTiedSym (I.rec7 l hZ.some) := (GlobalTheory.T.exists_standardColumnComparisons_trueColumns I h p l hZ.some).choose
variable (Z : Later B (I.cols l))
def tieT : ColsTiedSym (I.rec7 l Z) := colsRe Z (tieBase I h p l ⟨Z⟩)
def levT : LevelData (I.rec7 l Z) := (tieT I h p l Z).herm.base.lev0
def formsT (u : B.Word) : Forms0 (I.rec7 l Z) u := ((tieT I h p l Z).forms u).to0
def errT : ErrX (I.rec7 l Z) := errOf (tieT I h p l Z).herm
end GlobalTheory.Mem.Top.ColOwe
end


