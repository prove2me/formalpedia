-- Prove2me | Definitions.hex_1c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDoubleCosetPointsChainPlaceByPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDoubleCosetPointsChainPlaceByPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:58:37.680848+00:00
-- url     : https://prove2.me/theorems/1c419638-422a-5265-a771-e76637148ec3
-- title:
--   Row Test Double Coset Points Chain Place By Place
-- statement:
--   Definitions and structural lemmas for Row Test Double Coset Points Chain Place By Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowTestDoubleCosetPointsChainPlaceByPlace.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceAtIff
import Definitions.hex_e6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExOneEqSelf
import Definitions.hex_45.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRowFlagTiltUnique
import Definitions.hex_52.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFinitePointsOfHasLocalLatticeMatrices
import Definitions.hex_37.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmulMtCutPartCompl
import Definitions.hex_d2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridBasePointTrivialOffTensorPlaces
import Definitions.hex_a8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdemAtUniqueOrth
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
namespace GlobalTheory.PlaceChain
open GlobalTheory.ExpansionInvariance
variable {D : D7}
section Fam
variable {P : Finset (Pl D.host.E)} {e : AE D} {eL : P → AE D}
variable (eL) in

def cutS (S : Finset P) {V : HSp D} (g : GA D V) : GA D V := cutPart (∑ w ∈ S, (eL w + cA D (eL w))) V g
end Fam
end GlobalTheory.PlaceChain
namespace GlobalTheory.PlaceChain
open GlobalTheory.ExpansionInvariance
end GlobalTheory.PlaceChain
end


