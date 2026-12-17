-- Prove2me | Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiEAtS0ColumnPair
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiEAtS0ColumnPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:36:41.49776+00:00
-- url     : https://prove2.me/theorems/479b4c0f-4c6f-57c8-bc97-a7f782aecfb3
-- title:
--   Psi EAt S0 Column Pair
-- statement:
--   Definitions and structural lemmas for Psi EAt S0 Column Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PsiEAtS0ColumnPair.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MxAtOfMemDepLat
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlace
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeScalingAtS0Statement
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridPairingBoundMemCompletionOfMapBoundStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory.CharXFB
noncomputable section
namespace GlobalTheory.CharXFB.HeisenbergPairBadPlaces
end GlobalTheory.CharXFB.HeisenbergPairBadPlaces


