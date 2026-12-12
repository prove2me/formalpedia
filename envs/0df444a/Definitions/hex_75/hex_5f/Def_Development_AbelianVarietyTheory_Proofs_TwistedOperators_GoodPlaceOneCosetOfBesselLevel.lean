-- Prove2me | Definitions.hex_75.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPlaceOneCosetOfBesselLevel
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPlaceOneCosetOfBesselLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:40.810678+00:00
-- url     : https://prove2.me/theorems/755fa84c-2cc3-54f3-9210-dc13de3fb76c
-- title:
--   Good Place One Coset Of Bessel Level
-- statement:
--   Definitions and structural lemmas for Good Place One Coset Of Bessel Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GoodPlaceOneCosetOfBesselLevel.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ad.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlace
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_25.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittLeviDiagonalMemLatticeStabilizerOfUnits
import Definitions.hex_74.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingMemUnitaryAdelicSupportedSubgro
import Definitions.hex_71.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPlacePointConditionTorusInverseDiagIntegralStatement
import Definitions.hex_3f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodPlaceShiftConditionTorusDiagIntegralStatement
import Definitions.hex_d4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotropicConditionLastTorusDiagonalIntegralStatement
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
noncomputable section
namespace GlobalTheory.OneCosetGood
variable {D : D7}
end GlobalTheory.OneCosetGood
namespace GlobalTheory.OneCosetGood
open GlobalTheory.FinPl (Lat idAt intAt grpAt InK)
end GlobalTheory.OneCosetGood
end


