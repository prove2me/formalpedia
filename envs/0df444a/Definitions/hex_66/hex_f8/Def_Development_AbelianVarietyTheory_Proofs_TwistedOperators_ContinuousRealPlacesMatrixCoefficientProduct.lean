-- Prove2me | Definitions.hex_66.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRealPlacesMatrixCoefficientProduct
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRealPlacesMatrixCoefficientProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:13.485315+00:00
-- url     : https://prove2.me/theorems/66f80f17-a96a-5a38-b488-799159a234b1
-- title:
--   Continuous Real Places Matrix Coefficient Product
-- statement:
--   Definitions and structural lemmas for Continuous Real Places Matrix Coefficient Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousRealPlacesMatrixCoefficientProduct.lean

import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReindexUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SepPer.CoefCont
end GlobalTheory.SepPer.CoefCont


