-- Prove2me | Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightZeroSectionValueOnMarkedPeriodSpace
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightZeroSectionValueOnMarkedPeriodSpace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:03:26.88677+00:00
-- url     : https://prove2.me/theorems/ac2e8c32-4cba-58c2-8902-786dd87dde47
-- title:
--   Weight Zero Section Value On Marked Period Space
-- statement:
--   Definitions and structural lemmas for Weight Zero Section Value On Marked Period Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightZeroSectionValueOnMarkedPeriodSpace.lean

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecEqZeroOfComplex
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_d2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDictionaryFrameMemOpenFramesStatement
import Definitions.hex_0c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FamilyUniformisationPointsEqMarkedIsometryStatement
import Definitions.hex_90.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterEqOfMarkedLatticeIsometryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MarkVal
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix
end GlobalTheory.MarkVal
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ConjTwist GlobalTheory.GalTw ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.MarkVal
end GlobalTheory.MarkVal


