-- Prove2me | Definitions.hex_ce.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IoExtCore
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IoExtCore
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:17.069631+00:00
-- url     : https://prove2.me/theorems/ce302354-1946-5f7a-8557-49a02a3d0e3b
-- title:
--   Io Ext Core
-- statement:
--   Definitions and structural lemmas for Io Ext Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IoExtCore.lean

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOfLowSmoothLines
import Definitions.hex_20.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorProductFockVectorExtremalTorusWeightStatement
import Definitions.hex_c5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairRecordCore
import Definitions.hex_fc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecFockCore
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VPNeZeroCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdTh.IoExtCore
open GlobalTheory.AdTh.IoExtPf
end GlobalTheory.AdTh.IoExtCore


