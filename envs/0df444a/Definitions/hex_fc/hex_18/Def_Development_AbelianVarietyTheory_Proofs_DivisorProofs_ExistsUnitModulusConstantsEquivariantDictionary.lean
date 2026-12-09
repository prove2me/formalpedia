-- Prove2me | Definitions.hex_fc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitModulusConstantsEquivariantDictionary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitModulusConstantsEquivariantDictionary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T17:51:53.389264+00:00
-- url     : https://prove2.me/theorems/fc18a9dd-4fa1-5a85-9e0a-f5f94359a67e
-- title:
--   Exists Unit Modulus Constants Equivariant Dictionary
-- statement:
--   Definitions and structural lemmas for Exists Unit Modulus Constants Equivariant Dictionary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitModulusConstantsEquivariantDictionary.lean

import Mathlib
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCoreStatement
import Definitions.hex_b0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionEquivariantAtFrameConstantsOfClausesStatement
import Definitions.hex_bd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapRowOfSerOfCore
import Definitions.hex_2d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedDataStatement
import Definitions.hex_32.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuplesStatement
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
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
namespace GlobalTheory.AdTh
end GlobalTheory.AdTh


