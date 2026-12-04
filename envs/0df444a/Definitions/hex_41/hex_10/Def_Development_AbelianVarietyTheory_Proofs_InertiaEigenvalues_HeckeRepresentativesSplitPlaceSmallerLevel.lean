-- Prove2me | Definitions.hex_41.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeRepresentativesSplitPlaceSmallerLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeRepresentativesSplitPlaceSmallerLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:42:53.594468+00:00
-- url     : https://prove2.me/theorems/41109367-ffc0-5e83-ab90-058f5a166a47
-- title:
--   Hecke Representatives Split Place Smaller Level
-- statement:
--   Definitions and structural lemmas for Hecke Representatives Split Place Smaller Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeRepresentativesSplitPlaceSmallerLevel.lean

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDoubleCosetOfSmallerLevelSameLocalStatement
import Definitions.hex_10.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSublevelFiniteIndexMorePlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SmallerLevelHecke
open Formalism.IndefR.Lev Formalism.L2.NTheta GlobalTheory.SplitHeckeAdj
end GlobalTheory.SmallerLevelHecke


