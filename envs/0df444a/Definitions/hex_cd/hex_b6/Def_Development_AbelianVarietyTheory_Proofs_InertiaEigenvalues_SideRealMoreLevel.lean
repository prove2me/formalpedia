-- Prove2me | Definitions.hex_cd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideRealMoreLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideRealMoreLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:29:24.993006+00:00
-- url     : https://prove2.me/theorems/cdb656bb-f55e-54a0-a24a-0ef96250e47c
-- title:
--   Side Real More Level
-- statement:
--   Definitions and structural lemmas for Side Real More Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SideRealMoreLevel.lean

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RatMatExists
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassPresOfFiniteIndexSubLevelStatement
import Definitions.hex_ed.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassPresFormsFiniteGroupHeckeOperatorsStatement
import Definitions.hex_10.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSublevelFiniteIndexMorePlacesStatement
import Definitions.hex_53.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemSmallerParahoricLevelModFirstBlocksStatement
import Definitions.hex_c0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeRepresentativesSplitPlaceSmallerLevelStatement
import Definitions.hex_de.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HermitianLatticeInvariantUnderLevelStatement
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
namespace GlobalTheory.SideLevel
open Formalism.IndefR.Lev
end GlobalTheory.SideLevel


