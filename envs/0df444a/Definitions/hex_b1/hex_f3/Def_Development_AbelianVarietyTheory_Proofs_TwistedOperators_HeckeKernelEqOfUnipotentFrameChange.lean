-- Prove2me | Definitions.hex_b1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelEqOfUnipotentFrameChange
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelEqOfUnipotentFrameChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:43:36.710921+00:00
-- url     : https://prove2.me/theorems/b1f3f2b9-2bbb-5d9b-9929-90f0d62eb558
-- title:
--   Hecke Kernel Eq Of Unipotent Frame Change
-- statement:
--   Definitions and structural lemmas for Hecke Kernel Eq Of Unipotent Frame Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeKernelEqOfUnipotentFrameChange.lean

import Mathlib
import Definitions.hex_aa.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSimilitudeTriangularPeriodsOfHeckePoint
import Definitions.hex_62.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyLiftsToLatticeMapScalingForms
import Definitions.hex_2a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermFormEqOfImEqOnSpanningLatticeStatement
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfFlagOfHermFormPreservingStatement
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyTransferEquiv
import Definitions.hex_66.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_HalfDepthValuations
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField
set_option autoImplicit false
namespace GlobalTheory.HeckeInj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HeckeEx MonoidalCategory CartesianMonoidalCategory MonObj
end GlobalTheory.HeckeInj
namespace GlobalTheory.HeckeInj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HeckeEx MonoidalCategory CartesianMonoidalCategory MonObj
end GlobalTheory.HeckeInj


