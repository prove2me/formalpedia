-- Prove2me | Definitions.hex_a3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensor
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:15:36.998101+00:00
-- url     : https://prove2.me/theorems/a340f0d8-0da3-5d25-be09-ee1b41588fcb
-- title:
--   Split Theta Grid Is Admissible Flip Tensor
-- statement:
--   Definitions and structural lemmas for Split Theta Grid Is Admissible Flip Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitThetaGridIsAdmissibleFlipTensor.lean

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SquareFlipEquivariantBlockDiagonalColumnSubstituStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SquareFlipRowsIntegralGLInvariantStatement
import Definitions.hex_87.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlipGridPathAtSquareSplitStatement
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSplitThetaGridPathFlipGridPathAtSquareStatement
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridPathAvoidsOppositeCornerStatement
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGridPathInnerVerticesFlipGridPathAtSquareStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
namespace GlobalTheory.FlipAdm
end GlobalTheory.FlipAdm
noncomputable section
namespace GlobalTheory.FlipAdm
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
  [BorelSpace k]
variable {G : Grid k}
end
end GlobalTheory.FlipAdm
noncomputable section
namespace GlobalTheory.FlipAdm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
  [BorelSpace k] {G : Grid k}
end GlobalTheory.FlipAdm
noncomputable section
namespace GlobalTheory.FlipAdm
end GlobalTheory.FlipAdm


