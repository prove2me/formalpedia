-- Prove2me | Definitions.hex_86.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthRealHeisenbergTranslatesVacuumOfOrthFock
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthRealHeisenbergTranslatesVacuumOfOrthFock
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T22:03:53.85521+00:00
-- url     : https://prove2.me/theorems/86bc4423-7ca8-5b9e-b974-e1295d9287c0
-- title:
--   Orth Real Heisenberg Translates Vacuum Of Orth Fock
-- statement:
--   Definitions and structural lemmas for Orth Real Heisenberg Translates Vacuum Of Orth Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OrthRealHeisenbergTranslatesVacuumOfOrthFock.lean

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FockRealOrth
section Coord
open Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.FockDensity
open scoped ENNReal ComplexOrder
end Coord
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
end GlobalTheory.FockRealOrth
end


