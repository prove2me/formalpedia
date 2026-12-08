-- Prove2me | Definitions.hex_cd.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqZeroOfOrthFock
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqZeroOfOrthFock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T00:59:40.37023+00:00
-- url     : https://prove2.me/theorems/cd233b2b-23f7-556d-ac4c-abfd2d5e04c8
-- title:
--   Eq Zero Of Orth Fock
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Orth Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqZeroOfOrthFock.lean

import Mathlib
import Definitions.hex_37.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLast
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthRealHeisenbergTranslatesVacuumOfOrthFockStatement
import Definitions.hex_d8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthAllHeisenbergTranslatesOfOrthRealLatticeVacuStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunEqZeroOfOrthHeisenbergTranslatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockTotal
end GlobalTheory.FockTotal


