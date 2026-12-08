-- Prove2me | Definitions.hex_e4.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodDoubleStepIteratedQuotientIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodDoubleStepIteratedQuotientIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:31:42.702501+00:00
-- url     : https://prove2.me/theorems/e466f37f-8bb6-5af1-bb2c-1c158215e83c
-- title:
--   Bessel Period Double Step Iterated Quotient Integral
-- statement:
--   Definitions and structural lemmas for Bessel Period Double Step Iterated Quotient Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselPeriodDoubleStepIteratedQuotientIntegral.lean

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_fa.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodLinearAndTranslationCombinationStatement
import Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LiftConvContGrowth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SeeSaw.Assemble
section Quot
variable {G : Type} [Group G] [MeasurableSpace G] {R : Subgroup G} {μR : Measure R} {μG : Measure G}
end Quot
end GlobalTheory.SeeSaw.Assemble
end
noncomputable section
namespace GlobalTheory.SeeSaw.Assemble
end GlobalTheory.SeeSaw.Assemble
end


