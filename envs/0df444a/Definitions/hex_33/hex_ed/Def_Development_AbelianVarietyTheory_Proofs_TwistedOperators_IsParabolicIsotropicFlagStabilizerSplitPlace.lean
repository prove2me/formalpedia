-- Prove2me | Definitions.hex_33.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:44:57.601257+00:00
-- url     : https://prove2.me/theorems/33ed2594-6992-531e-8259-97f34a666add
-- title:
--   Is Parabolic Isotropic Flag Stabilizer Split Place
-- statement:
--   Definitions and structural lemmas for Is Parabolic Isotropic Flag Stabilizer Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsParabolicIsotropicFlagStabilizerSplitPlace.lean

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGlAdaptedBasisMonotoneSubspaceChainStatement
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslatedStandardChainStabilizerRadicalStatement
import Definitions.hex_d6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagParabolicIffSplitPlaceChainStatement
import Definitions.hex_e8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagUnipotentIffSplitChainTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar


