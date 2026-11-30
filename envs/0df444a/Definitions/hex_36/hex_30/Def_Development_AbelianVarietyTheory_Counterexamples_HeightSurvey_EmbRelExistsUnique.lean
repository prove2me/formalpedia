-- Prove2me | Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T06:17:27.874177+00:00
-- url     : https://prove2.me/theorems/36304d43-9a56-5ff7-9616-543be33b0151
-- title:
--   Emb Rel Exists Unique
-- statement:
--   Definitions and structural lemmas for Emb Rel Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EmbRelExistsUnique.lean

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}
end GlobalTheory.AutFunCounterexample
end


