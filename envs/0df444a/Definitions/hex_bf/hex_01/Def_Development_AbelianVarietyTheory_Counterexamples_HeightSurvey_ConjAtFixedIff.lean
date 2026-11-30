-- Prove2me | Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:14:06.576531+00:00
-- url     : https://prove2.me/theorems/bf01e3bf-fb07-552a-97d1-2828a371d35b
-- title:
--   Conj At Fixed Iff
-- statement:
--   Definitions and structural lemmas for Conj At Fixed Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
namespace GlobalTheory.SmoothAutCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lin
variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
end Lin
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
def reSig (s : (D.host.E →+* ℂ) → ℕ × ℕ) : HSp D := { V with sig := s }
end GlobalTheory.SmoothAutCheck
end


