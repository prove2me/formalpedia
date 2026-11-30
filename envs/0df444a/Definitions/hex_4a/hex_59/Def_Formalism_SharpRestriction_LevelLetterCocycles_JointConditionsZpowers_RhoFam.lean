-- Prove2me | Definitions.hex_4a.hex_59.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_RhoFam
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_RhoFam
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:22.317001+00:00
-- url     : https://prove2.me/theorems/4a59fa02-69fd-43e9-b8a6-b3f1e256e238
-- title:
--   Rho Fam
-- statement:
--   Definitions and structural lemmas for Rho Fam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/RhoFam.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
namespace FamilyRepresentationConstants
variable {D : D7}
abbrev RFam (D : D7) : Type := ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))
abbrev RhoFam (D : D7) : Type := ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))
def CG (constantFirstHub : ℝ) (Q : MvPolynomial (Fin 3) ℕ) : ℝ :=
  max (max constantFirstHub ((∑ m ∈ Q.support, Q.coeff m : ℕ) : ℝ)) (max (Q.totalDegree : ℝ) 1)
def CF (C' A CV C1 : ℝ) : ℝ := max (max C' A) (max (3 * C1) (1 + max CV 0))
def CH (constantSecondHub C1 : ℝ) : ℝ := max (16 * constantSecondHub + 10) (5 * C1)
end FamilyRepresentationConstants
end Formalism.MainNotions.N
end


