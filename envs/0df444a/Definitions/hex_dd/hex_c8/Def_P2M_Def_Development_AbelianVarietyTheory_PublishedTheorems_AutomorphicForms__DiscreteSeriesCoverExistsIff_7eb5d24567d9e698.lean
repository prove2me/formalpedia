-- Prove2me | Definitions.hex_dd.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesCoverExistsIff_7eb5d24567d9e698
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesCoverExistsIff_7eb5d24567d9e698
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:34:38.745919+00:00
-- url     : https://prove2.me/theorems/ddc83c41-8e96-59df-9720-8967aa2c0894
-- title:
--   Discrete Series Cover Exists Iff
-- statement:
--   Definitions and structural lemmas for Discrete Series Cover Exists Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesCoverExistsIff.lean

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
noncomputable section
namespace GlobalTheory.Published
def DiscreteSeriesCoverExists : Prop :=
  ∀ (p q : ℕ) (T : GrpData p q) (lam : Ix p q → ℚ), IsParam lam → ∃ R : DSRep T, HasParam R lam
end GlobalTheory.Published
end


