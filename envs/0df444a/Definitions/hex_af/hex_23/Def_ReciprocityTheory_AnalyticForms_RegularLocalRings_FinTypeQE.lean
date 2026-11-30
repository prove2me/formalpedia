-- Prove2me | Definitions.hex_af.hex_23.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinTypeQE
-- name    : ReciprocityTheory_AnalyticForms_RegularLocalRings_FinTypeQE
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T03:46:54.615627+00:00
-- url     : https://prove2.me/theorems/af23b38e-17a2-4778-9bab-8b7971cf0454
-- title:
--   Fin Type QE
-- statement:
--   Definitions and structural lemmas for Fin Type QE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/FinTypeQE.lean

import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
namespace ReciprocityTheory.AnForm.R.FinalTheorems
def FinTypeQE : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A], QERing A
end ReciprocityTheory.AnForm.R.FinalTheorems


