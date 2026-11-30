-- Prove2me | Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:35:09.732722+00:00
-- url     : https://prove2.me/theorems/3fe3c2a9-3179-5dd0-ae74-e1357d85e85c
-- title:
--   Is Lattice Between
-- statement:
--   Definitions and structural lemmas for Is Lattice Between, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean

import Definitions.hex_90.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
section Gen
variable {R : Type*} [CommRing R] {M M1 M2 : Type*} [AddCommGroup M] [AddCommGroup M1] [AddCommGroup M2]
  [Module R M] [Module R M1] [Module R M2]
end Gen
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {n : ℕ}
def psi (g : Matrix (Fin n) (Fin n) Qq) : (Fin n → W) →ₗ[W] (Fin n → Qq) :=
  ((Matrix.mulVecLin g).restrictScalars W).comp ((Algebra.linearMap W Qq).compLeft (Fin n))
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt


