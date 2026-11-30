-- Prove2me | Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:50:36.89249+00:00
-- url     : https://prove2.me/theorems/08aee62f-2dbc-5628-8bdb-fece13d704dc
-- title:
--   Initial Minor Lift First Entry
-- statement:
--   Definitions and structural lemmas for Initial Minor Lift First Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
def qcRes (A : Type) [CommRing A] (r : ℕ) :
    MvPolynomial (Fin (r + 1 + 1) × Fin (r + 1 + 1)) A →+* MvPolynomial (Fin r × Fin r) A :=
  (eval (idPoint (MvPolynomial (Fin r × Fin r) A) (r + 1 + 1) (r + 1 + 1))).comp (subY A r).toRingHom
def qcLiftI {r s : ℕ} (I : Fin s → Fin r) : Fin (s + 1) → Fin (r + 1 + 1) := Fin.cons 0 (fun p => midI r (I p))
end Formalism.MainNotions.flipOneThree.Pf
end


