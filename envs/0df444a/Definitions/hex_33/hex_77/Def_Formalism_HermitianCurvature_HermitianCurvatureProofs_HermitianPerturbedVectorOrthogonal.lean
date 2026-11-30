-- Prove2me | Definitions.hex_33.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPerturbedVectorOrthogonal
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPerturbedVectorOrthogonal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T07:47:11.608097+00:00
-- url     : https://prove2.me/theorems/3377e452-79b9-4819-975c-00051ea37473
-- title:
--   Hermitian Perturbed Vector Orthogonal
-- statement:
--   Definitions and structural lemmas for Hermitian Perturbed Vector Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean

import Definitions.hex_35.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInsertionVectorOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
namespace Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants
noncomputable section
section N2d
variable {k : ℕ} (m : ℕ) (i : Fin (m + 1)) (ν : Fin (2 * (m + 1) + k + 1) → ℂ)
def VpF : Fin (2 * (m + 1) + k + 1) → ℂ := fun p =>
  bvec (esI k (m + 1) i) p - ν p + (-(herm (Hpk k (m + 1)) ν ν) / 2) * bvec (eI k (m + 1) i) p
end N2d
end
end Formalism.FourierDecayAlt.P.SignAntidiagonal


