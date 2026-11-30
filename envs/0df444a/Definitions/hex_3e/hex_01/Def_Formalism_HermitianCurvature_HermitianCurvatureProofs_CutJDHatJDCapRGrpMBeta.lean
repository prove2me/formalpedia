-- Prove2me | Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:42:44.074985+00:00
-- url     : https://prove2.me/theorems/3e016e80-7a76-521f-b950-ac33483f62e2
-- title:
--   Cut JDHat JDCap RGrp MBeta
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDCap RGrp MBeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
namespace Formalism.FourierDecayAlt.P.CutMP
noncomputable section
namespace RvB
variable {k r : ℕ}
section what₂
variable {c : Fin r → ℂ} {g : Q.Mx k r}
end what₂
section dets
def Arow (c : Fin r → ℂ) (J : Fin (r + k) → Fin (2 * r + k + 1)) (t : Fin (k + 1)) :
    Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  Matrix.of fun p q =>
    if h : p.val < r then (if q = eI k r ⟨p.val, h⟩ then c ⟨p.val, h⟩ else 0)
    else if h2 : p.val = r then (if q = wI k r t then 1 else 0)
    else if q = J ⟨p.val - r - 1, by have := p.isLt; omega⟩ then 1 else 0
end dets
section dets2
end dets2
section dets3
end dets3
section cell
variable {c : Fin r → ℂ} {g : Q.Mx k r}
end cell
end RvB
end
end Formalism.FourierDecayAlt.P.CutMP


