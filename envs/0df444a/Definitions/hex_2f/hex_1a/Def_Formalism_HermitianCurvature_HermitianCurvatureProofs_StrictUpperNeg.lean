-- Prove2me | Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T19:21:05.908528+00:00
-- url     : https://prove2.me/theorems/2f1a6991-f518-4efb-aacd-8328ea919d3a
-- title:
--   Strict Upper Neg
-- statement:
--   Definitions and structural lemmas for Strict Upper Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StrictUpperNeg.lean

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
section utinv
open Formalism.FourierDecayAlt.P.Dx2.SplitM
def eQ (j : ℕ) : ((G.UT j → ℂ) × (Fin j → ℂ)) ≃ᵐ (G.UT (j + 1) → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : G.UT j ⊕ Fin j => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : G.UT (j + 1) => ℂ) eL)
def utInv (m : ℕ) (u : G.UT m → ℂ) : G.UT m → ℂ := StabilizerDisintegration.utc (G.upper u)⁻¹
end utinv
section rad
variable {k j ρ : ℕ}
end rad
section split
variable {k : ℕ}
def psiF (k j : ℕ) (p : U.RC k j 0 × (G.UT j → ℂ)) : Mt k (j + 0) := Matrix.of.symm (U.Rn k j 0 p.1 * U.muP k j 0 (G.upper p.2))
def psiR (k j : ℕ) (p : U.RC k j 0 × (G.UT j → ℂ)) : Mt k (j + 0) := Matrix.of.symm (U.muP k j 0 (G.upper p.2) * U.Rn k j 0 p.1)
end split
end Formalism.FourierDecayAlt.P.PBM


