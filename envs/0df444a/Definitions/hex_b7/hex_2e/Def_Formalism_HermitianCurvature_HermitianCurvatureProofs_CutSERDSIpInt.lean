-- Prove2me | Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:41:57.651674+00:00
-- url     : https://prove2.me/theorems/b72e5a75-42a0-5743-8463-545f359eb2a5
-- title:
--   Cut SERDSIp Int
-- statement:
--   Definitions and structural lemmas for Cut SERDSIp Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSIpInt.lean

import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_16.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableOfContinuousOnZero
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section IpInt
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
instance rds_dxc_sFinite (r : ℕ) : SFinite (dxc r) := by unfold dxc; infer_instance
def ipF (Φ Ψ : RadSp k r z z' π π') (p : (Fin r → ℂ) × Mt k r) : ℂ :=
  inner ℂ (B.hsVec ((Φ : Fn k r (Wq →L[ℂ] Wp)) p.1 (Matrix.of p.2)))
    (B.hsVec ((Ψ : Fn k r (Wq →L[ℂ] Wp)) p.1 (Matrix.of p.2)))
def DomRt (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) : Set ((Fin r → ℂ) × Mt k r) :=
  {p | ((p.1, Matrix.of p.2) : (Fin r → ℂ) × Mx k r) ∈ DomR k r z z'}
end IpInt
end Formalism.FourierDecayAlt.P.CutSE


