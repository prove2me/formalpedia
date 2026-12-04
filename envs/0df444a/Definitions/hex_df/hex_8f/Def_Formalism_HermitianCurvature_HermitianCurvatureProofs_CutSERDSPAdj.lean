-- Prove2me | Definitions.hex_df.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPAdj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:02:59.899364+00:00
-- url     : https://prove2.me/theorems/df8fce93-2639-55c9-9683-7a99085d61a2
-- title:
--   Cut SERDSPAdj
-- statement:
--   Definitions and structural lemmas for Cut SERDSPAdj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPAdj.lean

import Definitions.hex_15.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSCoordAdj
import Definitions.hex_b7.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSIpInt
import Definitions.hex_f1.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CsliceContDiffAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Split
def paWt (n : ℕ) (c : Fin n → ℂ) : ℝ := ∏ j, (‖c j‖ ^ 2)⁻¹
def paTh {β : Type*} {n : ℕ} (l : Fin (n + 1)) (p : (Fin n → ℂ) × (ℂ × β)) : (Fin (n + 1) → ℂ) × β :=
  (Fin.insertNth l p.2.1 p.1, p.2.2)
end Split
section Core
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
def paHs (U V : RadSp k r z z' π π') (q : (Fin r → ℂ) × Mt k r) : ℂ :=
  B.hsInner ((U : Fn k r (Wq →L[ℂ] Wp)) q.1 (Matrix.of q.2)) ((V : Fn k r (Wq →L[ℂ] Wp)) q.1 (Matrix.of q.2))
end Core
section Adj
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
end Adj
end Formalism.FourierDecayAlt.P.CutSE


