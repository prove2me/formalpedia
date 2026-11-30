-- Prove2me | Definitions.hex_9e.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NfRadOrder0OfRadRed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:04:40.536087+00:00
-- url     : https://prove2.me/theorems/9e724921-a6e3-41c7-bf88-3650b8cf7601
-- title:
--   Nf Rad Order0 Of Rad Red
-- statement:
--   Definitions and structural lemmas for Nf Rad Order0 Of Rad Red, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NfRadOrder0OfRadRed.lean

import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
namespace Formalism.FourierDecayAlt.P.NFRO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
section Main
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
  {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (T : Module.End ℂ (RadSp k r z z' π π')) (a b : ℂ)
def Good (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f {ζ | Tz k r z * Tz k r z' < Complex.normSq ζ} ∧
    ∀ Φ Ψ : RadSp k r z z' π π', (Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' f (Φ : Fn k r (Wq →L[ℂ] Wp)) →
      (T Ψ : Fn k r (Wq →L[ℂ] Wp)) = mulZ k r z z' f (T Φ : Fn k r (Wq →L[ℂ] Wp)) +
        mulZ k r z z' (fun ζ => a * dZ f ζ + b * dZb f ζ) (Φ : Fn k r (Wq →L[ℂ] Wp))
variable {T a b}
end Main
end Formalism.FourierDecayAlt.P.NFRO
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


