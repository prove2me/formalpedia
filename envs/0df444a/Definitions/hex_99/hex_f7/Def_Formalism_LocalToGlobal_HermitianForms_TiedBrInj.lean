-- Prove2me | Definitions.hex_99.hex_f7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrInj
-- name    : Formalism_LocalToGlobal_HermitianForms_TiedBrInj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T13:50:15.756184+00:00
-- url     : https://prove2.me/theorems/99f7f07d-fa5b-5273-b800-fa44f872f60c
-- title:
--   Tied Br Inj
-- statement:
--   Definitions and structural lemmas for Tied Br Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrInj.lean

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Forms
open MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}
def detAll (ι : Type) [Fintype ι] (n : ℕ) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  ∏ τ, rename (fun ab : Fin n × Fin n => (τ, ab)) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det
end Formalism.L2.Forms


