-- Prove2me | Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
-- name    : Formalism_LocalToGlobal_HermitianForms_TiedBrRep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:17:58.677148+00:00
-- url     : https://prove2.me/theorems/76d94a74-9c2d-5df2-a812-6eea56762927
-- title:
--   Tied Br Rep
-- statement:
--   Definitions and structural lemmas for Tied Br Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrRep.lean

import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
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
open Formalism.BasicNotions MvPolynomial
section Row
variable {ι : Type} [Fintype ι] {n : ℕ}
def blkRow (K : ι → Matrix (Fin n) (Fin n) ℂ) : MvPolynomial (ι × Fin n × Fin n) ℂ →ₐ[ℂ] MvPolynomial (ι × Fin n × Fin n) ℂ :=
  aeval fun v => ∑ c : Fin n, C (K v.1 v.2.1 c) * X (v.1, c, v.2.2)
end Row
variable {D : D7} {u : D.what₂.Word}
end Formalism.L2.Forms


