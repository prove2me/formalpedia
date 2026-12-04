-- Prove2me | Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
-- name    : GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:28:42.33678+00:00
-- url     : https://prove2.me/theorems/b127c4fa-ff64-56a1-b2db-f533ac4af198
-- title:
--   Eigen QExpansion
-- statement:
--   Definitions and structural lemmas for Eigen QExpansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (p : ℕ) [NeZero p]
local notation "𝕢₁" => Function.Periodic.qParam 1
def heckeCoeff (N p : ℕ) (k : ℤ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  a (n * p) + if p ∣ N then 0 else if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0
variable [Fact p.Prime]
end GL2Classical
end
end GroundTheory.Automorphic


