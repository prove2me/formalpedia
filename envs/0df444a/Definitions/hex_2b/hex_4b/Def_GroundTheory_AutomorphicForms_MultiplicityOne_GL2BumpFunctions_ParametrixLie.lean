-- Prove2me | Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:29:20.96409+00:00
-- url     : https://prove2.me/theorems/2b4bbde4-5ead-4e46-aa37-8a1760b525bd
-- title:
--   Parametrix Lie
-- statement:
--   Definitions and structural lemmas for Parametrix Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/GL2BumpFunctions/ParametrixLie.lean

import Mathlib
import Definitions.hex_18.hex_fd.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_Parametrix
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_d2.hex_be.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaarCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
def listOp : List 𝔤 → E → E
  | [], v => v
  | X :: L, v => h.derivOp π X (listOp L v)
variable [CompleteSpace E] (χ : ContDiffBump (0 : ℝ))
def parWord : {d : ℕ} → (Fin d → 𝔤) → (Fin d → Fin 3) → List 𝔤
  | 0, _, _ => []
  | _ + 1, b, α => parWord (Fin.tail b) (Fin.tail α) ++ List.replicate (α 0) (b 0)
def parKernel {d : ℕ} (α : Fin d → Fin 3) (t : Fin d → ℝ) : ℝ :=
  ∏ i, Parametrix.kernel χ (α i) (t i)
end IsExpLieAlgebra
end
end GroundTheory.Automorphic


