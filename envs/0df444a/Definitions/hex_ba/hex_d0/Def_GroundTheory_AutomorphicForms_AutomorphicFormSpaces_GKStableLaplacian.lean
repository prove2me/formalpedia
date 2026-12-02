-- Prove2me | Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
-- name    : GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:36:37.254158+00:00
-- url     : https://prove2.me/theorems/bad0fb87-5ada-5b6f-8fd2-37a321435866
-- title:
--   GKStable Laplacian
-- statement:
--   Definitions and structural lemmas for GKStable Laplacian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (K n) in

def laplacianU {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (isExpLieAlgebra K n).lieSubalgebra) :
    UEnv K n :=
  ∑ i, UniversalEnvelopingAlgebra.ι ℝ (b i) * UniversalEnvelopingAlgebra.ι ℝ (b i)
variable (φ : archSmooth K n)
def archKSpan : Submodule ℂ (archSmooth K n) :=
  Submodule.span ℂ (range fun k : archCompact K n => rtInf (k : archGroup K n) φ)
def zkArchSpan : Submodule ℂ (archSmooth K n) :=
  Submodule.span ℂ {v | ∃ z ∈ (isExpLieAlgebra K n).centerU, ∃ ψ ∈ archKSpan φ, v = uAction z ψ}
end AutomorphicForm
end
end GroundTheory.Automorphic


