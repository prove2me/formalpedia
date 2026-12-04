-- Prove2me | Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
-- name    : GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T08:36:20.826023+00:00
-- url     : https://prove2.me/theorems/93affc8a-256d-5134-84b2-0b5a182e4ce0
-- title:
--   Cusp Weights
-- statement:
--   Definitions and structural lemmas for Cusp Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/CuspWeights.lean

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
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
open scoped MatrixGroups ModularForm Manifold
namespace GroundTheory.Automorphic
noncomputable section
namespace GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
def raiseMat : Matrix (Fin 2) (Fin 2) ℂ := !![-I, 1; 1, I]
def lowerMat : Matrix (Fin 2) (Fin 2) ℂ := !![I, 1; 1, -I]
def rotMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def cuspOp (B : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (cuspForms ℚ 2) :=
  (gkModuleCusp ℚ 2).ρ (lieOfRealMat (reMat B)) + I • (gkModuleCusp ℚ 2).ρ (lieOfRealMat (imMat B))
def cuspToArch (ψ : cuspForms ℚ 2) : archSmooth ℚ 2 :=
  ⟨ψ, ψ.2.1.isSmooth.1⟩
variable {N : ℕ} [NeZero N] {k : ℤ}
abbrev kMat (x : archCompact ℚ 2) : GL (Fin 2) ℝ := archToReal (x : archGroup ℚ 2)
abbrev kMatC (x : archCompact ℚ 2) : Matrix (Fin 2) (Fin 2) ℂ := (kMat x : Matrix (Fin 2) (Fin 2) ℝ).map (↑)
abbrev kgc (w : ℂ) (hw : w ≠ 0) : Matrix (Fin 2) (Fin 2) ℂ := (kGL w hw : Matrix (Fin 2) (Fin 2) ℝ).map (↑)
abbrev epsC : Matrix (Fin 2) (Fin 2) ℂ := (toReal epsilon : Matrix (Fin 2) (Fin 2) ℝ).map (↑)
end GL2Classical
end
end GroundTheory.Automorphic


