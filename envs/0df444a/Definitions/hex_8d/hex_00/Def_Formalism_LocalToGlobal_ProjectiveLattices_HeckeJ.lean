-- Prove2me | Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:54.567567+00:00
-- url     : https://prove2.me/theorems/8d00de77-b879-5d3d-abe8-e4e4ffbf8909
-- title:
--   Hecke J
-- statement:
--   Definitions and structural lemmas for Hecke J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/HeckeJ.lean

import Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
namespace HeckeJ
open scoped TensorProduct
section Gen
variable {L : Type*} [Field L] (σ₀ : L →+* ℂ) {WL : Type*} [AddCommGroup WL] [Module L WL]
  {H F : Type*} [AddCommGroup H] [Module ℂ H] [AddCommGroup F] [Module ℂ F]
  (j : WL →ₛₗ[σ₀] H) (em : H →ₗ[ℂ] F) (TF : F →ₗ[ℂ] F) (c : ℂ)
def IsHkJ (T : WL →ₗ[L] WL) : Prop := ∀ x, em (j (T x)) = c • TF (em (j x))
open Classical in

def hLj : WL →ₗ[L] WL := if h : ∃! T, IsHkJ σ₀ j em TF c T then h.choose else 0
variable {σ₀ j em TF c}
variable (σ₀ j em TF c)
def HkJRow {Ks : Type*} [Field Ks] [Module Ks WL] (WK : Submodule Ks WL) : Prop :=
  ∃ T : WL →ₗ[L] WL, IsHkJ σ₀ j em TF c T ∧ ∀ x ∈ WK, T x ∈ WK
variable {σ₀ j em TF c}
end Gen
section Inj
variable {K L : Type} [Field K] [Field L] [Algebra K L] {M : Type} [AddCommGroup M] [Module K M]
  {W : Type} [AddCommGroup W] [Module ℂ W]
def JIndep (σ : L →+* ℂ) (jK : M →ₛₗ[σ.comp (algebraMap K L)] W) : Prop :=
  ∀ (n : ℕ) (b : Fin n → M), LinearIndependent K b → LinearIndependent ℂ fun i => jK (b i)
end Inj
end HeckeJ
end Formalism.L2.Pj


