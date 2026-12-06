-- Prove2me | Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
-- name    : Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:35.231996+00:00
-- url     : https://prove2.me/theorems/59767e46-87be-53ba-96f0-af298d5f8484
-- title:
--   ULie Defs
-- statement:
--   Definitions and structural lemmas for ULie Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ULieDefs.lean

import Mathlib
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Theorems.hex_94.hex_68.Thm_GlobalTheory_EisCont_CentreFinite_isSm_mul_right
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_15.hex_e6.Thm_GlobalTheory_UAut_isSm_add
import Theorems.hex_35.hex_6f.Thm_GlobalTheory_UAut_isSm_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.Orb (archMat)
namespace GlobalTheory.ULie
def IsLieHom {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) : Prop :=
  ∀ M N, ρ (M * N - N * M) = ρ M * ρ N - ρ N * ρ M
def unitAt {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) (c : GL (Fin n) ℂ)
    (p q : Fin n) : A := ρ (c.1 * Matrix.single p q 1 * (c⁻¹).1)
def Before {r : ℕ} (S : Finset (Fin r)) (n : ℕ) (p q : Fin n) : Prop :=
  ∃ k ∈ S, (p.val ≤ k.val ∧ k.val < q.val) ∨ (p.val + k.val + 1 < n ∧ n ≤ q.val + k.val + 1)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def SmU : Submodule ℂ (GAd σ J → ℂ) where
  carrier := {f | IsSm σ J f}
  add_mem' := isSm_add
  zero_mem' := fun _ _ _ _ => contDiff_const
  smul_mem' := fun c _ h => isSm_smul c h
def IsLineOf {w : InfinitePlace F} (τ : EmbOver E w) (Z : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ → GAd σ J) : Prop :=
  ∀ t : ℝ, ∃ y : GArch σ J w, γ t = embArch σ J w y ∧ archMat σ J τ y = NormedSpace.exp (t • Z)
structure IsRho {w : InfinitePlace F} (τ : EmbOver E w) (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (SmU σ J)) :
    Prop where
  lie : IsLieHom ρ
  line : ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ → GAd σ J), Zᴴ * J.map τ.1 + J.map τ.1 * Z = 0 → IsLineOf σ J τ Z γ →
    ∀ f : SmU σ J, (ρ Z f).1 = lineDer γ f.1
variable {σ} in

def rtU (h : IsCMExt F E σ) (a : GAd σ J) : Module.End ℂ (SmU σ J) where
  toFun f := ⟨fun x => f.1 (x * a), GlobalTheory.EisCont.CentreFinite.isSm_mul_right h f.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
variable {σ J} {w : InfinitePlace F}
end GlobalTheory.ULie
end


