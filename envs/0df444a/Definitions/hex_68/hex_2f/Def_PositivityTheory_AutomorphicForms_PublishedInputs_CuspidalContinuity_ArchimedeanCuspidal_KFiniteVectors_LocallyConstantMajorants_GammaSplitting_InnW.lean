-- Prove2me | Definitions.hex_68.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_InnW
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_InnW
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:28.42248+00:00
-- url     : https://prove2.me/theorems/682f901a-d384-55f9-8e79-0ab53d7a4ac5
-- title:
--   Inn W
-- statement:
--   Definitions and structural lemmas for Inn W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/LocallyConstantMajorants/GammaSplitting/InnW.lean

import Definitions.hex_cd.hex_e8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_StSmooth
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
namespace Ad3.K.LC.C
def z1 (f : ℂ → ℂ) (n : ℤ) (s : ℂ) : ℂ := ∫ a : ℂˣ, f a * chC n s a ∂mulC
def fC (f : ℂ → ℂ) (w : ℂ) : ℂ := ∫ z, f z * psiC (z * w) ∂volC
def W2 (k : ℕ) (f : (Fin 2 → ℂ) → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ph (2 * (k : ℤ) - 2) g.det * ((‖g.det‖ : ℝ) : ℂ) *
    ∫ t : ℂ, ph (4 * (k : ℤ) - 4) t * ∫ y : ℂ, f (Matrix.vecMul ![t, t * y] g) * psiC (-y)
def d2 (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, 0; 0, 1]
def w2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def z2 (k : ℕ) (n : ℤ) (s : ℂ) (f : (Fin 2 → ℂ) → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∫ a : ℂˣ, W2 k f (d2 a * g) * chC n (s - 1 / 2) a ∂mulC
def z2' (k : ℕ) (n : ℤ) (s : ℂ) (f : (Fin 2 → ℂ) → ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∫ a : ℂˣ, W2 k f (d2 a * w2 * g) * chC (-n) (1 / 2 - s) a ∂mulC
def g2 (k : ℕ) (n : ℤ) (s : ℂ) : ℂ := gC (n + 2 * (k - 1 : ℕ)) s * gC (n - 2 * (k - 1 : ℕ)) s
def sl (Ψ : Sw) (X : M23) : (Fin 2 → ℂ) → ℂ := fun q => Ψ (X, q)
def Wt (k : ℕ) (Ψ : Sw) (X : M23) (h : M22) : ℂ :=
  ((‖(Matrix.of h).det‖⁻¹ : ℝ) : ℂ) * W2 k (sl Ψ X) (Matrix.of h)⁻¹
def innW (k : ℕ) (Ψ : Sw) (g : GL (Fin 3) ℂ) (h : M22) (β : ℂ) : ℂ :=
  ∫ x : Fin 2 → ℂ, Wt k Ψ (Matrix.of.symm (Matrix.of h * blk x * (g : Matrix (Fin 3) (Fin 3) ℂ))) h * psiC (-(β * x 1))
end Ad3.K.LC.C


