-- Prove2me | Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T13:35:36.137357+00:00
-- url     : https://prove2.me/theorems/f7a75e5e-d76a-540a-826e-4d85d10f0946
-- title:
--   GJGlobal Defs
-- statement:
--   Definitions and structural lemmas for GJGlobal Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalDefs.lean

import Mathlib
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField ComplexConjugate
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open Reduction RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def ratMat (ξ : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) 𝔸[K] :=
  ξ.map (algebraMap K 𝔸[K])
variable (μ : Measure (normOneGL K n))
def matrixCoeff (φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ) (g : AdelicGLn.AdelicGL K n) : ℂ :=
  ∫ x in fundamentalDomain (rationalGLOne K n), φ₁ ((x : AdelicGLn.AdelicGL K n) * g) *
    conj (φ₂ (x : AdelicGLn.AdelicGL K n)) ∂μ
def detPow (g : AdelicGLn.AdelicGL K n) (s : ℂ) : ℂ :=
  ((detModule K n g : ℝ) : ℂ) ^ s
def zetaIntegrand (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ) (f : AdelicGLn.AdelicGL K n → ℂ) (s : ℂ)
    (g : AdelicGLn.AdelicGL K n) : ℂ :=
  Φ (g : Matrix (Fin n) (Fin n) 𝔸[K]) * f g * detPow g (s + ((n : ℂ) - 1) / 2)
def globalZeta (ν : Measure (AdelicGLn.AdelicGL K n)) (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ)
    (f : AdelicGLn.AdelicGL K n → ℂ) (s : ℂ) : ℂ :=
  ∫ g, zetaIntegrand Φ f s g ∂ν
def thetaPairing (φ₁ φ₂ Ξ : AdelicGLn.AdelicGL K n → ℂ) (t : {r : ℝ // 0 < r}) : ℂ :=
  ∫ x in fundamentalDomain (rationalGLOne K n), ∫ y in fundamentalDomain (rationalGLOne K n),
    conj (φ₂ (x : AdelicGLn.AdelicGL K n)) * φ₁ (y : AdelicGLn.AdelicGL K n) *
      ∑' γ : GL (Fin n) K, Ξ (centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
        AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n)) ∂μ ∂μ
end GJGlobal
end
end GroundTheory.Automorphic


