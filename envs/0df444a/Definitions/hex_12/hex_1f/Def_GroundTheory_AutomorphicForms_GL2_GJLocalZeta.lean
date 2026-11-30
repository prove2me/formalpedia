-- Prove2me | Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
-- name    : GroundTheory_AutomorphicForms_GL2_GJLocalZeta
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:18.386388+00:00
-- url     : https://prove2.me/theorems/121fa2b6-9212-5c75-b880-2c89d68b6d7e
-- title:
--   GJLocal Zeta
-- statement:
--   Definitions and structural lemmas for GJLocal Zeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLocalZeta.lean

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Automorphic
namespace GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
section RatFunc
end RatFunc
def zetaIntegral (μ : Measure (GL (Fin n) F)) (Φ : Matrix (Fin n) (Fin n) F → ℂ)
    (f : GL (Fin n) F → ℂ) (s : ℂ) : ℂ :=
  ∫ g, Φ (g : Matrix (Fin n) (Fin n) F) * f g * detPow g (s + ((n : ℂ) - 1) / 2) ∂μ
def zetaSet (π : Representation ℂ (GL (Fin n) F) V) (μ : Measure (GL (Fin n) F)) :
    Set (RatFunc ℂ) :=
  {R | ∃ (Φ : Matrix (Fin n) (Fin n) F → ℂ) (v : V) (ℓ : Module.Dual ℂ V),
    IsSchwartzBruhat Φ ∧ ℓ ∈ smoothVectors (Representation.dual π) ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re →
        zetaIntegral μ Φ (matrixCoeff π v ℓ) s = R.eval (RingHom.id ℂ) (qs F s)}
def zetaIdeal (π : Representation ℂ (GL (Fin n) F) V) (μ : Measure (GL (Fin n) F)) :
    Submodule ℂ (RatFunc ℂ) :=
  Submodule.span ℂ (zetaSet π μ)
variable {π : Representation ℂ (GL (Fin n) F) V}
variable (π) in

def LPolynomial : ℂ[X] := by
  classical
  exact if h : ∃ P : ℂ[X], P.eval 0 = 1 ∧ ∀ R : RatFunc ℂ,
      R ∈ zetaIdeal π (Measure.haar : Measure (GL (Fin n) F)) ↔
        ∃ L ∈ laurentSubalgebra, R = L / algebraMap ℂ[X] (RatFunc ℂ) P then h.choose else 1
variable (π) in

def LFunction (s : ℂ) : ℂ :=
  ((LPolynomial π).eval (qs F s))⁻¹
end GodementJacquet
end GroundTheory.Automorphic


