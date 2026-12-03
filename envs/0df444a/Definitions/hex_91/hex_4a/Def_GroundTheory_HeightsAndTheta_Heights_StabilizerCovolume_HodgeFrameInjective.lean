-- Prove2me | Definitions.hex_91.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeFrameInjective
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_HodgeFrameInjective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:04.395271+00:00
-- url     : https://prove2.me/theorems/914af562-c852-5d09-81a5-10a1774f72e4
-- title:
--   Hodge Frame Injective
-- statement:
--   Definitions and structural lemmas for Hodge Frame Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/HodgeFrameInjective.lean

import Mathlib
import Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
import Definitions.hex_a7.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PowLeSqrtDetGram
import Definitions.hex_85.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_LinearIndependentReal
import Definitions.hex_7c.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PFirstMinPos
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
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
def embHom : (Fin D.N → Em) →+ ((Ψ × Fin D.N) → ℂ) where
  toFun v p := D.herm.emb p.1 (v p.2)
  map_zero' := by
    funext p
    simp
  map_add' v w := by
    funext p
    simp
def hodgeFrame (z : (Σ k, ι k) → ℂ) : ((Ψ × Fin D.N) → ℂ) →ₗ[ℝ] EuclideanSpace ℂ (Ψ × Fin D.N) where
  toFun y := WithLp.toLp 2 fun p =>
    (Real.sqrt (2 * ‖D.herm.emb p.1 D.herm.ξ‖) : ℂ) * ((D.per z p.1)⁻¹ *ᵥ fun a => y (p.1, a)) p.2
  map_add' y y' := by
    ext p
    simp only [PiLp.add_apply, Pi.add_apply]
    rw [show (fun a => y (p.1, a) + y' (p.1, a)) = (fun a => y (p.1, a)) + fun a => y' (p.1, a) from rfl,
      Matrix.mulVec_add, Pi.add_apply, mul_add]
  map_smul' r y := by
    ext p
    simp only [PiLp.smul_apply, Pi.smul_apply, RingHom.id_apply]
    rw [show (fun a => r • y (p.1, a)) = r • fun a => y (p.1, a) from rfl, Matrix.mulVec_smul,
      Pi.smul_apply, Complex.real_smul, Complex.real_smul]
    ring
end FullerData
end GroundTheory.Heights₂.Heights.NineStatements


