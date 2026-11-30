-- Prove2me | Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- name    : GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:56.618624+00:00
-- url     : https://prove2.me/theorems/4ef23d72-c632-576f-8cd7-06a466e72f10
-- title:
--   Reduction Local Volume GL
-- statement:
--   Definitions and structural lemmas for Reduction Local Volume GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable (m) in

def expPosDiag : (Fin (m + 1) → ℝ) ≃ₜ PosDiag (Fin (m + 1)) where
  toFun x := ⟨fun i => Real.exp (x i), fun i => Real.exp_pos _⟩
  invFun a := fun i => Real.log (a.1 i)
  left_inv x := by funext i; simp
  right_inv a := by apply Subtype.ext; funext i; simp [Real.exp_log (a.2 i)]
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun i => Real.continuous_exp.comp (continuous_apply i)) _
  continuous_invFun := continuous_pi fun i =>
    Real.continuousOn_log.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
      fun a => (a.2 i).ne'
variable (𝕜 m) in

def expDiag : (Fin (m + 1) → ℝ) ≃ₜ diagPosSubgroup (Fin (m + 1)) 𝕜 :=
  (expPosDiag m).trans diagPosHomeomorph
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
section Coordinates
variable {n : ℕ}
def unipotentPart (b : Matrix (Fin n) (Fin n) 𝕜) : StrictUpperIndex (Fin n) → 𝕜 :=
  fun p => b p.1.1 p.1.2 / b p.1.2 p.1.2
def phaseUnitary (τ : Fin n → 𝕜) (hτ : ∀ i, τ i ≠ 0) : unitaryGroup (Fin n) 𝕜 :=
  ⟨diagonal fun i => τ i / (‖τ i‖ : 𝕜), by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have h0 : (‖τ i‖ : 𝕜) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (hτ i)).ne'
    simp only [Pi.star_apply, star_div₀, RCLike.star_def, RCLike.conj_ofReal]
    rw [div_mul_div_comm, RCLike.conj_mul, div_eq_one_iff_eq (mul_ne_zero h0 h0)]
    ring⟩
variable [MeasurableSpace (GL (Fin n) 𝕜)] [BorelSpace (GL (Fin n) 𝕜)]
end Coordinates
section Main
variable {m : ℕ}
def chamberGL (t : ℝ) : Set (GL (Fin (m + 1)) 𝕜) :=
  (fun r => diagPosOf r) '' {r : PosDiag (Fin (m + 1)) | ∀ l : Fin m, t * r.1 l.succ ≤ r.1 l.castSucc}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
def siegelGL (ω : Set (GL (Fin (m + 1)) 𝕜)) (t c₁ c₂ : ℝ) : Set (GL (Fin (m + 1)) 𝕜) :=
  {g | c₁ ≤ ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).det‖ ∧
    ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).det‖ ≤ c₂ ∧
    ∃ b ∈ ω, ∃ r : PosDiag (Fin (m + 1)), (∀ l : Fin m, t * r.1 l.succ ≤ r.1 l.castSucc) ∧
      ∃ k : unitaryGroup (Fin (m + 1)) 𝕜, g = b * diagPosOf r * Unitary.toUnits k}
end Main
end Reduction
end
end GroundTheory.Automorphic


