-- Prove2me | solution 1 for GlobalTheory.DenseGlue.gm_mul_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:23:51.500265+00:00
-- url     : https://prove2.me/submissions/40f5ac51-65b9-450e-959f-bd1162d6732e

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleIsoNormalisedAlongSectionRetract
import Definitions.hex_d2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDvrOfCover
import Theorems.hex_e2.hex_35.Thm_GlobalTheory_DenseGlue_unit_eq_of_dense
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace Opposite GlobalTheory.GenericExtend GlobalTheory.PicGlue
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.DenseGlue
namespace GlobalTheory.DenseGlue
theorem _root_.solution {X P : Scheme.{0}} [IsLocallyNoetherian X] [IsReduced X] (U : X.Opens)
    [IsDominant U.ι] (p : P ⟶ X) [Flat p] {O₁ O₂ O₃ O₄ : P.Opens} (s₁ : Γ(P, O₁)ˣ) (s₂ : Γ(P, O₂)ˣ)
    (s₃ : Γ(P, O₃)ˣ) (s₄ : Γ(P, O₄)ˣ)
    (h : ∀ x ∈ p ⁻¹ᵁ U, x ∈ O₁ → x ∈ O₂ → x ∈ O₃ → x ∈ O₄ →
      gm (𝟙 P) x _ s₁ * gm (𝟙 P) x _ s₂ = gm (𝟙 P) x _ s₃ * gm (𝟙 P) x _ s₄)
    (x : P) (h₁ : x ∈ O₁) (h₂ : x ∈ O₂) (h₃ : x ∈ O₃) (h₄ : x ∈ O₄) :
    gm (𝟙 P) x _ s₁ * gm (𝟙 P) x _ s₂ = gm (𝟙 P) x _ s₃ * gm (𝟙 P) x _ s₄ := by
  let O := (O₁ ⊓ O₂) ⊓ (O₃ ⊓ O₄)
  have l₁ : O ≤ O₁ := inf_le_left.trans inf_le_left
  have l₂ : O ≤ O₂ := inf_le_left.trans inf_le_right
  have l₃ : O ≤ O₃ := inf_le_right.trans inf_le_left
  have l₄ : O ≤ O₄ := inf_le_right.trans inf_le_right
  have key : res l₁ s₁ * res l₂ s₂ = res l₃ s₃ * res l₄ s₄ := unit_eq_of_dense U p fun z hz hU ↦ by
    rw [map_mul, map_mul, gm_res _ z l₁ hz, gm_res _ z l₂ hz, gm_res _ z l₃ hz, gm_res _ z l₄ hz]
    exact h z hU (l₁ hz) (l₂ hz) (l₃ hz) (l₄ hz)
  have hx : x ∈ O := ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  have := congrArg (gm (𝟙 P) x O) key
  rwa [map_mul, map_mul, gm_res _ x l₁ hx, gm_res _ x l₂ hx, gm_res _ x l₃ hx, gm_res _ x l₄ hx] at this
end GlobalTheory.DenseGlue
