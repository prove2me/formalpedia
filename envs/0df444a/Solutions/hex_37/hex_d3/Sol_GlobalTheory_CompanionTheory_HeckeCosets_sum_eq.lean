-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:06:23.682214+00:00
-- url     : https://prove2.me/submissions/866225ef-ce33-471c-8faa-4eed3f9bc147

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_86.hex_ab.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_inj
import Theorems.hex_88.hex_84.Thm_GlobalTheory_CompanionTheory_HeckeCosets_exists_match
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_CompanionTheory_HeckeCosets_sum_cos
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.HeckeCosets
theorem _root_.solution {ϖ ϖ' : Fˣ} {B B' : Finset F} (hR : Reps ϖ B) (hR' : Reps ϖ' B')
    (f : GL (Fin 2) F → ℂ) (hf : ∀ x ∈ integralGL F 2, ∀ g, f (g * x) = f g)
    {x : GL (Fin 2) F} (hx : x ∈ integralGL F 2) (g : GL (Fin 2) F) :
    ∑ b ∈ B, f (g * x * upm ϖ b) + f (g * x * dg2 1 ϖ) =
      ∑ b ∈ B', f (g * upm ϖ' b) + f (g * dg2 1 ϖ') := by
  rw [← sum_cos ϖ B (fun h => f (g * x * h)), ← sum_cos ϖ' B' (fun h => f (g * h))]
  choose e he using fun i : Option B => exists_match hR hR' hx i
  have hinj : Function.Injective e := by
    intro i i' hii
    have h1 := he i
    have h2 := he i'
    rw [← hii] at h2
    have h3 := mul_mem (inv_mem h1) h2
    have h4 : ((cos ϖ' ((e i).map Subtype.val))⁻¹ * (x * cos ϖ (i.map Subtype.val)))⁻¹ *
        ((cos ϖ' ((e i).map Subtype.val))⁻¹ * (x * cos ϖ (i'.map Subtype.val))) =
        (cos ϖ (i.map Subtype.val))⁻¹ * cos ϖ (i'.map Subtype.val) := by group
    rw [h4] at h3
    exact cos_inj hR h3
  have hsurj : Function.Surjective e := by
    intro j
    obtain ⟨i, hi⟩ := exists_match hR' hR (inv_mem hx) j
    refine ⟨i, ?_⟩
    have h3 := mul_mem (he i) hi
    have h4 : ((cos ϖ' ((e i).map Subtype.val))⁻¹ * (x * cos ϖ (i.map Subtype.val))) *
        ((cos ϖ (i.map Subtype.val))⁻¹ * (x⁻¹ * cos ϖ' (j.map Subtype.val))) =
        (cos ϖ' ((e i).map Subtype.val))⁻¹ * cos ϖ' (j.map Subtype.val) := by group
    rw [h4] at h3
    exact cos_inj hR' h3
  refine Fintype.sum_bijective e ⟨hinj, hsurj⟩ _ _ fun i => ?_
  have h5 : g * x * cos ϖ (i.map Subtype.val) = g * cos ϖ' ((e i).map Subtype.val) *
      ((cos ϖ' ((e i).map Subtype.val))⁻¹ * (x * cos ϖ (i.map Subtype.val))) := by group
  rw [h5, hf _ (he i)]
end GlobalTheory.CompanionTheory.HeckeCosets
