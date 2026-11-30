-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.ratio_reg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:04.972564+00:00
-- url     : https://prove2.me/submissions/1c5af39b-e76b-48db-821f-bca28b54d144

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_60.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_exists_extend
import Theorems.hex_e6.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_segre_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {i : Ω →+* Ω'} {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution {X' : Scheme.{0}} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} (hv : AI.I1.IsBlockMap κ v)
    (hy : ∀ q, y' (v q) = i (y q)) {p' : Cpt ξ'} {c' : ∀ k', J' k'}
    (hc : InChart ξ' (fun c'' : ∀ k', J' k' => ∏ k', y' ⟨k', c'' k'⟩) c' p') {d : ∀ k, J k}
    (hd : ∀ k, v ⟨k, d k⟩ = ⟨κ k, c' (κ k)⟩) :
    (∏ k, y ⟨k, d k⟩) ≠ 0 ∧ ∀ d' : ∀ k, J k, i ((∏ k, y ⟨k, d' k⟩) / ∏ k, y ⟨k, d k⟩) ∈ regAt ξ' p' := by
  classical
  have hval : ∀ (c : ∀ k', J' k') (e : ∀ k, J k), (∀ k, (⟨κ k, c (κ k)⟩ : Σ k', J' k') = v ⟨k, e k⟩) →
      ∏ k, y' ⟨κ k, c (κ k)⟩ = i (∏ k, y ⟨k, e k⟩) := by
    intro c e h
    rw [map_prod]
    exact Finset.prod_congr rfl fun k _ => by rw [h k, hy]
  have h0 : (∏ k', y' ⟨k', c' k'⟩) ≠ 0 := hc.1
  have hdv := hval c' d fun k => (hd k).symm
  rw [segre_split c' hv.1, hdv] at h0
  have hA := left_ne_zero_of_mul h0
  have hB := right_ne_zero_of_mul h0
  refine ⟨fun h => hA (by rw [h, map_zero]), fun d' => ?_⟩
  obtain ⟨c'', h1, h2⟩ := exists_extend hv c' d'
  have hr := hc.2 c''
  have e1 := segre_split (y' := y') c'' hv.1
  have e2 := segre_split (y' := y') c' hv.1
  have e3 : ∏ k' ∈ (Finset.univ.image κ)ᶜ, y' ⟨k', c'' k'⟩ = ∏ k' ∈ (Finset.univ.image κ)ᶜ, y' ⟨k', c' k'⟩ := by
    refine Finset.prod_congr rfl fun k' hk => ?_
    rw [h2 k' fun ⟨k, hk'⟩ => by simp [← hk'] at hk]
  simp only [] at hr
  rw [e1, e2, e3, hval c'' d' h1, hdv, mul_div_mul_right _ _ hB, ← map_div₀] at hr
  exact hr
end GlobalTheory.CompanionTheory.Ar.FlagPull
