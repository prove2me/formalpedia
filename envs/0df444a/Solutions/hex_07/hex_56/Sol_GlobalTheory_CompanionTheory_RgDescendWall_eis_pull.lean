-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.eis_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:20:19.395784+00:00
-- url     : https://prove2.me/submissions/9f7aa395-e312-40d0-aecb-46051c7aac19

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_03.hex_31.Thm_GlobalTheory_CompanionTheory_RgDescendWall_cos_exists
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
variable {Γ K P : Subgroup G} {Γ₁ K₁ : Subgroup G₁} {j : G₁ →* G} {c : G → ℂ}
theorem solution (hΓ : Γ₁.map j = Γ) (hpar : IsPar Γ K P c) {ρ : K →* (W →L[ℂ] W)}
    (law : Law K P c ρ) {ρ₁ : K₁ →* (W →L[ℂ] W)} {w : W} (hw : w ∈ secSp K P c ρ)
    (hsec : ∀ x, sec K₁ (P.comap j) (c ∘ j) ρ₁ x w = sec K P c ρ (j x) w) {Λ : G → ℂ} {Λ₁ : G₁ → ℂ}
    (hΛ₁ : ∀ x, Λ₁ x = Λ (j x)) (hinv : ∀ γ ∈ Γ, γ ∈ P → ∀ x, Λ (γ * x) = Λ x) (x : G₁) :
    eis Γ₁ K₁ (P.comap j) (c ∘ j) ρ₁ Λ₁ x w = eis Γ K P c ρ Λ (j x) w := by
  obtain ⟨φ, hφ⟩ := cos_exists (P := P) hΓ
  unfold eis
  rw [← φ.tsum_eq]
  refine tsum_congr fun q => ?_
  obtain ⟨γ, hγ, hγP, h⟩ := hφ q
  rw [hΛ₁, hsec, map_mul, h, mul_assoc, hinv γ hγ hγP, sec_left hpar law hw hγ hγP]
