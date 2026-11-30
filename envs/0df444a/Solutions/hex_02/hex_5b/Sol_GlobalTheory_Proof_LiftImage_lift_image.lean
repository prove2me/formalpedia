-- Prove2me | solution 1 for GlobalTheory.Proof.LiftImage.lift_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:31:18.587336+00:00
-- url     : https://prove2.me/submissions/4f80b87b-54a1-475a-8d59-48341943e0b3

import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_6e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftImageEulerEInvariantsQuotient
import Theorems.hex_66.hex_f2.Thm_GlobalTheory_BK_BKHom_onPol_Lc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.LiftImage
namespace GlobalTheory.Proof.LiftImage
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (κ : Type) [Fintype κ] [DecidableEq κ] (η H : ℕ) (D₀ : BKDat O K l e a ι η H) (D₁ : BKDat O K l e a κ η H) (F : BKHom D₀ D₁) (U : Finset ℤ), GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction.Image D₁ U → ∀ ω : D₁.Pol, (∃ w ∈ D₁.Zl, D₁.Lc w = ω) → ∀ c : ℕ, (∃ w₀ ∈ D₀.Zl, F.onPol w₀ = (l : K) ^ c • ω) → ∃ w ∈ D₀.Zl, F.onPol (D₀.Lc w) = ω := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ κ _ _ η H D₀ D₁ F U hIm ω hω c hc
  obtain ⟨w₁, hw₁, hw₁ω⟩ := hω
  obtain ⟨w₀, hw₀, hw₀ω⟩ := hc
  let W : Submodule K D₁.Zl := (D₀.Zl.map F.onPol).comap D₁.Zl.subtype
  have hW : W ≤ W.comap D₁.LcZ := by
    rintro z ⟨x, hx, hxz⟩
    refine ⟨D₀.Lc x, D₀.Lc_mem_Zl hx, ?_⟩
    rw [BKHom.onPol_Lc, hxz]
    rfl
  have hωZ : ω ∈ D₁.Zl := hw₁ω ▸ D₁.Lc_mem_Zl hw₁
  have hl : ((l : K) ^ c) ≠ 0 := pow_ne_zero _ (l_ne_zero (K := K) l)
  have hrange : (⟨ω, hωZ⟩ : D₁.Zl) ∈ LinearMap.range D₁.LcZ := ⟨⟨w₁, hw₁⟩, Subtype.ext hw₁ω⟩
  have hmemW : (⟨ω, hωZ⟩ : D₁.Zl) ∈ W := by
    refine ⟨((l : K) ^ c)⁻¹ • w₀, D₀.Zl.smul_mem _ hw₀, ?_⟩
    rw [map_smul, hw₀ω, smul_smul, inv_mul_cancel₀ hl, one_smul]
    rfl
  have hmap := hIm.2 W hW
  have h2 : (⟨ω, hωZ⟩ : D₁.Zl) ∈ W.map D₁.LcZ := hmap ▸ ⟨hrange, hmemW⟩
  obtain ⟨z, ⟨x, hx, hxz⟩, hzω⟩ := h2
  refine ⟨x, hx, ?_⟩
  rw [BKHom.onPol_Lc, hxz]
  exact congrArg Subtype.val hzω
end GlobalTheory.Proof.LiftImage
