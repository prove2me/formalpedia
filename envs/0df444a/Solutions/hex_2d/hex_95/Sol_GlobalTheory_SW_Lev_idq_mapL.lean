-- Prove2me | solution 1 for GlobalTheory.SW.Lev.idq_mapL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:08:14.939114+00:00
-- url     : https://prove2.me/submissions/425372aa-7627-4172-8c95-33542024d11e

import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.SW GlobalTheory.SW.Lev Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
theorem _root_.solution (𝔞 𝔟 : Ideal (𝓞 E)) (γ : GL (Fin r) E) (L : Lt E r) :
    idq 𝔞 𝔟 (mapL γ L) = mapL γ (idq 𝔞 𝔟 L)  := by
  ext v
  have mm : ∀ (M : Lt E r) (w : Fin r → E), w ∈ mapL γ M ↔ lin γ⁻¹ w ∈ M := fun M w => by
    unfold mapL
    rw [Submodule.mem_map]
    have h1 : lin γ (lin γ⁻¹ w) = w := by
      show (γ : Matrix (Fin r) (Fin r) E) *ᵥ (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ w) = w
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : lin γ⁻¹ (lin γ u) = u := by
        show (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) *ᵥ ((γ : Matrix (Fin r) (Fin r) E) *ᵥ u) = u
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      show lin γ⁻¹ (lin γ u) ∈ M
      rw [this]; exact hu
    · intro h
      exact ⟨lin γ⁻¹ w, h, h1⟩
  have sm : ∀ w : Fin r → E, w ∈ 𝔞 • mapL γ L ↔ lin γ⁻¹ w ∈ 𝔞 • L := by
    intro w
    have e : 𝔞 • mapL γ L = mapL γ (𝔞 • L) := by
      unfold mapL; rw [Submodule.map_smul'']
    rw [e, mm]
  rw [mm]
  show (∀ b ∈ 𝔟, b • v ∈ 𝔞 • mapL γ L) ↔ (∀ b ∈ 𝔟, b • lin γ⁻¹ v ∈ 𝔞 • L)
  refine forall₂_congr (fun b _ => ?_)
  rw [sm, map_smul]

