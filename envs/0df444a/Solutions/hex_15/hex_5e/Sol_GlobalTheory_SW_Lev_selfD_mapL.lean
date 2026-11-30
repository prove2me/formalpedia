-- Prove2me | solution 1 for GlobalTheory.SW.Lev.selfD_mapL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:09:46.888743+00:00
-- url     : https://prove2.me/submissions/2cf4c7f4-8d16-4e0c-add3-f42a5021a715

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
theorem _root_.solution {γ : GL (Fin r) E} (h : IsUn X γ) {L : Lt E r} (hL : SelfD X L) :
    SelfD X (mapL γ L)  := by
  obtain ⟨hfg, hdual⟩ := hL
  have hinv : IsUn X γ⁻¹ := by
    intro x y
    have := h (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ x) (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact this.symm
  have swap : ∀ u v : Fin r → E, EF X (lin γ⁻¹ u) v = EF X u (lin γ v) := by
    intro u v
    have e : ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have k := hinv u ((γ : Matrix (Fin r) (Fin r) E) *ᵥ v)
    rw [e] at k
    rw [EF_def, EF_def]
    exact congrArg (fun z => Algebra.trace ℚ E (-(X.κ0 / 2) * z)) k
  have mm : ∀ w : Fin r → E, w ∈ mapL γ L ↔ lin γ⁻¹ w ∈ L := by
    intro w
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
      show lin γ⁻¹ (lin γ u) ∈ L
      rw [this]; exact hu
    · intro hw
      exact ⟨lin γ⁻¹ w, hw, h1⟩
  refine ⟨hfg.map _, fun x => ?_⟩
  rw [mm, hdual]
  constructor
  · intro hx y hy
    obtain ⟨k, hk⟩ := hx _ ((mm y).1 hy)
    refine ⟨k, ?_⟩
    rw [swap] at hk
    have e : lin γ (lin γ⁻¹ y) = y := by
      show (γ : Matrix (Fin r) (Fin r) E) *ᵥ (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    rwa [e] at hk
  · intro hx y hy
    have hy' : lin γ y ∈ mapL γ L := by
      unfold mapL
      exact Submodule.mem_map_of_mem hy
    obtain ⟨k, hk⟩ := hx _ hy'
    refine ⟨k, ?_⟩
    rw [swap]
    exact hk

