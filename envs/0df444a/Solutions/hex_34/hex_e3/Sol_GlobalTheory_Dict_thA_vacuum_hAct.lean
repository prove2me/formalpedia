-- Prove2me | solution 1 for GlobalTheory.Dict.thA_vacuum_hAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:52:03.732163+00:00
-- url     : https://prove2.me/submissions/38249a35-1e34-4839-a382-73c4399d0e90

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
import Theorems.hex_79.hex_b1.Thm_GlobalTheory_Dict_ColVac_exists_unit_factor
import Theorems.hex_19.hex_2d.Thm_GlobalTheory_Dict_ColVac_mul_mem_tens_iff
import Theorems.hex_eb.hex_ae.Thm_GlobalTheory_Dict_ColVac_trace_mul_unitary
import Theorems.hex_ff.hex_db.Thm_GlobalTheory_Dict_ColVac_isSB_smul
import Theorems.hex_ce.hex_34.Thm_GlobalTheory_Dict_ColVac_prod_hAct
import Theorems.hex_95.hex_60.Thm_GlobalTheory_SW_DblEx_dbl_spec
import Theorems.hex_74.hex_d1.Thm_GlobalTheory_SW_DblVac_sb_add
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_30.hex_7e.Thm_GlobalTheory_SW_dbl_vacuum
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SW_isSB_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ h : Matrix (Fin n) (Fin n) E, ccT h * h = 1 → ∀ Λ ∈ Vset E n 1, ∀ Λ' ∈ Vset E n 1, Moves h Λ Λ' → ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ L : Lt E r, SelfD X L → ∀ v : TF n g, IsVac X bas w (tens (stdL E n) L) v → ∀ x ∈ X.dom, ∀ z : Fin n → Fin g → ℂ, thA X bas idx (unitv (projA X bas w (tens Λ' L) v)) x (hAct X idx h z) = t * thA X bas idx (unitv (projA X bas w (tens Λ L) v)) x z := by
  intro E _ _ _ r X g bas idx n hs hn w hw hw1 h hu Λ hΛ Λ' hΛ' m
  have sbP : ∀ (Λ₀ : Lt E n) (L : Lt E r) (v : TF n g), IsSB v →
      IsSB (unitv (projA X bas w (tens Λ₀ L) v)) := by
    intro Λ₀ L v hv
    unfold unitv projA
    refine GlobalTheory.Dict.ColVac.isSB_smul (GlobalTheory.Dict.ColVac.isSB_smul ?_ _) _
    refine finsum_mem_induction (fun φ : TF n g => IsSB φ) GlobalTheory.SW.isSB_zero
      (fun a b ha hb => GlobalTheory.SW.DblVac.sb_add ha hb) ?_
    rintro _ ⟨y, -, rfl⟩
    exact GlobalTheory.SW.TensVac.rho_sb idx hs hn y hv
  let P := {p : Lt E r × TF n g × Frame X.Ψ r × (Fin n → Fin g → ℂ) //
    SelfD X p.1 ∧ IsVac X bas w (tens (stdL E n) p.1) p.2.1 ∧ p.2.2.1 ∈ X.dom}
  let A : P → ℂ := fun p =>
    thA X bas idx (unitv (projA X bas w (tens Λ p.1.1) p.1.2.1)) p.1.2.2.1 p.1.2.2.2
  let B : P → ℂ := fun p =>
    thA X bas idx (unitv (projA X bas w (tens Λ' p.1.1) p.1.2.1)) p.1.2.2.1 (hAct X idx h p.1.2.2.2)
  obtain ⟨t, ht, hBA⟩ := GlobalTheory.Dict.ColVac.exists_unit_factor A B (by
    rintro ⟨⟨L₁, v₁, x₁, z₁⟩, hL₁, hv₁, hx₁⟩ ⟨⟨L₂, v₂, x₂, z₂⟩, hL₂, hv₂, hx₂⟩
    obtain ⟨β, c, -, hβ⟩ := GlobalTheory.SW.dbl_vacuum E r X g bas idx n hs hn w hw hw1 L₁ L₂ hL₁ hL₂ 1 one_pos
      v₁ v₂ hv₁ hv₂
    have d := (GlobalTheory.SW.DblEx.dbl_spec E r X g bas idx n hs hn _ _ (sbP Λ L₁ v₁ hv₁.1)
      (sbP Λ L₂ v₂ hv₂.1)).2.1
    have d' := (GlobalTheory.SW.DblEx.dbl_spec E r X g bas idx n hs hn _ _ (sbP Λ' L₁ v₁ hv₁.1)
      (sbP Λ' L₂ v₂ hv₂.1)).2.1
    refine GlobalTheory.Dict.ColVac.prod_hAct X idx bas hu d d' (fun y => ?_) hx₁ hx₂ z₁ z₂
    rw [hβ Λ' hΛ', hβ Λ hΛ, GlobalTheory.Dict.ColVac.mul_mem_tens_iff hu m, GlobalTheory.Dict.ColVac.trace_mul_unitary hu])
  exact ⟨t, ht, fun L hL v hv x hx z => hBA ⟨(L, v, x, z), hL, hv, hx⟩⟩
end GlobalTheory.Dict
