-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLift.graph_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:45:10.000226+00:00
-- url     : https://prove2.me/submissions/e6512458-cfc8-42d1-b58a-76abe6ebc6e8

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
import Theorems.hex_8a.hex_40.Thm_PositivityTheory_Xgn_TestLift_bcLin_bcMap
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_12.hex_d7.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_map_mem
import Theorems.hex_91.hex_88.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_mem_span
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLift
open PositivityTheory.Xgn.A_graph_restrict_bc GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt
namespace PositivityTheory.Xgn.TestLift
theorem _root_.solution {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C]
    (RC : Subalgebra o C) {m k : ℕ} {w : Ω} (hw : w ≠ 0) (L₁ : AddSubgroup (Fin m → Ω))
    (L₂ : AddSubgroup (Fin k → Ω)) (f : (Fin m → Ω) →ₗ[Ω] (Fin k → Ω))
    (G : AddSubgroup ((Fin m → Ω) × (Fin k → Ω)))
    (hG : ∀ z, z ∈ G ↔ w • z.1 ∈ L₁ ∧ z.2 - f z.1 ∈ L₂) (a : Fin m → C) (b : Fin k → C) :
    (a, b) ∈ spanOver RC (Prod.map (bcMap Ω C _) (bcMap Ω C _) '' G) ↔
      algebraMap Ω C w • a ∈ spanOver RC (bcMap Ω C _ '' L₁) ∧
        b - bcLin C f a ∈ spanOver RC (bcMap Ω C _ '' L₂) := by
  have hw' : algebraMap Ω C w ≠ 0 := by simpa using hw
  constructor
  · intro h
    constructor
    · have := map_mem (algebraMap Ω C w • LinearMap.fst C (Fin m → C) (Fin k → C))
        (S' := bcMap Ω C _ '' L₁) ?_ h
      · simpa using this
      rintro _ ⟨⟨x, z⟩, hz, rfl⟩
      exact mem_span ⟨w • x, ((hG _).1 hz).1, by simp⟩
    · have := map_mem (LinearMap.snd C (Fin m → C) (Fin k → C) -
        bcLin C f ∘ₗ LinearMap.fst C (Fin m → C) (Fin k → C)) (S' := bcMap Ω C _ '' L₂) ?_ h
      · simpa using this
      rintro _ ⟨⟨x, z⟩, hz, rfl⟩
      exact mem_span ⟨z - f x, ((hG _).1 hz).2, by simp [bcLin_bcMap]⟩
  · rintro ⟨h₁, h₂⟩
    have e₁ := map_mem ((algebraMap Ω C w)⁻¹ • LinearMap.prod LinearMap.id (bcLin C f))
      (S' := Prod.map (bcMap Ω C _) (bcMap Ω C _) '' G) ?_ h₁
    · have e₂ := map_mem (LinearMap.inr C (Fin m → C) (Fin k → C))
        (S' := Prod.map (bcMap Ω C _) (bcMap Ω C _) '' G) ?_ h₂
      · have := AddSubgroup.add_mem _ e₁ e₂
        rw [LinearMap.smul_apply, map_smul, inv_smul_smul₀ hw'] at this
        simpa using this
      rintro _ ⟨x, hx, rfl⟩
      exact mem_span ⟨(0, x), (hG _).2 ⟨by simp, by simpa using hx⟩, by simp⟩
    rintro _ ⟨x, hx, rfl⟩
    refine mem_span ⟨(w⁻¹ • x, w⁻¹ • f x), (hG _).2 ⟨by simpa [smul_inv_smul₀ hw] using hx, by simp⟩, ?_⟩
    simp [bcLin_bcMap, ← map_inv₀]
end PositivityTheory.Xgn.TestLift
