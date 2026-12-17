-- Prove2me | solution 2 for GlobalTheory.LieBase.finrank_eq_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:41:18.137846+00:00
-- url     : https://prove2.me/submissions/31328872-3e67-4045-ba9c-5c3ba6ca13cb

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicChartOfExpChartGenericFibre
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieBase
open GlobalTheory.Points Filter Topology
open GlobalTheory.Points Filter Topology
theorem _root_.solution {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (Φ : OpenPartialHomeomorph E₁ E₂) {x : E₁} (hx : x ∈ Φ.source)
    (h₁ : DifferentiableAt ℂ Φ x) (h₂ : DifferentiableAt ℂ Φ.symm (Φ x)) :
    Module.finrank ℂ E₁ = Module.finrank ℂ E₂ := by
  have h1 : (fderiv ℂ Φ.symm (Φ x)).comp (fderiv ℂ Φ x) = ContinuousLinearMap.id ℂ E₁ := by
    have e : (Φ.symm ∘ Φ) =ᶠ[𝓝 x] id := by
      filter_upwards [Φ.open_source.mem_nhds hx] with y hy using Φ.left_inv hy
    have h3 := h₂.hasFDerivAt.comp x h₁.hasFDerivAt
    have hid := (hasFDerivAt_id (𝕜 := ℂ) x).congr_of_eventuallyEq e
    exact h3.unique hid
  have h2 : (fderiv ℂ Φ x).comp (fderiv ℂ Φ.symm (Φ x)) = ContinuousLinearMap.id ℂ E₂ := by
    have e : (Φ ∘ Φ.symm) =ᶠ[𝓝 (Φ x)] id := by
      filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx)] with y hy using Φ.right_inv hy
    have hΦ : HasFDerivAt Φ (fderiv ℂ Φ x) (Φ.symm (Φ x)) := by rw [Φ.left_inv hx]; exact h₁.hasFDerivAt
    have h3 := hΦ.comp (Φ x) h₂.hasFDerivAt
    have hid := (hasFDerivAt_id (𝕜 := ℂ) (Φ x)).congr_of_eventuallyEq e
    exact h3.unique hid
  let L : E₁ ≃L[ℂ] E₂ := ContinuousLinearEquiv.equivOfInverse (fderiv ℂ Φ x) (fderiv ℂ Φ.symm (Φ x))
    (fun v => by simpa using congrArg (fun T => T v) h1) (fun v => by simpa using congrArg (fun T => T v) h2)
  exact LinearEquiv.finrank_eq (L.toLinearEquiv : E₁ ≃ₗ[ℂ] E₂)
