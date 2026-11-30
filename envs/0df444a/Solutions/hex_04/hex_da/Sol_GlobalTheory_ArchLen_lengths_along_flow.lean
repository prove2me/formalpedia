-- Prove2me | solution 1 for GlobalTheory.ArchLen.lengths_along_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:22.673237+00:00
-- url     : https://prove2.me/submissions/78d10a58-d78d-4b9d-85a9-44c9187292bc

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramePeriodsAlongIsotropicFlowAndBlockChangeStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_08.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormRsmulRight
import Theorems.hex_4d.hex_e9.Thm_GlobalTheory_ArchLen_hermForm_smul_left
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_ArchLen_im_eq_on_span
import Theorems.hex_f5.hex_8e.Thm_GlobalTheory_ArchLen_block_le
import Theorems.hex_b1.hex_e4.Thm_GlobalTheory_ArchLen_maj_smul
import Theorems.hex_0f.hex_70.Thm_GlobalTheory_ArchLen_relab_inj
import Theorems.hex_d9.hex_21.Thm_GlobalTheory_ArchLen_period_flow
import Theorems.hex_b5.hex_86.Thm_GlobalTheory_ArchLen_riem_block
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8a.hex_2b.Thm_GlobalTheory_T_riemann_form_frame_periods_eq_majorant
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_f8.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_maj_smul
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArchLen
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ}
namespace GlobalTheory.ArchLen
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) (k : U.Comp) (ξ' : Fin r → E) (x x' : (U.X k).dom) (s : (U.X k).Ψ → ℂ) (Hm Hm' : Matrix (Fin Uw.g) (Fin Uw.g) ℂ), GoodEmb c σ → IsUnf U → (U.X k).IsIso ξ' → x'.1 = (U.X k).flow ξ' s x.1 → IsRiem Uw.F (Uw.ik k) (Uw.Pm k x) Hm → IsRiem Uw.F (Uw.ik k) (Uw.Pm k x') Hm' → (∀ V : Submodule ℂ (Fin Uw.g → ℂ), (∀ z ∈ V, z ∈ Submodule.span ℝ {p | ∃ v, herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ' = 0 ∧ p = Uw.Pm k x v}) → ∀ z ∈ V, hermForm Hm' z z = hermForm Hm z z) ∧ ∀ t, (Uw.φ k t : Fin r → E) = ξ' → ∀ (τ : E →+* ℂ) (τ' : (U.X k).Ψ), (τ'.1 = relab c σ τ ∨ conjEmb τ'.1 = relab c σ τ) → (hermForm Hm' (fun j => if (Uw.e j).1 = τ then Uw.Pm k x t j else 0) (fun j => if (Uw.e j).1 = τ then Uw.Pm k x t j else 0)).re ≤ ((U.X k).tt ξ' x'.1 τ')⁻¹ := by
  intro E _ _ _ H Dw l Xo c σ r U Uw k ξ' x x' s Hm Hm' hσ hU hξ hx hH hH'
  have hper := period_flow U Uw k ξ' x x' s hσ hU hξ hx
  refine ⟨fun V hV z hz => ?_, fun t ht τ τ' hτ => ?_⟩
  · have him := im_eq_on_span Hm Hm' LinearMap.id LinearMap.id LinearMap.id LinearMap.id
      {p | ∃ v, herm (U.X k).Gm (Uw.φ k v : Fin r → E) ξ' = 0 ∧ p = Uw.Pm k x v} (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        simp only [LinearMap.id_apply]
        rw [hH.2.2, ← hper u hu, ← hper v hv, hH'.2.2])
    simp only [LinearMap.id_apply] at him
    apply Complex.ext
    · have := him _ (hV _ (V.smul_mem Complex.I hz)) _ (hV _ hz)
      simpa [hermForm_smul_left] using this
    · exact him _ (hV _ hz) _ (hV _ hz)
  · rw [← hper t (by rw [ht]; exact hξ.2.1)]
    have hmaj := (GlobalTheory.T.riemann_form_frame_periods_eq_majorant E H Dw l Xo c σ r U Uw k x' Hm' hσ hU hH').1
    have hlin := (Uw.period k x').1
    have key := block_le (U.X k).Ψ (U.X k).cmType (fun j => relab c σ (Uw.e j).1) Hm' hH'.2.1
      (riem_block U Uw k x' Hm' hH') (Uw.Pm k x' t)
      (fun τ => (U.X k).c τ * (U.X k).maj x'.1 τ (Data.emb τ.1 ξ')) (fun a => by
        have e1 : (fun j => relab c σ (Uw.e j).1 (a : E) * Uw.Pm k x' t j) = Uw.Pm k x' (a • t) := by
          funext j; exact (hlin a t j).symm
        rw [e1, hmaj]
        refine Finset.sum_congr rfl fun τ _ => ?_
        have e2 : Data.emb τ.1 (Uw.φ k (a • t) : Fin r → E) = τ.1 (a : E) • Data.emb τ.1 ξ' := by
          rw [map_smul, ← ht]
          funext b
          exact map_mul τ.1 (a : E) _
        rw [e2, maj_smul]; ring) (relab c σ τ) τ' hτ
    simp only [(relab_inj c σ).eq_iff] at key
    rw [Data.tt, one_div, inv_inv]
    exact key
end GlobalTheory.ArchLen
