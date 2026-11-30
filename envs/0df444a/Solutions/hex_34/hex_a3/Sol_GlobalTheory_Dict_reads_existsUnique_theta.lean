-- Prove2me | solution 1 for GlobalTheory.Dict.reads_existsUnique_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:53:56.41972+00:00
-- url     : https://prove2.me/submissions/a9b4f3d6-58c4-43ee-8ffe-baa75d2fd220

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_ef.hex_6f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_VtFrRdA
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadsExistsUniqueTheta
import Theorems.hex_f8.hex_b6.Thm_GlobalTheory_Dict_isHolFam_fibrePoint
import Theorems.hex_c4.hex_f1.Thm_GlobalTheory_Dict_hx_add_smul
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_62.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_vtfQ_fst
import Theorems.hex_bc.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_vtfQ_snd
import Theorems.hex_47.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_vtf_chart
import Theorems.hex_cb.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_vtf_pt_uniq
import Theorems.hex_81.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_vtf_read
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.Dict
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra c.F ℂ] (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (x : Frame X.Ψ r) (L : Lt E r) (y : FrPt Xo c ℂ) (A : AnFib X bas idx e x L y), IsSympl X bas → x ∈ X.dom → SelfD X L → ∀ (k : ℕ) (F : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo y.x))), (∃! θ, A.Reads k F θ) ∧ ∀ θ, A.Reads k F θ → Differentiable ℂ θ ∧ ∀ v ∈ L, (A.χ v)⁻¹ ^ k • fock X bas idx x k (pv X idx x v) θ = θ := by
  intro E _ _ _ H Dw l Xo c _ r g X bas idx e x L y A _ _ _ k F
  have hcov : ∀ z, ∃ j, ⊤ ≤ (A.ex z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := fun z => by
    have hm : (A.ex z).left cpt ∈ (⨆ i, Xo.univ.t.PP.L.U i) := by
      rw [Xo.univ.t.PP.isLB.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hm
    exact ⟨j, top_le_of_mem hj⟩
  have hrd : ∀ θ, A.Reads k F θ → ∀ j z, ⊤ ≤ (A.ex z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j →
      valAt' (vtfQ Xo.univ.t.G (A.ex z)).left
        ((LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo y.x)).U (fun _ => j)) (F.f (fun _ => j)) =
      θ z * A.fr j z ^ (k : ℤ) := fun θ h j z hj =>
    h j z _ (vtfQ_snd _ _) (vtfQ_fst _ _) hj
  have hne : ∀ j z (m : ℤ), ⊤ ≤ (A.ex z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j → A.fr j z ^ m ≠ 0 :=
    fun j z m hj => zpow_ne_zero m (A.fr_ne j z hj)
  refine ⟨?_, fun θ h => ⟨fun z => ?_, fun v hv => ?_⟩⟩
  · choose ch hch using hcov
    refine ⟨fun z => valAt' (vtfQ Xo.univ.t.G (A.ex z)).left
        ((LPow Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (ptO Xo y.x)).U (fun _ => ch z)) (F.f (fun _ => ch z)) /
        A.fr (ch z) z ^ (k : ℤ), ?_, fun θ h => ?_⟩
    · intro j z pt h1 h2 hj
      obtain rfl := vtf_pt_uniq Xo.univ.t.G (A.ex z) pt h1 h2
      exact vtf_read Xo.univ.t.G Xo.univ.t.PP.L F (A.ex z) (fun j => A.fr j z) (fun j j' => A.fr_g j j' z)
        (ch z) j (hch z) hj _ (div_mul_cancel₀ _ (hne _ _ _ (hch z))).symm
    · funext z
      rw [hrd θ h _ z (hch z), mul_div_cancel_right₀ _ (hne _ _ _ (hch z))]
  · obtain ⟨j, hj⟩ := hcov z
    have ho : IsOpen {w | ⊤ ≤ (A.ex w).left ⁻¹ᵁ Xo.univ.t.PP.L.U j} := by
      simpa only [Set.mem_univ, true_and] using (A.hol (Xo.univ.t.PP.L.U j) 0).1
    have hn := ho.mem_nhds hj
    have hd := (isHolFam_fibrePoint Xo.univ.t.G A.ex A.hol _ (F.f (fun _ => j))).2.mono
      (fun w (hw : w ∈ {w | ⊤ ≤ (A.ex w).left ⁻¹ᵁ Xo.univ.t.PP.L.U j}) =>
        vtf_chart Xo.univ.t.G Xo.univ.t.PP.L (k : ℤ) (A.ex w) (fun _ => j) hw)
    have hq := (hd.differentiableAt hn).mul (((A.fr_hol j).differentiableAt hn).zpow (m := -(k : ℤ))
      (Or.inl (A.fr_ne j z hj)))
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hn] with w hw
    have h1 := hrd θ h j w hw
    refine Eq.trans ?_ (congrArg (· * A.fr j w ^ (-(k : ℤ))) h1.symm)
    rw [_root_.zpow_neg, mul_inv_cancel_right₀ (hne _ _ _ hw)]
  · funext z
    obtain ⟨j, hj⟩ := hcov z
    have hex : A.ex (z + pv X idx x v) = A.ex z := by
      rw [A.ex_add, (A.ex_ker _).2 ⟨v, hv, rfl⟩, _root_.mul_one]
    have hj' : ⊤ ≤ (A.ex (z + pv X idx x v)).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := by
      rw [hex]; exact hj
    have h2 := hrd θ h j _ hj'
    rw [hex, hrd θ h j z hj, A.fr_per v hv j z hj, mul_zpow, ← _root_.mul_assoc] at h2
    have h3 := mul_right_cancel₀ (hne _ _ _ hj') h2
    have hχ : A.χ v ≠ 0 := fun h0 => by simpa [h0] using A.χ_norm v hv
    simp only [Pi.smul_apply, fock, smul_eq_mul]
    rw [← h3, hx_add_smul, zpow_natCast, mul_pow, ← Complex.exp_nat_mul]
    set a := hx X bas idx x z (pv X idx x v)
    set b := hx X bas idx x (pv X idx x v) (pv X idx x v)
    have h4 : cexp (-((k : ℂ) * Real.pi * (a + 1 / 2 * b))) * cexp (k * (Real.pi * a + Real.pi / 2 * b)) = 1 := by
      rw [← Complex.exp_add]
      refine Eq.trans (congrArg cexp ?_) Complex.exp_zero
      ring
    have h5 : (A.χ v)⁻¹ ^ k * A.χ v ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hχ, one_pow]
    linear_combination (θ z * ((A.χ v)⁻¹ ^ k * A.χ v ^ k)) * h4 + θ z * h5
end GlobalTheory.Dict
