-- Prove2me | solution 1 for GlobalTheory.ThetaHol.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:12:26.94929+00:00
-- url     : https://prove2.me/submissions/ef473d5c-aff0-43e1-b979-1aeb23e3bda6

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_93.hex_25.Thm_GlobalTheory_ThetaHol_isOrtho_adapted
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_32.hex_51.Thm_GlobalTheory_TorusCoord_sum_emb_split
import Theorems.hex_f0.hex_e4.Thm_GlobalTheory_UnitFrame_hermC_mulVec
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_2e.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_conj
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
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_ec.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_conj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_conj_conj_X
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
  {x : Frame X.Ψ r} (A : TorusAt X x)
namespace GlobalTheory.ThetaHol
theorem _root_.solution : ∃ e : X.Ψ × Fin r ≃ Idx A.T.dim, ∀ v p,
    conj (A.φ v (e p)) = (√(X.c p.1) : ℂ) * per X (adapted A) v p := by
  let f : X.Ψ × Fin r → Idx A.T.dim := fun p =>
    if h : (p.2 : ℕ) < X.p0 then ⟨p.1.1, ⟨p.2, by rw [A.dim_pos]; exact h⟩⟩
    else ⟨ComplexEmbedding.conjugate p.1.1, ⟨p.2 - X.p0, by
      rw [A.dim_neg]; have := p.2.2; omega⟩⟩
  have hp := X.p0_le
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
    · rintro ⟨σ, a⟩
      by_cases h : σ ∈ X.Ψ
      · have ha : (a : ℕ) < X.p0 := lt_of_lt_of_eq a.2 (A.dim_pos ⟨σ, h⟩)
        exact ⟨(⟨σ, h⟩, ⟨a, by omega⟩), dif_pos ha⟩
      · obtain ⟨τ, rfl⟩ : ∃ τ : X.Ψ, σ = ComplexEmbedding.conjugate τ.1 :=
          ⟨⟨_, TorusCoord.conj_mem X h⟩, (TorusAtDataPf.conj_conj_X σ).symm⟩
        have ha : (a : ℕ) < r - X.p0 := lt_of_lt_of_eq a.2 (A.dim_neg τ)
        refine ⟨(τ, ⟨X.p0 + a, by omega⟩), (dif_neg (by simp)).trans ?_⟩
        simp
    · rw [Fintype.card_sigma, TorusCoord.sum_emb_split X]
      simp [A.dim_pos, A.dim_neg, Nat.add_sub_cancel' hp]
  refine ⟨Equiv.ofBijective f hf, fun v ⟨τ, a⟩ => ?_⟩
  rw [Equiv.ofBijective_apply]
  by_cases h : (a : ℕ) < X.p0
  · rw [show f (τ, a) = _ from dif_pos h, A.coord_pos, map_mul, conj_ofReal, per_of_lt X _ _ _ h,
      hermC_conj τ.1 X.Gm_herm]
    rfl
  · rw [show f (τ, a) = _ from dif_neg h, A.coord_neg, map_mul, conj_ofReal, conj_conj,
      per_of_le X _ _ _ (not_lt.1 h)]
    congr 1
    have ha : (⟨X.p0 + (a - X.p0), by have := a.2; omega⟩ : Fin r) = a := Fin.ext (by
      simp only; omega)
    have hd := (mem_dom_of_isOrtho (isOrtho_adapted A) τ).1
    have hu : mat (adapted A) τ *ᵥ ((mat (adapted A) τ)⁻¹ *ᵥ Data.emb τ.1 v) = Data.emb τ.1 v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hd.isUnit, one_mulVec]
    have hcol : A.e τ a = mat (adapted A) τ *ᵥ Pi.single a 1 := by
      ext k; simp [mat, adapted]
    simp only [ha]
    conv_lhs => rw [hcol, ← hu]
    rw [UnitFrame.hermC_mulVec, isOrtho_adapted A]
    simp [dotProduct, mulVec_diagonal, FD.sgn, h, Pi.single_apply, apply_ite]
end GlobalTheory.ThetaHol
