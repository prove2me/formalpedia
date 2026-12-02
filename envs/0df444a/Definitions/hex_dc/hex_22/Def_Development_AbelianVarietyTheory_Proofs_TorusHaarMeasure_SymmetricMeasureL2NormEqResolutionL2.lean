-- Prove2me | Definitions.hex_dc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SymmetricMeasureL2NormEqResolutionL2
-- name    : Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SymmetricMeasureL2NormEqResolutionL2
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:06:24.739165+00:00
-- url     : https://prove2.me/theorems/dc220f9d-3ac1-5ff6-a5b0-e0e1138daf05
-- title:
--   Symmetric Measure L2 Norm Eq Resolution L2
-- statement:
--   Definitions and structural lemmas for Symmetric Measure L2 Norm Eq Resolution L2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/SymmetricMeasureL2NormEqResolutionL2.lean

import Mathlib
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_73.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TransvectionPeriodicity
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SumCMulImHermCEqSignMulTrace
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusCoordinates
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Definitions.hex_5e.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusMarkingPhase
import Definitions.hex_48.hex_1a.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_TorusThetaNorms
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_68.hex_71.Thm_GlobalTheory_ThetaHol_Hf_cj
import Theorems.hex_02.hex_02.Thm_GlobalTheory_ThetaHol_cj_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_conj_conj_X
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
namespace GlobalTheory.TorusMirror
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2 GlobalTheory.ThetaHol
open scoped ComplexConjugate ContDiff
noncomputable section
section Deriv
variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
  [NormedSpace ℂ W']
variable (J : W →L[ℝ] W') {F : W → ℂ} {G : W' → ℂ} (hF : ContDiff ℂ ω F) (hG : ContDiff ℂ ω G)
  (h : ∀ w, G (J w) = conj (F w))
include hF hG h
end Deriv
section Torus
variable {E : Type} [Field E] [NumberField E]
theorem act_cj (X : PT E) {dim : (E →+* ℂ) → ℕ} (σ : Idx dim ≃ Idx X.dim)
    (hσ : ∀ i, (σ i).1 = ComplexEmbedding.conjugate i.1) (α : 𝓞 E) (y : Vsp X.dim) :
    act α (cj X σ y) = cj X σ (act α y) := by
  ext i
  simp [act, cj_apply, hσ]
def conjBasis (X : PT E) {dim : (E →+* ℂ) → ℕ} (σ : Idx dim ≃ Idx X.dim) :
    Module.Basis (Fin (2 * Fintype.card (Idx dim))) ℝ (Vsp dim) :=
  (X.b.map (cj X σ)).reindex (finCongr (by rw [Fintype.card_congr σ]))
theorem mem_conjBasis (X : PT E) {dim : (E →+* ℂ) → ℕ} (σ : Idx dim ≃ Idx X.dim) (y : Vsp X.dim) :
    cj X σ y ∈ lat (conjBasis X σ) ↔ y ∈ lat X.b := by
  simp only [lat, Module.Basis.mem_span_iff_repr_mem, conjBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact ⟨fun h i => h (finCongr (by rw [Fintype.card_congr σ]) i), fun h i => h _⟩
def conjPT (X : PT E) (σ : Idx (fun τ => X.dim (ComplexEmbedding.conjugate τ)) ≃ Idx X.dim)
    (hσ : ∀ i, (σ i).1 = ComplexEmbedding.conjugate i.1) : PT E :=
  let b := conjBasis X σ
  have hb : ∀ y, cj X σ y ∈ lat b ↔ y ∈ lat X.b := mem_conjBasis X σ
  { dim := fun τ => X.dim (ComplexEmbedding.conjugate τ)
    r := X.r
    dim_conj := fun τ => X.dim_conj _
    b := b
    stable := fun α y hy => by
      obtain ⟨y, rfl⟩ := (cj X σ).surjective y
      rw [act_cj X σ hσ, hb]
      exact X.stable α y ((hb y).1 hy)
    integral := fun y z hy hz => by
      obtain ⟨y, rfl⟩ := (cj X σ).surjective y
      obtain ⟨z, rfl⟩ := (cj X σ).surjective z
      obtain ⟨k, hk⟩ := X.integral y z ((hb y).1 hy) ((hb z).1 hz)
      exact ⟨-k, by rw [Hf_cj, conj_im, hk, Int.cast_neg]⟩
    perfect := fun ψ => by
      let j : lat X.b →+ lat b :=
        { toFun := fun v => ⟨cj X σ v, (hb _).2 v.2⟩
          map_zero' := by ext1; simp
          map_add' := fun u v => by ext1; simp }
      obtain ⟨y, hy, h⟩ := X.perfect (ψ.comp j)
      refine ⟨cj X σ (-y), (hb _).2 (neg_mem hy), ?_⟩
      rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := (cj X σ).surjective z
      have := h ⟨z, (hb z).1 hz⟩
      rw [Hf_cj, conj_im]
      refine this.trans ?_
      simp [Hf]
    eps := fun y => X.eps ((cj X σ).symm y)
    eps_pm := fun y hy => by
      obtain ⟨y, rfl⟩ := (cj X σ).surjective y
      simpa using X.eps_pm y ((hb y).1 hy)
    eps_add := fun y hy z hz => by
      obtain ⟨y, rfl⟩ := (cj X σ).surjective y
      obtain ⟨z, rfl⟩ := (cj X σ).surjective z
      rw [Hf_cj, conj_im, mul_neg, Real.cos_neg]
      simpa using X.eps_add y ((hb y).1 hy) z ((hb z).1 hz)
    eps_iso := fun y hy h => by
      obtain ⟨y, rfl⟩ := (cj X σ).surjective y
      rw [LinearEquiv.symm_apply_apply]
      refine X.eps_iso y ((hb y).1 hy) fun α => ?_
      have := h α
      rwa [act_cj X σ hσ, Hf_cj, conj_im, neg_eq_zero] at this }
section
variable (X : PT E) (σ : Idx (fun τ => X.dim (ComplexEmbedding.conjugate τ)) ≃ Idx X.dim)
  (hσ : ∀ i, (σ i).1 = ComplexEmbedding.conjugate i.1)
end
def swapIdx (dim : (E →+* ℂ) → ℕ) (p : (E →+* ℂ) → Prop) :
    Idx (fun τ => dim (ComplexEmbedding.conjugate τ)) ≃ Idx dim := by
  classical
  exact Equiv.sigmaCongr (ComplexEmbedding.involutive_conjugate E).toPerm
    fun τ => if p τ then Fin.revPerm else Equiv.refl (Fin (dim (ComplexEmbedding.conjugate τ)))
end Torus
section Coord
open TorusCoord TorusAtDataPf IndefiniteRowSideFullHecke.TorusThetaNorms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {D : Data E r}
  {x : Frame D.Ψ r} {w0 : 𝓞 E}
def IsCoord (D : Data E r) (e : D.Ψ → Fin r → Fin r → ℂ) {dim : (E →+* ℂ) → ℕ}
    (w : D.Ψ → Fin r → ℂ) (y : Vsp dim) : Prop :=
  ∀ (j : Idx dim) (τ : D.Ψ) (a : Fin r), (j.1 = τ.1 → (a : ℕ) = j.2 → y j = pr D e w τ a) ∧
    (j.1 = ComplexEmbedding.conjugate τ.1 → (a : ℕ) = D.p0 + j.2 → y j = -conj (pr D e w τ a))
def fr (T : IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt D w0 x) (τ : D.Ψ) (a : Fin r) : Fin r → ℂ :=
  (√(D.c τ) : ℂ) • FD.col (mat T.e τ) a
variable (T : IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt D w0 x)
end Coord
section Mirror
open TorusCoord TorusAtDataPf IndefiniteRowSideFullHecke.TorusThetaNorms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {D : Data E r}
  {x : Frame D.Ψ r} {w0 : 𝓞 E}
structure Mirror (A : I2.TorusAt D x) (T : IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt D w0 x)
    (σ : Idx T.X.dim ≃ Idx A.T.dim) : Prop where
  rankOne_base_weight_eq_cmTheta : A.w0 = w0
  frame : ∀ τ a, A.e τ a = (√(D.c τ) : ℂ) • FD.col (mat T.e τ) a
  swap : ∀ i, (σ i).1 = ComplexEmbedding.conjugate i.1
  order_neg : ∀ i, i.1 ∈ D.Ψ → ((σ i).2 : ℕ) = i.2
  order_pos : ∀ i, i.1 ∉ D.Ψ → ((σ i).2 : ℕ) + i.2 + 1 = D.p0
  gen : ∀ y, T.s (fun _ => cj A.T σ y) = conj (A.s fun _ => y)
open Classical in

def realExt (A : I2.TorusAt D x) (w : D.Ψ → Fin r → ℂ) : Vsp A.T.dim :=
  WithLp.toLp 2 fun j =>
    if h : j.1 ∈ D.Ψ then pr D A.e w ⟨j.1, h⟩
      ⟨j.2, (j.2.2.trans_eq (A.dim_pos ⟨_, h⟩)).trans_le D.p0_le⟩
    else -conj (pr D A.e w ⟨_, conj_mem D h⟩ ⟨D.p0 + j.2, by
      have h1 := j.2.2.trans_eq ((congrArg A.T.dim (conj_conj_X j.1).symm).trans
        (A.dim_neg ⟨_, conj_mem D h⟩))
      omega⟩)
namespace Mirror
variable {A : I2.TorusAt D x} {T : IndefiniteRowSideFullHecke.TorusThetaNorms.TorusAt D w0 x} {σ : Idx T.X.dim ≃ Idx A.T.dim}
  (h : Mirror A T σ)
include h
end Mirror
end Mirror
section Exist
open TorusCoord TorusAtDataPf IndefiniteRowSideFullHecke.TorusThetaNorms SemicharIndep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {D : Data E r}
def Perfect (D : Data E r) : Prop :=
  ∀ φ : D.Λ →+ ℤ, ∃ u ∈ D.Λ, ∀ v : D.Λ, (φ v : ℚ) = B D u (v : Fin r → E)
end Exist
end
end GlobalTheory.TorusMirror


