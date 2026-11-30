-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.one_label
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:14:41.159127+00:00
-- url     : https://prove2.me/submissions/bfea3978-599a-4193-8b80-0fdf21462688

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_42.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedDegreeFormulaStatement
import Definitions.hex_1f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExistStatement
import Definitions.hex_15.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGenericStatement
import Definitions.hex_f3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZeroStatement
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlagStatement
import Definitions.hex_5d.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianLineMetricBoundStatement
import Definitions.hex_69.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogCardQuotientBoundStatement
import Definitions.hex_08.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRatioProductFormulaStatement
import Definitions.hex_7b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtComplexEmbeddingStatement
import Definitions.hex_99.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtComplexEmbeddingStatement
import Definitions.hex_13.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelValueLiftStatement
import Definitions.hex_e7.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndepStatement
import Definitions.hex_57.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLineDegreeFormula
import Theorems.hex_69.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_gram_eq
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_bc.hex_12.Thm_GlobalTheory_T_coord_degree_bound_char_zero
import Theorems.hex_1a.hex_1d.Thm_GlobalTheory_T_coord_degree_bound_generic
import Theorems.hex_24.hex_3b.Thm_GlobalTheory_T_coord_degree_bound_of_flag
import Theorems.hex_f9.hex_ea.Thm_GlobalTheory_T_coords_at_complex_embedding
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_T_graded_degree_formula
import Theorems.hex_51.hex_98.Thm_GlobalTheory_T_gram_det_ne_zero_of_indep
import Theorems.hex_bf.hex_8d.Thm_GlobalTheory_T_hermitian_line_metric_bound
import Theorems.hex_0f.hex_1a.Thm_GlobalTheory_T_lie_model_value_lift
import Theorems.hex_5d.hex_3e.Thm_GlobalTheory_T_local_ratio_product_formula
import Theorems.hex_cd.hex_92.Thm_GlobalTheory_T_log_card_quotient_bound
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_T_val_at_complex_embedding
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GroundTheory.Heights₂.Heights
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X) (K : Type) [Fintype K] (J : K → Type)
    [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (V : Lat ξ Li) (r : ℕ) (b₀ : Fin r → Li)
    (m : ℕ) (i : Fin r) (e₀ : Ω) (h : LieMetric M y) (A : HermLine J)
    (hc : CharZero Ω) (hall : ∀ q : X, genPt ξ ⤳ q)
    (htie : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)) (hm : 0 < m)
    (hind : LinearIndependent Ω b₀) (hsw : Sandwich M V b₀ m) (hdeg : (V.gr b₀ i).IsDegOn Set.univ y A.a e₀)
    (hsm : IsSmoothHerm A) :
    ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L] (w : (Σ k, J k) → L) (z : Sp (𝓞 L) ⟶ X),
      CoordsAt ξ y (spMap (algebraMap (𝓞 L) L) ≫ z) w → ∀ (B : HermitianBundle.{0} L) (MB : LieModel G z B.carrier),
      IsFibre (fun z v w c => c = h.ip z v w) z B MB → ∀ F : SatFlag B r,
      (∀ j : Fin (r + 1), IsSubFibre M (flagStep Ω b₀ j.val) z MB (F.F j)) →
      |Ht.lineHt A L w - F.grDeg i| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := GlobalTheory.T.hermitian_line_metric_bound X Ω ξ K J y G Li M V r b₀ m i e₀ h A hc hall htie hm hind hsw hdeg hsm
  refine ⟨Real.log m + |C₀|, ?_⟩
  intro L _ _ w z hw B MB hfib F hsub
  have hne : ∀ k, ∃ c, w ⟨k, c⟩ ≠ 0 := fun k => (hw.1 k).imp fun c hc => hc.ne_zero
  choose c₀ hc₀ using hne
  have hne : ∀ k, ∃ c, w ⟨k, c⟩ ≠ 0 := fun k => ⟨c₀ k, hc₀ k⟩
  obtain ⟨f, ef, s, e, t, u, vf, ve, hf, hfi, hs1, hs0, hef, he, hv, hve, hsv, hcls, hu, hu0⟩ :=
    GlobalTheory.T.coord_degree_bound_of_flag X Ω ξ K J y G Li M V r b₀ m i A.a e₀ hc hall htie hm hind hsw hdeg L w z hw B MB F hsub c₀ hc₀
  have hsub₀ : IsSubFibre M (flagStep Ω b₀ i) z MB (F.F i.castSucc) := by simpa using hsub i.castSucc
  have hsub₁ : IsSubFibre M (flagStep Ω b₀ (i + 1)) z MB (F.F i.succ) := by simpa using hsub i.succ
  obtain ⟨φ, hker, hval⟩ := GlobalTheory.T.coord_degree_bound_generic X Ω ξ K J y G Li M V r b₀ m i A.a e₀ hc hall htie hm hind hsw hdeg L w z hw
    B MB (F.F i.castSucc) (F.F i.succ) hsub₀ hsub₁ c₀ hc₀
  have hloc := GlobalTheory.T.coord_degree_bound_char_zero X Ω ξ K J y G Li M V r b₀ m i A.a e₀ hc hall htie hm hind hsw hdeg L w z hw
    B MB (F.F i.castSucc) (F.F i.succ) hsub₀ hsub₁ c₀ hc₀ φ hval
  have hφ : φ ⟨s, hs1⟩ = u := hval ⟨s, hs1⟩ e ve t u he hve hsv hcls hu
  obtain ⟨hρ, hfin, hsum⟩ := GlobalTheory.T.local_ratio_product_formula L K J A.a w c₀ u hne hc₀ hu0
  have hidx := GlobalTheory.T.log_card_quotient_bound L B.carrier (F.F i.castSucc) (F.F i.succ) φ ⟨s, hs1⟩ m (locRatio A.a w c₀)
    (IsNoetherian.noetherian _) hker (by rw [hφ]; exact hu0) hm hρ hfin hloc
  rw [hφ, hsum] at hidx
  have hgr := GlobalTheory.T.graded_degree_formula L B r F i f s hf hfi hs1 hs0
  have harch : ∀ σ : L →+* ℂ, |(1 / 2) * (Real.log ‖B.gramDet σ (Fin.snoc f s : Fin (i + 1) → B.carrier)‖ -
      Real.log ‖B.gramDet σ f‖) - Real.log ‖σ u‖ - ∑ k, (A.a k : ℝ) * Real.log ‖σ (w ⟨k, c₀ k⟩)‖ +
      Real.log (A.h fun p => σ (w p))| ≤ C₀ := by
    intro σ
    choose v' hv' hl' using fun j => GlobalTheory.T.lie_model_value_lift X Ω ξ G Li M L z σ B.carrier MB (f j) (ef j) (vf j) (hv j).1 (hv j).2
    obtain ⟨ve', hve', hle'⟩ := GlobalTheory.T.lie_model_value_lift X Ω ξ G Li M L z σ B.carrier MB s e ve hve hsv
    have g0 : B.gramDet σ f = (gramAt h _ v').det := gram_eq h hfib σ f v' hl'
    have g1 : B.gramDet σ (Fin.snoc f s : Fin (i + 1) → B.carrier) =
        (gramAt h _ (Fin.snoc v' ve' : Fin (i + 1) → (epsAt _ ⟶ G))).det := by
      refine gram_eq h hfib σ _ _ fun a => ?_
      refine Fin.lastCases ?_ (fun j => ?_) a
      · simpa using hle'
      · simpa using hl' j
    have hd : (gramAt h _ v').det ≠ 0 := by rw [← g0]; exact GlobalTheory.T.gram_det_ne_zero_of_indep L B σ _ f hfi
    have := hC₀ _ _ (GlobalTheory.T.coords_at_complex_embedding X Ω ξ K J y L w z σ hw) c₀ (fun k => by simpa using hc₀ k) ef e v' ve' t (σ u)
      hef he hv' hve' hcls (GlobalTheory.T.val_at_complex_embedding X Ω ξ L z σ _ u hu) (by simpa using hu0) hd
    rw [g0, g1]
    exact this
  have hN : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hcard : (Fintype.card (L →+* ℂ) : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast NumberField.Embeddings.card L ℂ
  set N : ℝ := ((Module.finrank ℚ L : ℕ) : ℝ) with hNdef
  set gd : (L →+* ℂ) → ℝ := fun σ => Real.log ‖B.gramDet σ (Fin.snoc f s : Fin (i + 1) → B.carrier)‖ -
      Real.log ‖B.gramDet σ f‖ with hgd
  set wu : (L →+* ℂ) → ℝ := fun σ => Real.log ‖σ u‖ + ∑ k, (A.a k : ℝ) * Real.log ‖σ (w ⟨k, c₀ k⟩)‖ with hwu
  set hh : (L →+* ℂ) → ℝ := fun σ => Real.log (A.h fun p => σ (w p)) with hhh
  set P : ℝ := ∑ᶠ v : FinitePlace L, ∑ k, (A.a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩)) with hP
  set lc : ℝ := Real.log (Nat.card (F.F i.succ ⧸ (F.F i.castSucc ⊔ Submodule.span (𝓞 L) {s}).comap (F.F i.succ).subtype)) with hlc
  have hsumd : |∑ σ : L →+* ℂ, ((1 / 2) * gd σ - wu σ + hh σ)| ≤ N * |C₀| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun σ _ => ?_).trans (b := ∑ _σ : L →+* ℂ, |C₀|) ?_
    · have := (harch σ).trans (le_abs_self C₀)
      have e1 : (1 / 2) * gd σ - wu σ + hh σ = (1 / 2) * gd σ - Real.log ‖σ u‖ -
          ∑ k, (A.a k : ℝ) * Real.log ‖σ (w ⟨k, c₀ k⟩)‖ + hh σ := by simp only [hwu]; ring
      rw [e1]; exact this
    · simp [hcard, hNdef]
  have hSS : ∑ σ : L →+* ℂ, ((1 / 2) * gd σ - wu σ + hh σ) = (1 / 2) * ∑ σ, gd σ - ∑ σ, wu σ + ∑ σ, hh σ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hl : Ht.lineHt A L w = N⁻¹ * (P + ∑ σ, hh σ) := rfl
  rw [hSS] at hsumd
  rw [hgr, hl]
  have e2 : N⁻¹ * (P + ∑ σ, hh σ) - N⁻¹ * (lc - (1 / 2) * ∑ σ, gd σ) =
      N⁻¹ * (-(lc - (P + ∑ σ, wu σ)) + ((1 / 2) * ∑ σ, gd σ - ∑ σ, wu σ + ∑ σ, hh σ)) := by ring
  rw [e2, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  have e3 := (abs_add_le (-(lc - (P + ∑ σ, wu σ))) ((1 / 2) * ∑ σ, gd σ - ∑ σ, wu σ + ∑ σ, hh σ))
  rw [abs_neg] at e3
  have e4 : N⁻¹ * (N * Real.log m + N * |C₀|) = Real.log m + |C₀| := by field_simp
  rw [← e4]
  exact mul_le_mul_of_nonneg_left (e3.trans (add_le_add hidx hsumd)) (inv_pos.mpr hN).le
end GlobalTheory.CompanionTheory.Ar.RootHt
