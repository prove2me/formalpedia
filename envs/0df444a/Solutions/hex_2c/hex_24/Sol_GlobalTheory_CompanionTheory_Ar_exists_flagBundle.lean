-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.exists_flagBundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:13:00.050003+00:00
-- url     : https://prove2.me/submissions/ceffbcf1-c072-4f1a-8137-d06820f57155

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_cc.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModelStatement
import Definitions.hex_69.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegularStatement
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_61.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagOverGenericFieldStatement
import Definitions.hex_8a.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGeneratorsStatement
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameViaTwistedGeneratorsStatement
import Definitions.hex_a5.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldRatioGeneratorsStatement
import Definitions.hex_1f.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatrixChartRatiosStatement
import Definitions.hex_b7.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDominatingSurjectiveStatement
import Definitions.hex_a3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeftStatement
import Definitions.hex_b2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelRightStatement
import Definitions.hex_bd.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsModelVectorBundles
import Theorems.hex_7d.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_coordTie_comp_equiv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5f.hex_24.Thm_GlobalTheory_T_dominates_of_coords_regular
import Theorems.hex_63.hex_47.Thm_GlobalTheory_T_exists_proper_integral_model
import Theorems.hex_f2.hex_d3.Thm_GlobalTheory_T_exists_twisted_generators
import Theorems.hex_3c.hex_29.Thm_GlobalTheory_T_flag_frames_generic_model_left
import Theorems.hex_64.hex_fb.Thm_GlobalTheory_T_flag_frames_generic_model_right
import Theorems.hex_d2.hex_41.Thm_GlobalTheory_T_frame_matrix_chart_ratios
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_T_frame_via_twisted_generators
import Theorems.hex_ec.hex_26.Thm_GlobalTheory_T_function_field_ratio_generators
import Theorems.hex_39.hex_79.Thm_GlobalTheory_T_generic_flag_over_generic_field
import Theorems.hex_6e.hex_5d.Thm_GlobalTheory_T_proper_dominating_surjective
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagBun
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (κ : Type) [Finite κ] (x : κ → Ω) (S : Type) [Fintype S] (r : S → ℕ) (V : S → Submodule Ω E) (L : S → Lat ξ E), CoordTie ℤ ξ x → (∀ q : X, genPt ξ ⤳ q) → (∀ s, (L s).IsVB (r s) (V s)) → ∃ (X' : Scheme.{0}) (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X) (N : ℕ) (x' : Fin (N + 1) → Ω') (b : ∀ s, Fin (r s) → TensorProduct Ω Ω' E), CoordTie ℤ ξ' x' ∧ (∀ q : X', genPt ξ' ⤳ q) ∧ GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f (algebraMap Ω Ω') ∧ Smooth f ∧ Function.Surjective f ∧ IsGenericFlag (Ω' := Ω') (TensorProduct.mk Ω Ω' E 1).toAddMonoidHom V b 1 ∧ ∀ s, ((L s).pull ξ' f (TensorProduct.mk Ω Ω' E 1).toAddMonoidHom).IsFlagVBOn Set.univ (b s) := by
  intro X Ω _ ξ E _ _ κ _ x S _ r V L hx hirr hL
  classical
  have hc : ∀ s, ∃ c : Fin (r s) → E, LinearIndependent Ω c ∧ Submodule.span Ω (Set.range c) = V s := by
    intro s
    obtain ⟨U, hU, b, hb, hfr⟩ := hL s ⟨genPt ξ, specializes_refl _⟩ trivial
    exact ⟨b, (hfr ⟨genPt ξ, specializes_refl _⟩ trivial hU).1, hb⟩
  choose c hc using hc
  have hg : ∀ s, ∃ (m n : ℕ) (φ : Fin n → Module.Dual Ω E), IsTwistGen ξ x (L s) m φ :=
    fun s => GlobalTheory.T.exists_twisted_generators X Ω ξ E κ x (L s) (r s) (V s) hx hirr (hL s)
  choose m n φ hφ using hg
  obtain ⟨c₀, hc₀⟩ := hx.cover ⟨genPt ξ, specializes_refl _⟩
  have hB : ∀ s, ∃ B : Matrix (Fin (r s)) (Fin (n s)) Ω, B * Matrix.of (fun j l => φ s j (c s l)) = 1 :=
    fun s => GlobalTheory.T.frame_via_twisted_generators X Ω ξ E κ x (L s) (r s) (V s) (m s) (n s) (φ s) (c s) hx (hL s) (hφ s) (hc s).1 (hc s).2
  obtain ⟨J₀, hJ₀, hfrac⟩ := GlobalTheory.T.frame_matrix_chart_ratios Ω E S r n κ x φ c c₀ hc₀.1 (GlobalTheory.T.function_field_ratio_generators X Ω ξ κ x c₀ hx hc₀.1) hB
  haveI : Finite (FlagIx κ n r) := by unfold FlagIx; infer_instance
  obtain ⟨X', ξ', s', hx', hirr', -, hprop, -⟩ :=
    GlobalTheory.T.exists_proper_integral_model (GenField Ω r) ℤ (FlagIx κ n r) (flagCoord κ x φ c) J₀ hJ₀ hfrac
  obtain ⟨f, hdom, hch⟩ := GlobalTheory.T.dominates_of_coords_regular X Ω ξ ℤ κ x X' (GenField Ω r) ξ' (algebraMap Ω (GenField Ω r)) hx hx'.gen
    hirr' (fun z p' => by simpa using intCast_mem (regAt ξ' p') z) (fun p' => by
      obtain ⟨⟨c1, J⟩, hne, hrat⟩ := hx'.cover p'
      have e1 : ∀ k, flagCoord κ x φ c (k, J) = algebraMap Ω (GenField Ω r) (x k) *
          ∏ q : (Σ s, Fin (r s)), ((flagMat φ c q.1).submatrix (J q) (Fin.castLE q.2.2)).det := fun k => rfl
      rw [e1] at hne
      refine ⟨c1, left_ne_zero_of_mul hne, fun k => ?_⟩
      have := hrat (k, J)
      rwa [e1, e1, mul_div_mul_right _ _ (right_ne_zero_of_mul hne)] at this)
  have hsurj := GlobalTheory.T.proper_dominating_surjective X Ω ξ κ x X' (GenField Ω r) ξ' s' f _ hx hirr hprop hdom
  have hsm := GlobalTheory.T.flag_frames_generic_model_right X Ω ξ E κ x S r V L m n φ c X' ξ' f hx hirr hL hφ hc hx' hirr' hdom hch
  have hfl := GlobalTheory.T.flag_frames_generic_model_left X Ω ξ E κ x S r V L m n φ c X' ξ' f hx hirr hL hφ hc hx' hirr' hdom hch
  have hgen := GlobalTheory.T.generic_flag_over_generic_field Ω E S r V c hc
  have hne : Nonempty (FlagIx κ n r) := ⟨J₀⟩
  have hpos : 0 < Nat.card (FlagIx κ n r) := Nat.card_pos
  let e : Fin (Nat.card (FlagIx κ n r) - 1 + 1) ≃ FlagIx κ n r :=
    (finCongr (Nat.sub_add_cancel hpos)).trans (Finite.equivFin (FlagIx κ n r)).symm
  exact ⟨X', GenField Ω r, inferInstance, inferInstance, ξ', f, _, flagCoord κ x φ c ∘ e, genB c,
    (by convert coordTie_comp_equiv hx' e using 1 <;> first | exact Subsingleton.elim _ _ | skip), hirr', hdom, hsm, hsurj, hgen, hfl⟩
end GlobalTheory.CompanionTheory.Ar
