-- Prove2me | solution 1 for GlobalTheory.VacuumLine.not_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:05.850579+00:00
-- url     : https://prove2.me/submissions/1769228d-8db2-4018-a838-b1a9fb8630a9

import Mathlib
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableExpMulOfAnnihilatedStatement
import Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatBilinForm
import Definitions.hex_c1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotLinearIndependent
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_VacuumLine_exists_coord
import Theorems.hex_55.hex_ca.Thm_GlobalTheory_VacuumLine_exists_ratForm
import Theorems.hex_66.hex_26.Thm_GlobalTheory_VacuumLine_span_image
import Theorems.hex_56.hex_43.Thm_GlobalTheory_VacuumLine_fg_of_integral
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_Dict_ThetaOne_proportional_of_selfDual
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_e6.hex_22.Thm_GlobalTheory_PeriodNonempty_exists_herm
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3f.hex_0c.Thm_P2M_GlobalTheory_T_differentiable_exp_mul_of_annihilated__e8f45fb8d7db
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.VacuumLine
namespace GlobalTheory.VacuumLine
theorem _root_.solution : ∀ (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (J : U →ₗ[ℝ] U) (om : U →ₗ[ℝ] U →ₗ[ℝ] ℝ), (∀ x, J (J x) = -x) → (∀ x y, om x y = -om y x) → (∀ x y, om (J x) (J y) = om x y) → (∀ x, x ≠ 0 → om (J x) x < 0) → ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (p : V →+ U), Function.Injective p → Submodule.span ℝ (Set.range p) = ⊤ → ∀ L : AddSubgroup V, (∀ x : V, ∃ N : ℕ, 0 < N ∧ N • x ∈ L) → (∀ x : V, x ∈ L ↔ ∀ y ∈ L, ∃ k : ℤ, om (p x) (p y) = k) → ∀ c : V → ℂ, (∀ v, ‖c v‖ = 1) → ∀ f : Fin 2 → U → ℂ, (∀ k, Differentiable ℝ (f k)) → (∀ k w z, (fderiv ℝ (f k) w z - Real.pi * Complex.I * (om w z : ℂ) * f k w) + Complex.I * (fderiv ℝ (f k) w (J z) - Real.pi * Complex.I * (om w (J z) : ℂ) * f k w) = 0) → (∀ k, ∀ v ∈ L, ∀ z, f k (z + p v) = c v * Complex.exp (-(Real.pi * Complex.I) * (om z (p v) : ℂ)) * f k z) → ¬ LinearIndependent ℂ f := by
  intro U _ _ _ J om hJ halt hinv hpos V _ _ _ p hp hsp L hN hL c hc f hd hann hf hli
  obtain ⟨g, e, he⟩ := exists_coord J hJ
  have hs : ∀ z, e.symm (Complex.I • z) = J (e.symm z) := fun z => by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  obtain ⟨Hm, hH, hHpos, hHim⟩ := GlobalTheory.PeriodNonempty.exists_herm
    (-(om.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap))
    (fun x y => by simp [halt (e.symm x)]) (fun x y => by simp [hs, hinv])
    (fun x hx => by simpa [hs] using hpos (e.symm x) (by simpa using hx))
  have him : ∀ x y, (x ⬝ᵥ Hm.mulVec (star y)).im = -om (e.symm x) (e.symm y) := hHim
  have hpos' : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re := hHpos
  have hint : ∀ x ∈ L, ∀ y ∈ L, ∃ k : ℤ, om (p x) (p y) = k := fun x hx => (hL x).1 hx
  obtain ⟨B, hB⟩ := exists_ratForm om p L hN hint
  have hspL := span_image p hsp L hN
  have hom : ∀ x, om x = 0 → x = 0 := fun x hx => by
    by_contra h
    have := hpos x h
    rw [halt, hx] at this
    simp at this
  have hfg := fg_of_integral om hom p hp L hspL hint
  let P : V →ₗ[ℤ] (Fin g → ℂ) := (e.toLinearMap.toAddMonoidHom.comp p).toIntLinearMap
  have hP : ∀ v, P v = e (p v) := fun _ => rfl
  let E : (Fin g → ℂ) →L[ℝ] U := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hE : ∀ z, E z = e.symm z := fun _ => rfl
  have hconj : ∀ x y : Fin g → ℂ,
      x ⬝ᵥ Hm.mulVec (star y) = starRingEnd ℂ (y ⬝ᵥ Hm.mulVec (star x)) := fun x y => by
    change _ = star _
    rw [← star_dotProduct_star, star_mulVec, star_star, hH.eq, dotProduct_mulVec]
  refine GlobalTheory.Dict.ThetaOne.proportional_of_selfDual B P (e.injective.comp hp)
    (AddSubgroup.toIntSubmodule L) hfg ?_ ?_ hH hpos' ?_ c hc
    (fun k w => Complex.exp (Real.pi / 2 * (w ⬝ᵥ Hm.mulVec (star w))) * f k (e.symm w)) ?_ ?_ ?_
  · intro x
    refine (hL x).trans (forall₂_congr fun y _ => ⟨?_, ?_⟩)
    · rintro ⟨k, hk⟩
      refine ⟨-k, Rat.cast_injective (α := ℝ) ?_⟩
      rw [hB, hk]; simp
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have := hB x y
      rw [hk] at this
      push_cast at this ⊢
      linarith
  · have : P '' (AddSubgroup.toIntSubmodule L : Set V) = e.toLinearMap '' (p '' (L : Set V)) := by
      rw [Set.image_image]; rfl
    rw [this, ← Submodule.map_span, hspL, Submodule.map_top, LinearEquiv.range]
  · intro u v
    rw [him, hB, hP, hP, e.symm_apply_apply, e.symm_apply_apply]
  · intro k
    refine GlobalTheory.T.differentiable_exp_mul_of_annihilated' g Hm hH (fun w => f k (E w)) ((hd k).comp E.differentiable) fun w z => ?_
    have h1 : fderiv ℝ (fun w => f k (E w)) w = (fderiv ℝ (f k) (E w)).comp E :=
      ((hd k (E w)).hasFDerivAt.comp w E.hasFDerivAt).fderiv
    have h2 := hann k (e.symm w) (e.symm z)
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, hE, him, hs]
    push_cast
    linear_combination h2
  · intro k v hv z
    have h1 : (om (e.symm z) (p v) : ℂ) = -((z ⬝ᵥ Hm.mulVec (star (P v))).im : ℂ) := by
      rw [him, hP, e.symm_apply_apply]; simp
    have h2 : e.symm (z + P v) = e.symm z + p v := by rw [map_add, hP, e.symm_apply_apply]
    have h3 : (Real.pi / 2 * ((z + P v) ⬝ᵥ Hm.mulVec (star (z + P v))) : ℂ) +
        -(Real.pi * Complex.I) * (om (e.symm z) (p v) : ℂ) =
        (Real.pi * (z ⬝ᵥ Hm.mulVec (star (P v))) +
          Real.pi / 2 * (P v ⬝ᵥ Hm.mulVec (star (P v)))) +
          Real.pi / 2 * (z ⬝ᵥ Hm.mulVec (star z)) := by
      rw [h1, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hconj (P v) z]
      have h4 := Complex.sub_conj (z ⬝ᵥ Hm.mulVec (star (P v)))
      push_cast at h4
      linear_combination (-(Real.pi : ℂ) / 2) * h4
    have h5 := congrArg Complex.exp h3
    rw [Complex.exp_add, Complex.exp_add _ (Real.pi / 2 * (z ⬝ᵥ Hm.mulVec (star z)))] at h5
    simp only [h2, hf k v hv]
    linear_combination c v * f k (e.symm z) * h5
  · rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha
    refine hli a (funext fun u => ?_)
    have h1 := congrFun ha (e u)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      e.symm_apply_apply] at h1 ⊢
    refine mul_left_cancel₀
      (Complex.exp_ne_zero (Real.pi / 2 * (e u ⬝ᵥ Hm.mulVec (star (e u))))) ?_
    linear_combination h1
end GlobalTheory.VacuumLine
