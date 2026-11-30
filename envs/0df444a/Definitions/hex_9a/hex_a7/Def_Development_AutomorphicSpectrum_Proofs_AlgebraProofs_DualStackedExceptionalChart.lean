-- Prove2me | Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:36.559721+00:00
-- url     : https://prove2.me/theorems/9aa7eb79-fd64-5e8d-b59b-cadddeb7d931
-- title:
--   Dual Stacked Exceptional Chart
-- statement:
--   Definitions and structural lemmas for Dual Stacked Exceptional Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_21.hex_85.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_chartMap_eq_zero_8731551ff692
import Theorems.hex_18.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_algebraMap_injective_3841fd1427ce
import Theorems.hex_3c.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_DualEmbeddingBijective_injective_fef0528528f1
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_4d.hex_df.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_isUnit_first_6741e4a8b964
import Theorems.hex_16.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_latCombo_eq_49751b09e7bd
import Theorems.hex_0c.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_smul_mem_dual_eca768349be9
import Theorems.hex_21.hex_07.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2
import Theorems.hex_d9.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
import Theorems.hex_df.hex_79.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_graphMap_fstEmb_d2433aa4a587
import Theorems.hex_07.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
import Theorems.hex_30.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
section Quad
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
theorem formCoord_mul_of_quadIdentity {φ₁ φ₂ φ₃ φ₄ : Fin i → K} (h : QuadIdentity φ₁ φ₂ φ₃ φ₄) :
    (formCoord φ₁ : ProjField K i) * formCoord φ₂ = formCoord φ₃ * formCoord φ₄ := by
  haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hp : (∑ j, C (φ₁ j) * X j : MvPolynomial (Fin i) K) * (∑ j, C (φ₂ j) * X j) =
      (∑ j, C (φ₃ j) * X j) * (∑ j, C (φ₄ j) * X j) := by
    refine MvPolynomial.funext fun x => ?_
    have := h x
    simpa [dotProduct, map_sum] using this
  simp only [formCoord, AddMonoidHom.mk'_apply, ← map_mul, hp]
theorem graphMap_secondForm {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (d : T → ℤ) :
    graphMap (dualIdeal b') (linForm (stackedDiag a)) (graphSecondForm d) =
      C (Ideal.Quotient.mk (dualIdeal b') (linD fun t => d t * a t)) * X () := by
  have h : ∀ t, linForm (stackedDiag a) ⟨(), t⟩ = (C (a t) * X ⟨(), t⟩ : MRing (dualBlocks T)) := by
    intro t
    simp [linForm, stackedDiag]
  have h2 : ∀ t, graphMap (dualIdeal b') (linForm (stackedDiag a)) (graphSecond t) =
      C (Ideal.Quotient.mk (dualIdeal b') (C (a t) * X ⟨(), t⟩)) * X () := by
    intro t
    simp only [graphMap, graphSecond, coe_eval₂Hom, eval₂_X, h]
  simp only [graphSecondForm, linD, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h3 : Ideal.Quotient.mk (dualIdeal b') (C (d t * a t) * X ⟨(), t⟩) =
      ((d t : ℤ) : MRing (dualBlocks T) ⧸ dualIdeal b') * Ideal.Quotient.mk (dualIdeal b') (C (a t) * X ⟨(), t⟩) := by
    rw [C_mul, mul_assoc, map_mul, show (C (d t) : MRing (dualBlocks T)) = ((d t : ℤ) : MRing (dualBlocks T)) from
      eq_intCast _ _, map_intCast]
  rw [map_mul, h2, show (C (d t) : MRing (stackedBlocks T)) = ((d t : ℤ) : MRing (stackedBlocks T)) from
    eq_intCast _ _, map_intCast, h3]
  generalize Ideal.Quotient.mk (dualIdeal b') (C (a t) * X ⟨(), t⟩) = q
  rw [map_mul, map_intCast, mul_assoc]
theorem quadRel : DualStackedGraphQuadRel.Statement := by
  intro K _ _ i F' T _ _ b' a
  refine ⟨fun c₁ c₂ c₃ c₄ h => ?_, fun c₁ d₂ c₃ d₄ h => ?_⟩
  · have hm := mem_dualIdeal_of_isLinAt_quad (isLinAt_linD b' c₁) (isLinAt_linD b' c₂) (isLinAt_linD b' c₃)
      (isLinAt_linD b' c₄) (formCoord_mul_of_quadIdentity h)
    have := fstEmb_mem a hm
    simpa [graphFirstForm, fstEmb_linD] using this
  · have hm := mem_dualIdeal_of_isLinAt_quad (isLinAt_linD b' c₁) (isLinAt_linD b' fun t => d₂ t * a t)
      (isLinAt_linD b' c₃) (isLinAt_linD b' fun t => d₄ t * a t) (formCoord_mul_of_quadIdentity h)
    show _ ∈ RingHom.ker _
    have e : ∀ c : T → ℤ, graphFirstForm c = fstEmb (linD c) := fun c => by rw [fstEmb_linD]; rfl
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, graphMap_secondForm, graphMap_secondForm, e, e,
      graphMap_fstEmb, graphMap_fstEmb]
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, h0, sub_self]
end Quad
section Chart
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F' : HermLattice K i} (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ) (v u : T)
omit [DecidableEq T] in
theorem latCombo_injective : Function.Injective (latCombo b') := by
  intro c c' h
  rw [latCombo_eq, latCombo_eq] at h
  exact b'.equivFun.symm.injective (Subtype.ext h)
omit [DecidableEq T] in
theorem latCombo_add (c c' : T → ℤ) : latCombo b' (c + c') = latCombo b' c + latCombo b' c' := by
  simp only [latCombo, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem latCombo_single (t : T) : latCombo b' (Pi.single t 1) = (b' t : Fin i → K) := by
  rw [latCombo, Finset.sum_eq_single t (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_smul])
    (fun h => absurd (Finset.mem_univ t) h), Pi.single_eq_same, one_smul]
omit [DecidableEq T] in
theorem graphFirstForm_add (c c' : T → ℤ) :
    graphFirstForm (c + c') = graphFirstForm c + graphFirstForm c' := by
  simp only [graphFirstForm, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]
theorem graphFirstForm_single (t : T) : graphFirstForm (Pi.single t 1) = graphFirst t := by
  rw [graphFirstForm, Finset.sum_eq_single t (fun s _ hs => by rw [Pi.single_eq_of_ne hs, C_0, zero_mul])
    (fun h => absurd (Finset.mem_univ t) h), Pi.single_eq_same, C_1, one_mul]
def scaleCoord (ω : 𝓞 K) : T → ℤ :=
  b'.equivFun ⟨algebraMap (𝓞 K) K ω • (b' v : Fin i → K), smul_mem_dual F' ω (b' v).2⟩
theorem latCombo_scaleCoord (ω : 𝓞 K) :
    latCombo b' (scaleCoord b' v ω) = algebraMap (𝓞 K) K ω • (b' v : Fin i → K) := by
  rw [latCombo_eq, scaleCoord, LinearEquiv.symm_apply_apply]
def chartInv : excChartRing b' a v u :=
  ((isUnit_first b' a v u).unit⁻¹ : (excChartRing b' a v u)ˣ)
theorem first_mul_chartInv : excChartMap b' a v u (graphFirst v) * chartInv b' a v u = 1 :=
  (isUnit_first b' a v u).mul_val_inv
theorem chartMap_eq_zero {e : MRing (stackedBlocks T)} (he : e ∈ stackedGraph b' a) :
    excChartMap b' a v u e = 0 := by
  have hJ : e ∈ excChartIdeal b' a u := Ideal.mem_sup_left he
  rw [excChartMap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hJ, map_zero]
def chartScale : 𝓞 K →+* excChartRing b' a v u where
  toFun ω := excChartMap b' a v u (graphFirstForm (scaleCoord b' v ω)) * chartInv b' a v u
  map_one' := by
    have h : scaleCoord b' v 1 = Pi.single v 1 := latCombo_injective b' (by
      rw [latCombo_scaleCoord, latCombo_single, map_one, one_smul])
    rw [h, graphFirstForm_single, first_mul_chartInv]
  map_mul' ω₁ ω₂ := by
    have h := (quadRel K i F' T b' a).1 (scaleCoord b' v ω₁) (scaleCoord b' v ω₂) (scaleCoord b' v (ω₁ * ω₂))
      (Pi.single v 1) (by
        intro x
        simp only [latCombo_scaleCoord, latCombo_single, smul_dotProduct, smul_eq_mul, map_mul]
        ring)
    have h0 := chartMap_eq_zero b' a v u h
    rw [map_sub, map_mul (excChartMap b' a v u), map_mul (excChartMap b' a v u), graphFirstForm_single,
      sub_eq_zero] at h0
    have hi := first_mul_chartInv b' a v u
    set x := excChartMap b' a v u (graphFirst v)
    set z := chartInv b' a v u
    calc _ = excChartMap b' a v u (graphFirstForm (scaleCoord b' v (ω₁ * ω₂))) * x * z * z := by
            rw [mul_assoc _ x z, hi, mul_one]
      _ = _ := by rw [← h0]; ring

  map_zero' := by
    have h : scaleCoord b' v 0 = 0 := by
      simp [scaleCoord]
    rw [h]
    simp [graphFirstForm]
  map_add' ω₁ ω₂ := by
    have h : scaleCoord b' v (ω₁ + ω₂) = scaleCoord b' v ω₁ + scaleCoord b' v ω₂ := latCombo_injective b' (by
      rw [latCombo_add, latCombo_scaleCoord, latCombo_scaleCoord, latCombo_scaleCoord, map_add, add_smul])
    rw [h, graphFirstForm_add, map_add, add_mul]
end Chart
section Forms
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F F' : HermLattice K i}
def evalInt {y : Fin i → K} (hy : y ∈ F.lattice) (φ : dualLattice F) : 𝓞 K :=
  Classical.choose (RingHom.mem_range.mp (φ.2 y hy))
theorem algebraMap_evalInt {y : Fin i → K} (hy : y ∈ F.lattice) (φ : dualLattice F) :
    algebraMap (𝓞 K) K (evalInt hy φ) = (φ : Fin i → K) ⬝ᵥ y :=
  Classical.choose_spec (RingHom.mem_range.mp (φ.2 y hy))
theorem eq_evalInt {y : Fin i → K} (hy : y ∈ F.lattice) (φ : dualLattice F) {c : 𝓞 K}
    (h : algebraMap (𝓞 K) K c = (φ : Fin i → K) ⬝ᵥ y) : c = evalInt hy φ :=
  FaithfulSMul.algebraMap_injective (𝓞 K) K (h.trans (algebraMap_evalInt hy φ).symm)
def evalVec {k : Type} [Field k] (ρ : 𝓞 K →+* k) {n : ℕ} (Y : Fin n → Fin i → K) (hY : ∀ j, Y j ∈ F.lattice) :
    dualLattice F →+ (Fin n → k) :=
  AddMonoidHom.mk' (fun φ j => ρ (evalInt (hY j) φ)) (by
    intro φ ψ
    funext j
    rw [Pi.add_apply, ← map_add]
    congr 1
    refine (eq_evalInt (hY j) _ ?_).symm
    rw [map_add, algebraMap_evalInt, algebraMap_evalInt, Submodule.coe_add, add_dotProduct])
omit [DecidableEq T] in
theorem graphSecondForm_add (d d' : T → ℤ) :
    graphSecondForm (d + d') = graphSecondForm d + graphSecondForm d' := by
  simp only [graphSecondForm, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]
def chartSecond (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F')) (a : T → ℤ)
    (v u : T) : dualLattice F →+ excChartRing b' a v u :=
  AddMonoidHom.mk' (fun φ => excChartMap b' a v u (graphSecondForm (b.equivFun φ))) (by
    intro φ ψ
    rw [map_add, graphSecondForm_add, map_add])
end Forms
end
end GlobalTheory.CompanionTheory.Ar.Giv


