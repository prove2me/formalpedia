-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibLine.line_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:52.9013+00:00
-- url     : https://prove2.me/submissions/07659f39-fd15-4cd2-afd1-d35370fced9d

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_40.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_hasDeg_iff_of_witness
import Theorems.hex_7e.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_chartEval_cst
import Theorems.hex_83.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_chartEval_ratio
import Theorems.hex_fd.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_mem_regAt_of_valAt
import Theorems.hex_5d.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_projective_line_place_degree_pos
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_projective_line_place_trivial_on_constants
import Theorems.hex_55.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_projective_line_places_all_valuations
import Theorems.hex_38.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_ratFunc_fg
import Theorems.hex_5b.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_ratFunc_trdeg
import Theorems.hex_26.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_valAt_chart
import Theorems.hex_5c.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_valAt_pow
import Theorems.hex_5e.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chartEval_injective
import Theorems.hex_de.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_mem_range_chartEval
import Theorems.hex_78.hex_89.Thm_P2M_GlobalTheory_CompanionTheory_Ar_ProjCoord_pt_away__eq_854980b86607


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.FibLine
open ProjectiveLinePlaces Crv.Inhab
open MvPolynomial HomogeneousLocalization ProjCoord
attribute [local instance] MvPolynomial.gradedAlgebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibLine
theorem _root_.solution (x : Option (Fin 1) → Ω) (hx : ∀ c, x c ≠ 0)
    (hinj : ∀ (n : ℕ) (g : MvPolynomial (Option (Fin 1)) o), g.IsHomogeneous n → aeval x g = 0 → g = 0)
    (ξ : Spec (CommRingCat.of Ω) ⟶ Proj (homogeneousSubmodule (Option (Fin 1)) o)) (hξ : IsCptGen ξ)
    (e : ∀ c, ξ = CptModel.pt (chartEval x c (hx c)) ≫ Proj.awayι _ (X c) (X_mem c) one_pos)
    (k : Type) [Field k] [Algebra o k] (ϖ : o) (hϖ : algebraMap o k ϖ = 0) :
    ∃ Γ : FibreCurve ξ (algebraMap o Ω ϖ), ∀ (d : ℕ) (L : Lat ξ Ω),
      (∀ (p : Cpt ξ) c, InChart ξ x c p → L p = Submodule.span (regAt ξ p) {x c ^ d}) →
      ∀ n : ℤ, Γ.HasDeg L n ↔ n = d := by
  classical
  letI : Algebra o (RatFunc k) := ((algebraMap k (RatFunc k)).comp (algebraMap o k)).toAlgebra
  have hi := fun c => chartEval_injective x c (hx c) hinj
  let w : Option (Fin 1) → RatFunc k := fun j => j.elim 1 fun _ => RatFunc.X
  have hw : ∀ c, w c ≠ 0 := by
    rintro (_ | c)
    · exact one_ne_zero
    · exact RatFunc.X_ne_zero
  let c : (projLine k).I → Option (Fin 1) := fun i => Option.elim i (some 0) fun _ => none
  have hX : (projLine k).v none RatFunc.X = WithZero.exp 1 := RatFunc.inftyValuation.X k
  have hc : ∀ i j, (projLine k).v i (w j / w (c i)) ≤ 1 := by
    rintro (_ | q) (_ | j)
    · change (projLine k).v none (1 / RatFunc.X) ≤ 1
      rw [map_div₀, hX, map_one, one_div, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp]
      norm_num
    · change (projLine k).v none (RatFunc.X / RatFunc.X) ≤ 1
      rw [div_self RatFunc.X_ne_zero, map_one]
    · change (projLine k).v (some q) (1 / 1) ≤ 1
      simp
    · change q.valuation (RatFunc k) (RatFunc.X / 1) ≤ 1
      rw [div_one]
      exact q.valuation_le_one Polynomial.X
  have hmem : ∀ i a, chartEval (o := o) w (c i) (hw _) a ∈ ((projLine k).v i).valuationSubring := by
    intro i a
    have h := (mem_range_chartEval (o := o) w (c i) (hw _) _).1 ⟨a, rfl⟩
    generalize chartEval (o := o) w (c i) (hw _) a = b at h
    induction h using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hc i j
    | algebraMap r =>
      change (projLine k).v i (algebraMap k (RatFunc k) (algebraMap o k r)) ≤ 1
      by_cases h0 : algebraMap o k r = 0
      · simp [h0]
      · exact (projective_line_place_trivial_on_constants k i _ h0).le
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  obtain ⟨η, eη⟩ : ∃ η : Spec (CommRingCat.of (RatFunc k)) ⟶ Proj (homogeneousSubmodule (Option (Fin 1)) o), ∀ c,
      η = CptModel.pt (chartEval w c (hw c)) ≫ Proj.awayι _ (X c) (X_mem c) one_pos :=
    ⟨CptModel.pt (chartEval w none (hw none)) ≫ Proj.awayι _ (X none) (X_mem none) one_pos, fun c =>
      pt_awayι_eq _ _ (X_mem none) (X_mem c) one_pos one_pos _ _⟩
  have vη : ∀ c a, ValAt ξ η (chartEval (o := o) x c (hx c) a) (chartEval (o := o) w c (hw c) a) := fun c a => by
    rw [eη c]
    exact valAt_chart _ (hi c) _ (e c) _ a
  let χ := fun i => (chartEval (o := o) w (c i) (hw _)).codRestrict ((projLine k).v i).valuationSubring (hmem i)
  let z : ∀ i, Spec (CommRingCat.of ((projLine k).v i).valuationSubring) ⟶
      Proj (homogeneousSubmodule (Option (Fin 1)) o) := fun i =>
    Spec.map (CommRingCat.ofHom (χ i)) ≫ Proj.awayι _ (X (c i)) (X_mem (c i)) one_pos
  have vz : ∀ i a, ValAt ξ (z i) (chartEval (o := o) x (c i) (hx _) a) (χ i a) := fun i a =>
    valAt_chart _ (hi _) _ (e _) _ a
  have h0 : ValAt ξ η (algebraMap o Ω ϖ) 0 := by
    have := vη none (cst none ϖ)
    rw [chartEval_cst, chartEval_cst] at this
    convert this
    change 0 = algebraMap k (RatFunc k) (algebraMap o k ϖ)
    rw [hϖ, map_zero]
  let Γ : FibreCurve ξ (algebraMap o Ω ϖ) :=
    { k := k, κ := RatFunc k, fg := ratFunc_fg k, trdeg := ratFunc_trdeg k, C := projLine k,
      w_pos := projective_line_place_degree_pos k, triv := projective_line_place_trivial_on_constants k, all := projective_line_places_all_valuations k, η := η, η_spec := h0.1, η_zero := h0, z := z,
      z_gen := fun i => by
        rw [eη (c i), ← Category.assoc, ← Spec.map_comp]
        rfl }
  refine ⟨Γ, fun d L hL n => ?_⟩
  have vr : ∀ c j, ValAt ξ η (x j / x c) (w j / w c) := fun c j => by
    simpa only [chartEval_ratio] using vη c (ratio c j)
  rw [Γ.hasDeg_iff_of_witness hξ (L := L) (x none ^ d) (fun i => x (c i) ^ d) (fun i => (w none / w (c i)) ^ d)
    ⟨pow_ne_zero _ (hx _), hL _ none ⟨hx _, fun j => mem_regAt_of_valAt (vr none j) _⟩⟩
    (fun i => ⟨(vz i 0).1, pow_ne_zero _ (hx _), hL _ _ ⟨hx _, fun j => by
      have := mem_regAt_of_valAt (vz i (ratio (c i) j)) (vz i 0).1
      rwa [chartEval_ratio] at this⟩⟩)
    (fun i => by rw [← div_pow]; exact valAt_pow (vr _ _) d)
    (fun i => pow_ne_zero _ (div_ne_zero (hw _) (hw _)))
    ((Set.finite_singleton none).subset fun i hi => by
      rcases i with _ | q
      · rfl
      · exact absurd (show (projLine k).v (some q) ((1 / 1) ^ d) = 1 by simp) hi)]
  rw [finsum_eq_single (α := (projLine k).I) _ none]
  · change ((1 : ℕ) : ℤ) * -WithZero.log ((projLine k).v none ((1 / RatFunc.X) ^ d)) = n ↔ _
    rw [map_pow, map_div₀, hX, map_one, one_div, ← WithZero.exp_neg, ← WithZero.exp_nsmul, WithZero.log_exp]
    simp [eq_comm]
  · rintro (_ | q) hi
    · exact absurd rfl hi
    · change _ * -WithZero.log ((projLine k).v (some q) ((1 / 1) ^ d)) = 0
      simp
end GlobalTheory.CompanionTheory.Ar.Flat.FibLine
