-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.ag_places
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:37:48.669238+00:00
-- url     : https://prove2.me/submissions/cb1a211e-4470-4a8c-805e-8d758fd461fe

import Mathlib
import Definitions.hex_6f.hex_81.Def_MetricSelfDualCompletion_Completion_Host_AGModel
import Theorems.hex_49.hex_c5.Thm_MetricSelfDualCompletion_Completion_Host_AG_card_pt
import Theorems.hex_d8.hex_53.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceSelectedRationalPlace_evaluate_baseCoordinate
import Theorems.hex_be.hex_0d.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceSelectedRationalPlace_place_injective
import Theorems.hex_0b.hex_96.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceSplitUpperRationalPlace_evaluate_sourceStepCoordinate_wValue
import Theorems.hex_3c.hex_11.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceSelectedPlaceIndex_card
import Definitions.hex_90.hex_33.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceSelectedPlaces
import Definitions.hex_cc.hex_80.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceSplittingIdeals
import Theorems.hex_fc.hex_a8.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_exists_sourceSplitUpperIdeal_coordinate_residue_root
import Theorems.hex_c2.hex_83.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_sourceSplitIntegralCoordinate
import Theorems.hex_c3.hex_e1.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceSplitUpperRationalPlace_evaluate_sourceStepEmbedding
import Theorems.hex_f2.hex_58.Thm_QEC_Coding_AlgebraicGeometry_RationalPlace_evaluate_eq_zero_iff
import Theorems.hex_2e.hex_0c.Thm_QEC_Coding_AlgebraicGeometry_RationalPlace_evaluateRegular_algebraMap
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
set_option autoImplicit false
open QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
namespace PlacesA
variable {K : Type} [Field K] [Algebra F256 K]
theorem mem_max_of_val_lt {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (P : GlobalPlace k F) (z : GlobalPlace.valuationRing P) (hz : P.valuation (z : F) < 1) :
    z ∈ IsLocalRing.maximalIdeal (GlobalPlace.valuationRing P) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : P.valuation ((u : GlobalPlace.valuationRing P) : F) *
      P.valuation (((u⁻¹ : (GlobalPlace.valuationRing P)ˣ) : GlobalPlace.valuationRing P) : F) = 1 := by
    rw [← map_mul, ← MulMemClass.coe_mul, u.mul_inv, OneMemClass.coe_one, map_one]
  have h2 : P.valuation (((u⁻¹ : (GlobalPlace.valuationRing P)ˣ) : GlobalPlace.valuationRing P) : F) ≤ 1 :=
    (u⁻¹ : (GlobalPlace.valuationRing P)ˣ).1.2
  rw [hu] at h1
  have h3 : P.valuation (z : F) * P.valuation
      (((u⁻¹ : (GlobalPlace.valuationRing P)ˣ) : GlobalPlace.valuationRing P) : F) < 1 :=
    calc _ ≤ P.valuation (z : F) := mul_le_of_le_one_right' h2
      _ < 1 := hz
  rw [h1] at h3; exact lt_irrefl _ h3
theorem upper_eval (Q : RationalPlace F256 K) (P : GlobalPlace F256 K) (x : K)
    (hx : P.order x = -1) (hregular : GlobalPlace.RegularAt Q.place x)
    (hsplit : galoisBaseWValue (Q.evaluateRegular x hregular) ≠ 0) :
    ∃ b : F256, ∀ c : LinearMap.ker f256ArtinSchreier,
      (sourceSplitUpperRationalPlace Q P x hx hregular hsplit c).evaluateRegular
          (sourceStepCoordinate P x hx)
          (sourceSplitAbovePlace_sourceStepCoordinate_regular Q P x hx hregular hsplit c) =
        b - (c : F256) := by
  let R := sourceSplitBaseUpperIdeal Q P x hx
  haveI : R.IsMaximal := sourceSplitBaseUpperIdeal_isMaximal Q P x hx
  haveI : R.LiesOver (IsLocalRing.maximalIdeal Q.place.valuationRing) :=
    sourceSplitBaseUpperIdeal_liesOver Q P x hx
  obtain ⟨b, -, hroot⟩ :=
    exists_sourceSplitUpperIdeal_coordinate_residue_root Q P x hx hregular hsplit R
  refine ⟨b, fun c => ?_⟩
  have hm := translated_sourceCoordinate_residue_mem_sourceSplitUpperPrime
    Q P x hx hregular hsplit b hroot c
  have hcQ := Q.constants_regular (c : F256)
  have hbQ := Q.constants_regular b
  have hcU := sourceSplitAbovePlace_sourceStepEmbedding_regular Q P x hx c _ hcQ
  have hbU := sourceSplitAbovePlace_sourceStepEmbedding_regular Q P x hx c _ hbQ
  have hyU := sourceSplitAbovePlace_sourceStepCoordinate_regular Q P x hx hregular hsplit c
  let U := sourceSplitUpperRationalPlace Q P x hx hregular hsplit c
  let yO : GlobalPlace.valuationRing U.place :=
    ⟨_, (GlobalPlace.mem_valuationRing_iff U.place _).mpr hyU⟩
  let cO : GlobalPlace.valuationRing U.place :=
    ⟨_, (GlobalPlace.mem_valuationRing_iff U.place _).mpr hcU⟩
  let bO : GlobalPlace.valuationRing U.place :=
    ⟨_, (GlobalPlace.mem_valuationRing_iff U.place _).mpr hbU⟩
  have hz : yO + cO - bO ∈ IsLocalRing.maximalIdeal (GlobalPlace.valuationRing U.place) := by
    apply mem_max_of_val_lt
    have hv := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
      (sourceSplitUpperHeightOne Q P x hx c) (K := SourceStepField P x hx) _).mpr hm
    convert hv using 2
    show sourceStepCoordinate P x hx + sourceStepEmbedding P x hx (algebraMap F256 K c) -
        sourceStepEmbedding P x hx (algebraMap F256 K b) = _
    · rw [Algebra.cast, map_sub, map_add]
      congr 1
    · rfl
  have he := (U.evaluate_eq_zero_iff _).mpr hz
  rw [map_sub, map_add] at he
  have hc : U.evaluate cO = (c : F256) :=
    (sourceSplitUpperRationalPlace_evaluate_sourceStepEmbedding Q P x hx hregular hsplit c _ hcQ).trans
      (Q.evaluateRegular_algebraMap _)
  have hb : U.evaluate bO = b :=
    (sourceSplitUpperRationalPlace_evaluate_sourceStepEmbedding Q P x hx hregular hsplit c _ hbQ).trans
      (Q.evaluateRegular_algebraMap _)
  show U.evaluate yO = b - (c : F256)
  rw [hc, hb] at he
  linear_combination he
end PlacesA
namespace PlacesB
open MetricSelfDualCompletion.Completion.Host.AG
theorem evalCongr {F : Type*} [Field F] [Algebra F256 F] (Q : RationalPlace F256 F) {f g : F}
    (hfg : f = g) (hf : GlobalPlace.RegularAt Q.place f) (hg : GlobalPlace.RegularAt Q.place g) :
    Q.evaluateRegular f hf = Q.evaluateRegular g hg := by
  subst hfg; rfl
theorem reg : ∀ (i : ℕ) (idx : SourceSelectedPlaceIndex i) (j : ℕ),
    GlobalPlace.RegularAt (sourceSelectedRationalPlace i idx).place (sourceCoordinates i j)
  | 0, a, _ => sourceSelectedRationalPlace_coordinate_regular 0 a
  | i + 1, (idx, c), j => by
      by_cases hj : j ≤ i
      · rw [sourceCoordinates_succ_of_le i j hj]
        exact sourceSplitAbovePlace_sourceStepEmbedding_regular (sourceSelectedRationalPlace i idx)
          (sourceDistinguishedPlace i) (sourceDistinguishedCoordinate i)
          (sourceDistinguishedCoordinate_order i) c _ (reg i idx j)
      · rw [sourceCoordinates_of_le (i + 1) j (by omega)]
        exact sourceSelectedRationalPlace_coordinate_regular (i + 1) (idx, c)
noncomputable def val (i : ℕ) (idx : SourceSelectedPlaceIndex i) (j : ℕ) : F256 :=
  (sourceSelectedRationalPlace i idx).evaluateRegular (sourceCoordinates i j) (reg i idx j)
theorem val_succ_le (i : ℕ) (idx : SourceSelectedPlaceIndex i) (c : LinearMap.ker f256ArtinSchreier)
    (j : ℕ) (hj : j ≤ i) : val (i + 1) (idx, c) j = val i idx j := by
  unfold val
  rw [evalCongr _ (sourceCoordinates_succ_of_le i j hj) _
    (sourceSplitAbovePlace_sourceStepEmbedding_regular (sourceSelectedRationalPlace i idx)
          (sourceDistinguishedPlace i) (sourceDistinguishedCoordinate i)
          (sourceDistinguishedCoordinate_order i) c _ (reg i idx j))]
  exact sourceSplitUpperRationalPlace_evaluate_sourceStepEmbedding (sourceSelectedRationalPlace i idx)
    (sourceDistinguishedPlace i) (sourceDistinguishedCoordinate i)
    (sourceDistinguishedCoordinate_order i) (sourceSelectedRationalPlace_coordinate_regular i idx)
    (sourceSelectedPlaceData i idx).coordinate_split c _ (reg i idx j)
theorem val_last (i : ℕ) (idx : SourceSelectedPlaceIndex i) :
    val i idx i = (sourceSelectedRationalPlace i idx).evaluateRegular (sourceDistinguishedCoordinate i)
      (sourceSelectedRationalPlace_coordinate_regular i idx) := by
  unfold val
  exact evalCongr _ (sourceCoordinates_last i) _ _
theorem val_new_w (i : ℕ) (idx : SourceSelectedPlaceIndex i) (c : LinearMap.ker f256ArtinSchreier) :
    galoisBaseWValue (val (i + 1) (idx, c) (i + 1)) = sourceStepRhs (val i idx i) := by
  rw [val_last, val_last]
  exact sourceSplitUpperRationalPlace_evaluate_sourceStepCoordinate_wValue
    (sourceSelectedRationalPlace i idx)
    (sourceDistinguishedPlace i) (sourceDistinguishedCoordinate i)
    (sourceDistinguishedCoordinate_order i) (sourceSelectedRationalPlace_coordinate_regular i idx)
    (sourceSelectedPlaceData i idx).coordinate_split c
theorem val_new_eq (i : ℕ) (idx : SourceSelectedPlaceIndex i) :
    ∃ b : F256, ∀ c : LinearMap.ker f256ArtinSchreier, val (i + 1) (idx, c) (i + 1) = b - (c : F256) := by
  obtain ⟨b, hb⟩ := PlacesA.upper_eval (sourceSelectedRationalPlace i idx)
    (sourceDistinguishedPlace i) (sourceDistinguishedCoordinate i)
    (sourceDistinguishedCoordinate_order i) (sourceSelectedRationalPlace_coordinate_regular i idx)
    (sourceSelectedPlaceData i idx).coordinate_split
  refine ⟨b, fun c => ?_⟩
  rw [val_last]
  exact hb c
theorem val_zero (i : ℕ) (idx : SourceSelectedPlaceIndex i) :
    val i idx 0 = (sourceSelectedPlaceIndexBasePoint i idx : F256) := by
  unfold val
  rw [evalCongr _ (sourceCoordinates_zero i) _ (sourceSelectedRationalPlace_baseCoordinate_regular i idx)]
  exact sourceSelectedRationalPlace_evaluate_baseCoordinate i idx
theorem val_rel : ∀ (i : ℕ) (idx : SourceSelectedPlaceIndex i) (j : ℕ), j < i →
    val i idx (j + 1) ^ 16 + val i idx (j + 1) = val i idx j ^ 16 / (val i idx j ^ 15 + 1)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | i + 1, (idx, c), j, hj => by
      by_cases hji : j < i
      · rw [val_succ_le i idx c (j + 1) hji, val_succ_le i idx c j hji.le]
        exact val_rel i idx j hji
      · have hj' : j = i := by omega
        rw [hj', val_succ_le i idx c i le_rfl, ← galoisBaseWValue_eq, val_new_w]
        rfl
theorem good (i : ℕ) (idx : SourceSelectedPlaceIndex i) :
    IsGoodPt i (fun j : Fin (i + 1) => val i idx j) := by
  refine ⟨?_, fun j => ?_⟩
  · show val i idx 0 ^ 16 + val i idx 0 ≠ 0
    rw [val_zero, ← galoisBaseWValue_eq]
    exact (sourceSelectedPlaceIndexBasePoint i idx).property
  · show val i idx (j + 1) ^ 16 + val i idx (j + 1) = val i idx j ^ 16 / (val i idx j ^ 15 + 1)
    exact val_rel i idx j j.2
noncomputable def Rm (i : ℕ) (idx : SourceSelectedPlaceIndex i) : Pt i :=
  ⟨fun j => val i idx j, good i idx⟩
theorem Rm_val (i : ℕ) (idx : SourceSelectedPlaceIndex i) (j : Fin (i + 1)) :
    (Rm i idx).1 j = val i idx j := rfl
theorem Rm_injective : ∀ i : ℕ, Function.Injective (Rm i)
  | 0, a, a', h => by
      have h0 := congrArg (fun P : Pt 0 => P.1 0) h
      change val 0 a 0 = val 0 a' 0 at h0
      rw [val_zero, val_zero] at h0
      exact Subtype.ext h0
  | i + 1, (idx, c), (idx', c'), h => by
      have hv : ∀ j : Fin (i + 2), val (i + 1) (idx, c) j = val (i + 1) (idx', c') j := fun j =>
        congrArg (fun P : Pt (i + 1) => P.1 j) h
      have hidx : idx = idx' := by
        apply Rm_injective i
        apply Subtype.ext; funext j
        rw [Rm_val, Rm_val, ← val_succ_le i idx c j (by omega), ← val_succ_le i idx' c' j (by omega)]
        exact hv ⟨j, by omega⟩
      subst hidx
      obtain ⟨b, hb⟩ := val_new_eq i idx
      have hl := hv ⟨i + 1, by omega⟩
      simp only at hl
      rw [hb, hb] at hl
      have hcc : c = c' := Subtype.ext (sub_right_injective hl)
      rw [hcc]
theorem Rm_bijective (i : ℕ) : Function.Bijective (Rm i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨Rm_injective i, ?_⟩
  rw [sourceSelectedPlaceIndex_card, card_pt]
end PlacesB
open PlacesB in
theorem solution (h : ℕ) :
    ∃ Q : MetricSelfDualCompletion.Completion.Host.AG.Pt h → RationalPlace F256 (SourceField h),
      Function.Injective (fun P => (Q P).place) ∧
        ∀ P, MetricSelfDualCompletion.Completion.Host.AG.IsAgPlace h P (Q P) := by
  let e := Equiv.ofBijective (Rm h) (Rm_bijective h)
  refine ⟨fun P => sourceSelectedRationalPlace h (e.symm P), ?_, fun P i => ?_⟩
  · intro P P' hPP
    exact e.symm.injective (sourceSelectedRationalPlace_place_injective h hPP)
  · refine ⟨reg h (e.symm P) i, ?_⟩
    have : (Rm h (e.symm P)).1 i = P.1 i := by
      rw [show Rm h (e.symm P) = e (e.symm P) from rfl, e.apply_symm_apply]
    rw [Rm_val] at this
    exact this
