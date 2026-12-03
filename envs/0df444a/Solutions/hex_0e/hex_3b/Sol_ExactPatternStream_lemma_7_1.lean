-- Prove2me | solution 1 for ExactPatternStream.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:19.30015+00:00
-- url     : https://prove2.me/submissions/2e38be11-350f-4828-9cc7-0773099eb519

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Theorems.hex_8c.hex_c1.Thm_ExactPatternStream_lemma_6_2

open ExactPatternStream
open scoped BigOperators

/- The kernel of the projection with seed s is the line through direction s.
   A two-dimensional covering subspace contains at most |F| such directions. -/
private def direction {F : Type*} [Field F] (s : F × F) : Fin 3 → F :=
  ![-s.1, -s.2, 1]

private theorem direction_ne_zero {F : Type*} [Field F] (s : F × F) :
    direction s ≠ 0 := by
  intro h
  simpa [direction] using congrFun h 2

private theorem difference_in_kernel_line {F : Type*} [Field F]
    (s : F × F) {x y : Fin 3 → F} (h : mab s.1 s.2 x = mab s.1 s.2 y) :
    x - y ∈ Submodule.span F {direction s} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x 2 - y 2, ?_⟩
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [mab] at h₀ h₁
  funext i
  fin_cases i <;> simp [direction, Pi.smul_apply, smul_eq_mul]
  · linear_combination -h₀
  · linear_combination -h₁

private noncomputable def planeSeeds {F : Type*} [Field F] [Fintype F]
    (W : Submodule F (Fin 3 → F)) : Finset (F × F) :=
  open Classical in Finset.univ.filter fun s => direction s ∈ W

private theorem mem_planeSeeds {F : Type*} [Field F] [Fintype F]
    {W : Submodule F (Fin 3 → F)} {s : F × F} :
    s ∈ planeSeeds W ↔ direction s ∈ W := by classical simp [planeSeeds]

private theorem planeSeeds_card {F : Type*} [Field F] [Fintype F]
    (W : Submodule F (Fin 3 → F)) (hw : Module.finrank F W = 2) :
    (planeSeeds W).card ≤ Fintype.card F := by
  classical
  by_cases h : (planeSeeds W).Nonempty
  · obtain ⟨s₀, hs₀⟩ := h
    let f : (planeSeeds W) × F → W := fun p =>
      ⟨direction p.1.val + p.2 • direction s₀,
        W.add_mem (mem_planeSeeds.mp p.1.property) (W.smul_mem _ (mem_planeSeeds.mp hs₀))⟩
    have hf : Function.Injective f := by
      rintro ⟨s, a⟩ ⟨t, b⟩ hh
      have he : direction s.val + a • direction s₀ = direction t.val + b • direction s₀ :=
        congrArg Subtype.val hh
      have hab : a = b := by simpa [direction] using congrFun he 2
      subst b
      have he' := add_right_cancel he
      have h₀ := congrFun he' 0
      have h₁ := congrFun he' 1
      have hst : s = t := Subtype.ext (Prod.ext (by simpa [direction] using h₀) (by simpa [direction] using h₁))
      subst t
      rfl
    have hh := Fintype.card_le_of_injective f hf
    rw [Fintype.card_prod, Fintype.card_coe, Module.card_eq_pow_finrank (K := F) (V := W), hw, pow_two] at hh
    exact Nat.le_of_mul_le_mul_right hh Fintype.card_pos
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/- A pointwise criterion avoids moving between several truncating slice conventions. -/
private theorem mem_occ_iff_at {A : Type*} [DecidableEq A] (P T : List A) (v : ℕ) :
    v ∈ occ P T ↔ ∃ h : v + P.length ≤ T.length,
      ∀ i : Fin P.length, T[v + i.val]'(by omega) = P[i.val] := by
  classical
  simp only [occ, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hv, hs⟩
    have hlen := congrArg List.length hs
    simp [slice] at hlen
    have h : v + P.length ≤ T.length := by omega
    refine ⟨h, fun i => ?_⟩
    have hi : i.val < (slice T v (v + P.length)).length := by rw [hs]; exact i.isLt
    have he := List.getElem_of_eq hs hi
    simpa [slice] using he
  · rintro ⟨h, he⟩
    refine ⟨by omega, List.ext_getElem (by simp [slice]; omega) ?_⟩
    intro j _ hj
    simpa [slice] using he ⟨j, hj⟩

private theorem projected_occ_iff {F : Type*} [Field F] [DecidableEq F]
    (P T : List (Fin 3 → F)) (s : F × F) (v : ℕ) :
    v ∈ occ (P.map (mab s.1 s.2)) (T.map (mab s.1 s.2)) ↔
      ∃ h : v + P.length ≤ T.length, ∀ i : Fin P.length,
        mab s.1 s.2 (T[v + i.val]'(by omega)) = mab s.1 s.2 P[i.val] := by
  rw [mem_occ_iff_at]
  simp
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨h, fun i => hg ⟨i.val, by simp⟩⟩
  · rintro ⟨h, hg⟩
    exact ⟨h, fun i => hg ⟨i.val, by simpa using i.isLt⟩⟩

private theorem bad_seed_in_cover {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P T : List (Fin 3 → F)) (s : F × F)
    (U : Finset (Submodule F (Fin 3 → F)))
    (hcover : ∀ v : ℕ, v ≤ T.length - P.length →
      Module.finrank F (mismatchSpan F P.get T.get v) = 1 →
      ∃ W ∈ U, mismatchSpan F P.get T.get v ≤ W)
    (hbad : occ P T ≠ occ (P.map (mab s.1 s.2)) (T.map (mab s.1 s.2))) :
    ∃ W ∈ U, s ∈ planeSeeds W := by
  classical
  have hsub : occ P T ⊆ occ (P.map (mab s.1 s.2)) (T.map (mab s.1 s.2)) := by
    intro v hv
    obtain ⟨h, hi⟩ := (mem_occ_iff_at P T v).mp hv
    exact (projected_occ_iff P T s v).mpr ⟨h, fun i => congrArg _ (hi i)⟩
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp
    (show ¬ occ (P.map (mab s.1 s.2)) (T.map (mab s.1 s.2)) ⊆ occ P T from
      fun h => hbad (Finset.Subset.antisymm hsub h))
  obtain ⟨hvlen, hi⟩ := (projected_occ_iff P T s v).mp hv
  let D := mismatchSpan F P.get T.get v
  let L := Submodule.span F {direction s}
  have hDL : D ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, _, rfl⟩
    exact difference_in_kernel_line s (hi ⟨j, hj⟩)
  have hD : D ≠ ⊥ := by
    intro hbot
    apply hv'
    refine (mem_occ_iff_at P T v).mpr ⟨hvlen, fun i => ?_⟩
    have hm : T[v + i.val] - P[i.val] ∈ D :=
      Submodule.subset_span ⟨i.val, i.isLt, by omega, rfl⟩
    rw [hbot] at hm
    exact sub_eq_zero.mp hm
  have hL : Module.finrank F L = 1 := finrank_span_singleton (direction_ne_zero s)
  have hDdim : Module.finrank F D = 1 := by
    have hpos := Submodule.one_le_finrank_iff.mpr hD
    have hle := Submodule.finrank_mono hDL
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hDL (hDdim.trans hL.symm)
  obtain ⟨W, hW, hDW⟩ := hcover v (by omega) hDdim
  have hd : direction s ∈ D := heq.symm ▸ (Submodule.mem_span_singleton_self (R := F) (direction s) : direction s ∈ L)
  exact ⟨W, hW, mem_planeSeeds.mpr (hDW hd)⟩

/-- Lemma 7.1, using the plane-cover theorem (Lemma 6.2). -/
theorem solution : ∃ K : ℝ, ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (P T : List (Fin 3 → F)), 1 ≤ P.length → P.length ≤ T.length →
    unifProb (fun s : F × F => occ P T ≠ occ (P.map (mab s.1 s.2)) (T.map (mab s.1 s.2))) ≤
      K * ((T.length : ℝ) / P.length) * Real.logb 2 (2 * P.length) / (Fintype.card F : ℝ) := by
  classical
  obtain ⟨K, hK⟩ := ExactPatternStream.lemma_6_2
  refine ⟨K, ?_⟩
  intro F _ _ _ P T hm hmn
  obtain ⟨U, hdim, hsize, hcover⟩ := hK F P.length T.length P.get T.get hm hmn
  let event := fun s : F × F => occ P T ≠ occ (P.map (mab s.1 s.2)) (T.map (mab s.1 s.2))
  let bad := @Finset.filter (F × F) event (fun s => Classical.propDecidable (event s)) Finset.univ
  have hb : bad ⊆ U.biUnion planeSeeds := by
    intro s hs
    have hev : event s := (@Finset.mem_filter _ event (fun s => Classical.propDecidable (event s)) _ _).mp hs |>.2
    exact Finset.mem_biUnion.mpr (bad_seed_in_cover P T s U hcover hev)
  have hn : bad.card ≤ U.card * Fintype.card F := calc
    bad.card ≤ (U.biUnion planeSeeds).card := Finset.card_le_card hb
    _ ≤ ∑ W ∈ U, (planeSeeds W).card := Finset.card_biUnion_le
    _ ≤ ∑ _W ∈ U, Fintype.card F := Finset.sum_le_sum fun W hW => planeSeeds_card W (hdim W hW)
    _ = _ := by simp
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  change (bad.card : ℝ) / (Fintype.card (F × F) : ℝ) ≤ _
  rw [Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (mul_pos hq hq) hq]
  have hn' : (bad.card : ℝ) ≤ (U.card : ℝ) * Fintype.card F := by exact_mod_cast hn
  calc
    _ ≤ ((U.card : ℝ) * Fintype.card F) * Fintype.card F := mul_le_mul_of_nonneg_right hn' hq.le
    _ ≤ _ := by grw [hsize]; ring_nf; rfl
