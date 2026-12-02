-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.partial_precision
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:41:59.851841+00:00
-- url     : https://prove2.me/submissions/8214ee70-0db2-49f9-99c9-043ef56dd75b

import Definitions.hex_59.hex_a7.Def_QAlgorithms_Papers_Independent_Intakethird100_P03
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open QAlgorithms.Papers.Independent.Intakethird100.P03

private theorem partial_apply_eq {I : Type*} [Fintype I]
    (U : PartialUnitary I) (x : EuclideanSpace ℂ I) (hx : x ∈ U.domain) :
    U.apply x = (U.iso ⟨x,hx⟩ : EuclideanSpace ℂ I) := by
  unfold PartialUnitary.apply
  have h := U.domain.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x,hx⟩
  rw [h]

private theorem partial_apply_norm {I : Type*} [Fintype I]
    (U : PartialUnitary I) (x : EuclideanSpace ℂ I) (hx : x ∈ U.domain) :
    ‖U.apply x‖ = ‖x‖ := by
  rw [partial_apply_eq U x hx]
  exact U.iso.norm_map ⟨x,hx⟩

private theorem partial_apply_sub_le {I : Type*} [Fintype I]
    (U : PartialUnitary I) (x y : EuclideanSpace ℂ I) :
    ‖U.apply x - U.apply y‖ ≤ ‖x-y‖ := by
  change ‖U.iso (U.domain.orthogonalProjectionOnto x) -
    U.iso (U.domain.orthogonalProjectionOnto y)‖ ≤ ‖x-y‖
  rw [← map_sub, U.iso.norm_map, ← map_sub]
  exact U.domain.norm_orthogonalProjectionOnto_apply_le (x-y)

private theorem partialRun_sub_le {I : Type*} [Fintype I]
    (us : List (PartialUnitary I)) (x y : EuclideanSpace ℂ I) :
    ‖partialRun us x - partialRun us y‖ ≤ ‖x-y‖ := by
  induction us generalizing x y with
  | nil => exact le_rfl
  | cons U us ih =>
    exact (ih (U.apply x) (U.apply y)).trans (partial_apply_sub_le U x y)

private theorem inverse_approx {I : Type*} [Fintype I]
    (U V : PartialUnitary I) (d : ℝ) (h : PartialApprox V U d) :
    PartialApprox V.inverse U.inverse d := by
  rcases h with ⟨hdom, hran, hbound⟩
  refine ⟨hran, hdom, ?_⟩
  intro x hx
  change x ∈ U.range at hx
  let y : U.domain := U.iso.symm ⟨x,hx⟩
  have hy : (y : EuclideanSpace ℂ I) ∈ U.domain := y.property
  have hyNorm : ‖(y : EuclideanSpace ℂ I)‖ = ‖x‖ := U.iso.symm.norm_map ⟨x,hx⟩
  have hyImage : (U.iso y : EuclideanSpace ℂ I) = x := by
    exact congrArg Subtype.val (U.iso.apply_symm_apply ⟨x,hx⟩)
  have hb := hbound (y : EuclideanSpace ℂ I) hy
  rw [hyNorm, hyImage] at hb
  have hn := V.iso.norm_map (V.iso.symm ⟨x,hran hx⟩ - ⟨(y : EuclideanSpace ℂ I), hdom hy⟩)
  rw [map_sub, V.iso.apply_symm_apply] at hn
  change ‖x - (V.iso ⟨(y : EuclideanSpace ℂ I), hdom hy⟩ : EuclideanSpace ℂ I)‖ =
    ‖(V.iso.symm ⟨x,hran hx⟩ : EuclideanSpace ℂ I) - (y : EuclideanSpace ℂ I)‖ at hn
  change ‖(V.iso.symm ⟨x,hran hx⟩ : EuclideanSpace ℂ I) - (y : EuclideanSpace ℂ I)‖ ≤ d * ‖x‖
  rw [← hn]
  simpa only [norm_sub_rev] using hb

private theorem partial_sequence_bound {I : Type*} [Fintype I]
    (L : ℕ) (U V : Fin L → PartialUnitary I) (d : Fin L → ℝ)
    (happ : ∀ j, PartialApprox (V j) (U j) (d j))
    (hchain : ∀ i j : Fin L, j.val = i.val + 1 → (U i).range ≤ (U j).domain)
    (x : EuclideanSpace ℂ I) (hx : ∀ j : Fin L, j.val = 0 → x ∈ (U j).domain) :
    ‖partialRun (List.ofFn V) x - partialRun (List.ofFn U) x‖ ≤ (∑ j, d j) * ‖x‖ := by
  induction L generalizing x with
  | zero => simp [partialRun]
  | succ L ih =>
    have hx0 := hx 0 rfl
    have hmem : (U 0).apply x ∈ (U 0).range := ((U 0).iso ((U 0).domain.orthogonalProjectionOnto x)).property
    have hrest : ∀ j : Fin L, j.val = 0 → (U 0).apply x ∈ (U j.succ).domain := by
      intro j hj
      exact hchain 0 j.succ (by simpa using congrArg (fun k : ℕ => k+1) hj) hmem
    have hchain' : ∀ i j : Fin L, j.val = i.val+1 → (U i.succ).range ≤ (U j.succ).domain := by
      intro i j hij
      exact hchain i.succ j.succ (by simpa using congrArg (fun k : ℕ => k+1) hij)
    have hind := ih (fun j => U j.succ) (fun j => V j.succ) (fun j => d j.succ)
      (fun j => happ j.succ) hchain' ((U 0).apply x) hrest
    have hnorm := partial_apply_norm (U 0) x hx0
    rcases happ 0 with ⟨hdom, hran, hb⟩
    have hfirst : ‖(V 0).apply x - (U 0).apply x‖ ≤ d 0 * ‖x‖ := by
      rw [partial_apply_eq (V 0) x (hdom hx0), partial_apply_eq (U 0) x hx0]
      exact hb x hx0
    rw [List.ofFn_succ, List.ofFn_succ]
    change ‖partialRun (List.ofFn (fun j : Fin L => V j.succ)) ((V 0).apply x) -
      partialRun (List.ofFn (fun j : Fin L => U j.succ)) ((U 0).apply x)‖ ≤ _
    calc
      _ ≤ ‖partialRun (List.ofFn (fun j : Fin L => V j.succ)) ((V 0).apply x) -
            partialRun (List.ofFn (fun j : Fin L => V j.succ)) ((U 0).apply x)‖ +
          ‖partialRun (List.ofFn (fun j : Fin L => V j.succ)) ((U 0).apply x) -
            partialRun (List.ofFn (fun j : Fin L => U j.succ)) ((U 0).apply x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ d 0 * ‖x‖ + (∑ j : Fin L, d j.succ) * ‖(U 0).apply x‖ :=
        add_le_add ((partialRun_sub_le _ _ _).trans hfirst) hind
      _ = (∑ j, d j) * ‖x‖ := by rw [hnorm, Fin.sum_univ_succ]; ring

theorem solution {I : Type*} [Fintype I] :
    (∀ (U V : PartialUnitary I) (d : ℝ), 0 ≤ d → PartialApprox V U d →
      PartialApprox V.inverse U.inverse d) ∧
    (∀ (L : ℕ) (U V : Fin L → PartialUnitary I) (d : Fin L → ℝ)
      (N Ntilde : Submodule ℂ (EuclideanSpace ℂ I)),
      (∀ j, 0 ≤ d j) → (∀ j, PartialApprox (V j) (U j) (d j)) →
      N ≤ Ntilde →
      (∀ j : Fin L, j.val = 0 → N ≤ (U j).domain) →
      (∀ j : Fin L, j.val = 0 → Ntilde ≤ (V j).domain) →
      (∀ i j : Fin L, j.val = i.val + 1 → (U i).range ≤ (U j).domain) →
      (∀ i j : Fin L, j.val = i.val + 1 → (V i).range ≤ (V j).domain) →
      (∀ x ∈ N, ∃ y ∈ Ntilde,
        partialRun (List.ofFn U) x = partialRun (List.ofFn V) y) →
      PartialSequenceApprox (List.ofFn V) (List.ofFn U) N Ntilde (∑ j, d j)) := by
  constructor
  · intro U V d hd h
    exact inverse_approx U V d h
  · intro L U V d N Ntilde hd happ hN hU hV hchainU hchainV hran
    refine ⟨hN, hran, ?_⟩
    intro x hx
    exact partial_sequence_bound L U V d happ hchainU x (fun j hj => hU j hj hx)
