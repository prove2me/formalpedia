-- Prove2me | Definitions.hex_23.hex_d6.Def_CB_132
-- name    : CB_132
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:27.945938+00:00
-- url     : https://prove2.me/theorems/23d60c7e-f5b4-5ef8-a997-51753cd8424b
-- title:
--   Coordinating Boundaries library, part 132
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SLP.Facts` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_131`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_78.hex_88.Def_CB_131

section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
variable (x : SIn) (dg : DagF)
def sumY (V : Key → ℝ) : ℝ :=
  ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map (fun k => V (yK j k))).sum)).sum
structure Facts (V : Key → ℝ) : Prop where
  nn : ∀ key ∈ keys x dg, 0 ≤ V key
  job : ∀ j < nX x, ((List.range (lenX x)).map (fun k => V (yK j k))).sum ≤ 1
  den1 : (((mX x * ΔX x * lenX x * qX x : ℕ) : ℤ) : ℝ) ≤ sumY x V
  den2 : (((KX x * nsX x * qX x ^ 8 : ℕ) : ℤ) : ℝ) ≤ sumY x V
  epi : ∀ j < nX x, ∀ k < lenX x, ∀ l < min (hX x + 1) (fuelX x),
    2 * (l : ℝ) * hX x * V (yK j k) - (hX x : ℝ) ^ 2 * V (tK j k) ≤ (l : ℝ) ^ 2
  norm : ∀ c < ncX x, ∀ k < lenX x, ((stl x c k).map (fun A => V (pK c k A))).sum = 1
  lab : ∀ c < ncX x, ∀ j < nX x, ∀ k < lenX x, ((arcsCK x dg c k).map (fun key =>
    (if key.2.1.getD 5 0 = j + 1 then (1 : ℝ) else 0) * V key)).sum = V (yK j k)
  root : ∀ c < ncX x, ∀ k < lenX x, ∀ A ∈ stl x c k, V (pK c k A) = ((arcsK x dg c k A).map (fun key =>
    (if key.2.1.getD 3 0 = 0 then (1 : ℝ) else 0) * V key)).sum
  cons : ∀ c < ncX x, ∀ k < lenX x, ∀ A ∈ stl x c k, ∀ v ∈ nodes (dagOf x dg c k A),
    ((arcsK x dg c k A).map (fun key =>
      ((if key.2.1.getD 4 0 = v then (1 : ℝ) else 0) - (if key.2.1.getD 3 0 = v then 1 else 0)) * V key)).sum = 0
  pn : ∀ c < ncX x, ∀ U ∈ Us (lenX x), ((tupS x c U).map (fun As => V (πK c U As))).sum = 1
  pm : ∀ c < ncX x, ∀ U ∈ Us (lenX x), ∀ W ∈ subs (lenX x) U, ∀ Ds ∈ tupS x c W,
    ((tupS x c U).map (fun As => (if restr U W As = Ds then (1 : ℝ) else 0) * V (πK c U As))).sum = V (πK c W Ds)
  ps : ∀ c < ncX x, ∀ B < lenX x, ∀ A ∈ stl x c B, V (πK c [B] [A]) = V (pK c B A)
theorem sg_eq (X a : ℝ) : (∀ s ∈ sgns, (s : ℝ) * X ≤ s * a) ↔ X = a := by
  simp only [sgns, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, h2⟩; push_cast at h1 h2; linarith
  · rintro rfl; simp
theorem mem_subs (len : ℕ) (U W : List ℕ) : W ∈ subs len U ↔ W ∈ Us len ∧ W ≠ U ∧ ∀ b ∈ W, b ∈ U := by
  simp [subs, List.all_eq_true]
theorem facts_iff (V : Key → ℝ) : SatF x dg V ↔ Facts x dg V := by
  constructor
  · rintro ⟨hnn, hjob, hden, hepi, hnorm, hlab, hroot, hcons, hpn, hpm, hps⟩
    refine ⟨hnn, fun j hj => ?_, ?_, ?_, fun j hj k hk l hl => ?_, fun c hc k hk => ?_,
      fun c hc j hj k hk => ?_, fun c hc k hk A hA => ?_, fun c hc k hk A hA v hv => ?_,
      fun c hc U hU => ?_, fun c hc U hU W hW Ds hDs => ?_, fun c hc B hB A hA => ?_⟩
    · have := hjob j (by simpa [dJob] using hj)
      rwa [RS_job x dg V hj] at this
    · have := hden (-((mX x * ΔX x * lenX x * qX x : ℕ) : ℤ)) (by simp [dDen])
      rw [RS_den] at this; unfold sumY; push_cast at this ⊢; linarith
    · have := hden (-((KX x * nsX x * qX x ^ 8 : ℕ) : ℤ)) (by simp [dDen])
      rw [RS_den] at this; unfold sumY; push_cast at this ⊢; linarith
    · have := hepi (j, k, l, hX x) (by
        simp only [dEpi, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨j, hj, k, hk, l, hl, rfl⟩)
      rw [RS_epi x dg V hj hk] at this; push_cast at this; exact this
    · rw [← sg_eq]
      intro s hs
      have := hnorm (s, c, k) (by simp only [dNorm, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, k, hk, rfl⟩)
      rw [RS_norm x dg V hc hk] at this; simpa using this
    · rw [← sub_eq_zero, ← sg_eq]
      intro s hs
      have := hlab (s, c, j, k) (by simp only [dLab, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, j, hj, k, hk, rfl⟩)
      rw [RS_lab x dg V hc hj hk] at this; simpa using this
    · rw [← sub_eq_zero, ← sg_eq]
      intro s hs
      have := hroot (s, c, k, A) (by simp only [dRoot, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, k, hk, A, hA, rfl⟩)
      rw [RS_root x dg V hc hk hA] at this; simpa using this
    · rw [← sg_eq]
      intro s hs
      have := hcons (s, c, k, A, v) (by simp only [dCons, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, k, hk, A, hA, v, hv, rfl⟩)
      rw [RS_cons x dg V hc hk hA] at this; simpa using this
    · rw [← sg_eq]
      intro s hs
      have := hpn (s, c, U) (by simp only [dPN, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, U, hU, rfl⟩)
      rw [RS_PN x dg V hc hU] at this; simpa using this
    · obtain ⟨hWU, hne, -⟩ := (mem_subs _ _ _).1 hW
      rw [← sub_eq_zero, ← sg_eq]
      intro s hs
      have := hpm (s, c, U, W, Ds) (by simp only [dPM, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, U, hU, W, hW, Ds, hDs, rfl⟩)
      rw [RS_PM x dg V hc hU hWU hne hDs] at this; simpa using this
    · rw [← sub_eq_zero, ← sg_eq]
      intro s hs
      have := hps (s, c, B, A) (by simp only [dPS, List.mem_flatMap, List.mem_map, List.mem_range]; exact ⟨s, hs, c, hc, B, hB, A, hA, rfl⟩)
      rw [RS_PS x dg V hc hB hA] at this; simpa using this
  · intro h
    refine ⟨h.nn, fun j hj => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_,
      fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩
    · have hj' : j < nX x := by simpa [dJob] using hj
      rw [RS_job x dg V hj']; exact_mod_cast h.job j hj'
    · simp only [dDen, List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [RS_den]
      have h1 := h.den1; have h2 := h.den2
      unfold sumY at h1 h2
      rcases hd with rfl | rfl <;> push_cast at h1 h2 ⊢ <;> linarith
    · simp only [dEpi, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨j, hj, k, hk, l, hl, rfl⟩ := hd
      rw [RS_epi x dg V hj hk]
      have := h.epi j hj k hk l hl
      push_cast; exact this
    · simp only [dNorm, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, k, hk, rfl⟩ := hd
      rw [RS_norm x dg V hc hk]
      have := (sg_eq _ _).2 (h.norm c hc k hk) s hs
      simpa using this
    · simp only [dLab, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, j, hj, k, hk, rfl⟩ := hd
      rw [RS_lab x dg V hc hj hk]
      have := (sg_eq _ _).2 (sub_eq_zero.2 (h.lab c hc j hj k hk)) s hs
      simpa using this
    · simp only [dRoot, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, k, hk, A, hA, rfl⟩ := hd
      rw [RS_root x dg V hc hk hA]
      have := (sg_eq _ _).2 (sub_eq_zero.2 (h.root c hc k hk A hA)) s hs
      simpa using this
    · simp only [dCons, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, k, hk, A, hA, v, hv, rfl⟩ := hd
      rw [RS_cons x dg V hc hk hA]
      have := (sg_eq _ _).2 (h.cons c hc k hk A hA v hv) s hs
      simpa using this
    · simp only [dPN, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, U, hU, rfl⟩ := hd
      rw [RS_PN x dg V hc hU]
      have := (sg_eq _ _).2 (h.pn c hc U hU) s hs
      simpa using this
    · simp only [dPM, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, U, hU, W, hW, Ds, hDs, rfl⟩ := hd
      obtain ⟨hWU, hne, -⟩ := (mem_subs _ _ _).1 hW
      rw [RS_PM x dg V hc hU hWU hne hDs]
      have := (sg_eq _ _).2 (sub_eq_zero.2 (h.pm c hc U hU W hW Ds hDs)) s hs
      simpa using this
    · simp only [dPS, List.mem_flatMap, List.mem_map, List.mem_range] at hd
      obtain ⟨s, hs, c, hc, B, hB, A, hA, rfl⟩ := hd
      rw [RS_PS x dg V hc hB hA]
      have := (sg_eq _ _).2 (sub_eq_zero.2 (h.ps c hc B hB A hA)) s hs
      simpa using this
theorem obj_eq (V : Key → ℝ) : RS x dg V (cObj (qX x)) =
    (qX x : ℝ) * sumY x V -
      ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map (fun k => V (tK j k))).sum)).sum := by
  rw [RS_obj]; rfl
end CoordBoundaries.Throughput.SLP
end


