-- Prove2me | Definitions.hex_8d.hex_18.Def_CB_210
-- name    : CB_210
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:51.317192+00:00
-- url     : https://prove2.me/theorems/8d180177-ba39-5a3e-988e-e4847523bfe9
-- title:
--   Coordinating Boundaries library, part 210
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SLP.Facts`, `Solutions.SLP.Sound1`, `Solutions.SLP.Sound2`, `Solutions.SLP.Sound3`, `Solutions.SLP.Compl1`, `Solutions.SLP.Compl2`, `Solutions.SLP.Compl3`, `Solutions.SLP.Final1`, `Solutions.SLP.Final2`, `Solutions.SLP.Final3`, `Solutions.SLP.Final4`, `Solutions.SLP.Main`, `Stub:CoordBoundaries.Throughput.M2.exists_stageLP` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_131`, `Definitions.Def_CB_60`, `Definitions.Def_CB_215`, `Definitions.Def_CB_213`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_78.hex_88.Def_CB_131
import Definitions.hex_d9.hex_3e.Def_Complexitylib_0ebd467_Foundations_Data_List_EraseDupsBy
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_40.hex_02.Def_CB_215
import Definitions.hex_ce.hex_bf.Def_CB_213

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

section
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem mem_nodes (G : List Arc) (v : ℕ) :
    v ∈ nodes G ↔ (v ∈ G.map (·.1) ∨ v ∈ G.map (·.2.1)) ∧ v ≠ 0 ∧ v ≠ (G.map fun a => a.2.1).foldr max 0 := by
  unfold nodes
  rw [List.mem_filter, List.mem_eraseDupsBy_eq, List.mem_append]
  simp
theorem lsum_ite {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (g : α → ℝ) :
    (l.map (fun a => (if p a then (1 : ℝ) else 0) * g a)).sum = (l.map (fun a => if p a then g a else 0)).sum := by
  congr 1; apply List.map_congr_left; intro a _; split_ifs <;> simp
theorem labC_eq (o : Option ℕ) (j : ℕ) : labC o = j + 1 ↔ o = some j := by
  cases o <;> simp [labC]
variable (x : SIn) (dg : DagF) (sol : List (ℕ × ℕ))
noncomputable abbrev Vs : Key → ℝ := valR x dg (LPS.toQ sol)
def wsOf (c k : ℕ) (A : List ℕ) : List (ℕ × ℕ) := (arcsK x dg c k A).map (solV (keys x dg) sol)
def Wof (c k : ℕ) (A : List ℕ) : WDag := withW (dagOf x dg c k A) (wsOf x dg sol c k A)
theorem wsOf_length (c k : ℕ) (A : List ℕ) : (wsOf x dg sol c k A).length = (dagOf x dg c k A).length := by
  simp [wsOf, arcsK]
theorem wsOf_getD (c k : ℕ) (A : List ℕ) (e : ℕ) (he : e < (dagOf x dg c k A).length) :
    qOf ((wsOf x dg sol c k A).getD e (0, 1)) =
      Vs x dg sol (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) := by
  rw [List.getD_eq_getElem _ _ (by rw [wsOf_length]; exact he)]
  simp only [wsOf, arcsK, List.getElem_map, List.getElem_range]
  exact qOf_solV x dg sol _
theorem arcsK_sum {M : Type} [AddCommMonoid M] (c k : ℕ) (A : List ℕ) (g : Key → M) :
    ((arcsK x dg c k A).map g).sum =
      ∑ e ∈ Finset.range (dagOf x dg c k A).length, g (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) := by
  unfold arcsK
  rw [List.map_map, lsum_range]
  rfl
theorem sumW_Wof (c k : ℕ) (A : List ℕ) (p : Arc → Prop) [DecidablePred p] :
    (∑ e ∈ Finset.range (dagOf x dg c k A).length,
      if p ((dagOf x dg c k A).getD e (0, 0, none)) then qOf ((wsOf x dg sol c k A).getD e (0, 1)) else 0) =
    ∑ e ∈ Finset.range (dagOf x dg c k A).length,
      if p ((dagOf x dg c k A).getD e (0, 0, none)) then
        Vs x dg sol (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) else 0 := by
  refine Finset.sum_congr rfl fun e he => ?_
  rw [wsOf_getD x dg sol c k A e (Finset.mem_range.1 he)]
theorem outW_Wof (c k : ℕ) (A : List ℕ) (v : ℕ) :
    outW (Wof x dg sol c k A) v = ∑ e ∈ Finset.range (dagOf x dg c k A).length,
      if ((dagOf x dg c k A).getD e (0, 0, none)).1 = v then
        Vs x dg sol (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) else 0 := by
  unfold Wof
  rw [outW_withW _ _ (wsOf_length x dg sol c k A), sumW_Wof x dg sol c k A (fun a => a.1 = v)]
theorem inW_Wof (c k : ℕ) (A : List ℕ) (v : ℕ) :
    inW (Wof x dg sol c k A) v = ∑ e ∈ Finset.range (dagOf x dg c k A).length,
      if ((dagOf x dg c k A).getD e (0, 0, none)).2.1 = v then
        Vs x dg sol (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) else 0 := by
  unfold Wof
  rw [inW_withW _ _ (wsOf_length x dg sol c k A), sumW_Wof x dg sol c k A (fun a => a.2.1 = v)]
theorem labW_Wof (c k : ℕ) (A : List ℕ) (j : ℕ) :
    labW (Wof x dg sol c k A) j = ∑ e ∈ Finset.range (dagOf x dg c k A).length,
      if ((dagOf x dg c k A).getD e (0, 0, none)).2.2 = some j then
        Vs x dg sol (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) else 0 := by
  unfold Wof
  rw [labW_withW _ _ (wsOf_length x dg sol c k A), sumW_Wof x dg sol c k A (fun a => a.2.2 = some j)]
variable (hF : Facts x dg (Vs x dg sol))
include hF
theorem root_Wof {c k : ℕ} (hc : c < ncX x) (hk : k < lenX x) {A : List ℕ} (hA : A ∈ stl x c k) :
    outW (Wof x dg sol c k A) 0 = Vs x dg sol (pK c k A) := by
  rw [hF.root c hc k hk A hA, lsum_ite, arcsK_sum, outW_Wof]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [fK]
theorem lab_Wof {c j k : ℕ} (hc : c < ncX x) (hj : j < nX x) (hk : k < lenX x) :
    ((stl x c k).map (fun A => labW (Wof x dg sol c k A) j)).sum = Vs x dg sol (yK j k) := by
  rw [← hF.lab c hc j hj k hk, lsum_ite]
  unfold arcsCK
  rw [lsum_flatMap]
  congr 1
  apply List.map_congr_left
  intro A _
  rw [arcsK_sum, labW_Wof]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [fK, List.getD_cons_succ, List.getD_cons_zero, labC_eq]
theorem flow_Wof {c k : ℕ} (hc : c < ncX x) (hk : k < lenX x) {A : List ℕ} (hA : A ∈ stl x c k)
    (harc : ∀ a ∈ dagOf x dg c k A, a.1 < a.2.1) : FlowOK (Wof x dg sol c k A) := by
  refine ⟨fun a ha => harc _ (mem_withW _ _ a ha), fun v hv0 hvt => ?_⟩
  rw [Wof, topNode_withW _ _ (wsOf_length x dg sol c k A)] at hvt
  rw [inW_Wof, outW_Wof]
  by_cases hv : v ∈ nodes (dagOf x dg c k A)
  · have h := hF.cons c hc k hk A hA v hv
    rw [arcsK_sum] at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h
    simp only [fK, List.getD_cons_succ, List.getD_cons_zero]
    split_ifs <;> ring
  · rw [mem_nodes] at hv
    have hv' : v ∉ (dagOf x dg c k A).map (·.1) ∧ v ∉ (dagOf x dg c k A).map (·.2.1) := by
      by_contra h; push Not at h
      exact hv ⟨by tauto, hv0, hvt⟩
    have hz : ∀ e ∈ Finset.range (dagOf x dg c k A).length,
        ((dagOf x dg c k A).getD e (0, 0, none)).1 ≠ v ∧ ((dagOf x dg c k A).getD e (0, 0, none)).2.1 ≠ v := by
      intro e he
      have hmem : (dagOf x dg c k A).getD e (0, 0, none) ∈ dagOf x dg c k A := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 he)]; exact List.getElem_mem _
      exact ⟨fun h => hv'.1 (List.mem_map.2 ⟨_, hmem, h⟩), fun h => hv'.2 (List.mem_map.2 ⟨_, hmem, h⟩)⟩
    rw [Finset.sum_eq_zero (fun e he => if_neg (hz e he).2), Finset.sum_eq_zero (fun e he => if_neg (hz e he).1)]
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
def DagSpec (I : Instance) (P : Partition I.T) (K : ℕ) (ρs : List (List ℕ)) (G : List Arc)
    (hl al : List ℕ) (k : Fin P.len) : Prop :=
  (∀ a ∈ G, a.1 < a.2.1 ∧ ∀ j, a.2.2 = some j → j < I.n) ∧
  (∀ ws : List (ℕ × ℕ), ws.length = G.length → FlowOK (withW G ws) →
    0 < outW (withW G ws) 0 →
    (∀ C, walkLaw I.n (withW G ws) C ≠ 0 →
      C ∈ P.configs K k ∧ C ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs C) ∧
    ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
      walkLaw I.n (withW G ws) C = labW (withW G ws) j / outW (withW G ws) 0) ∧
  ∀ C ∈ P.configs K k, C ∩ jobsF I.n hl = jobsF I.n al → Colorful ρs C →
    ∃ g : List ℕ, g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
      outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
      ∀ j : Fin I.n, labW (withW G (g.map fun x => (x, 1))) j = if j ∈ C then 1 else 0
theorem sum_swap {α β : Type} (l : List α) (s : Finset β) (f : α → β → ℝ) :
    ∑ C ∈ s, (l.map (fun a => f a C)).sum = (l.map (fun a => ∑ C ∈ s, f a C)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]
theorem lsum_single {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (a : α) (ha : a ∈ l) (f : α → ℝ) :
    (l.map (fun b => if b = a then f b else 0)).sum = f a := by
  rw [← List.sum_toFinset _ hl, Finset.sum_ite_eq']
  simp [ha]
theorem lsum_nonneg {α : Type} (l : List α) (f : α → ℝ) (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum :=
  List.sum_nonneg (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact h a ha)
theorem lookup_graph {α β : Type} [BEq α] [LawfulBEq α] (g : α → β) :
    ∀ (M : List α) (k : α), (M.map (fun m => (m, g m))).lookup k = if k ∈ M then some (g k) else none
  | [], k => by simp
  | m :: M, k => by
    simp only [List.map_cons, List.lookup, List.mem_cons]
    by_cases h : k = m
    · subst h; simp
    · have : (k == m) = false := by simpa using h
      rw [this]; simp only [h, false_or]; exact lookup_graph g M k
section Wrap
variable (x : SIn) (n : ℕ) (hn : nX x = n)
include hn
theorem stl_canon' (c k : ℕ) (A : List ℕ) (hA : A ∈ stl x c k) : Canon n A := by
  subst hn; exact stl_canon x c k A hA
theorem jobsF_canon' (c k : ℕ) : jobsF n (canon x c k) = jobsF n (hAt x c k) := by
  subst hn; exact jobsF_canon x c k
theorem stl_sub' (c k : ℕ) (A : List ℕ) (hA : A ∈ stl x c k) : jobsF n A ⊆ jobsF n (hAt x c k) := by
  subst hn; exact stl_sub x c k A hA
theorem stl_complete' (c k : ℕ) (hf : 2 ^ (canon x c k).length ≤ fuelX x) (S : Finset (Fin n))
    (hS : S ⊆ jobsF n (hAt x c k)) : jl S ∈ stl x c k := by
  subst hn
  obtain ⟨A, hA, rfl⟩ := stl_complete x c k hf S hS
  rwa [jl_jobsF (stl_canon x c k A hA)]
end Wrap
variable {I : Instance} {P : Partition I.T} (K : ℕ) (ρs : List (List ℕ))
  (x : SIn) (dg : DagF) (sol : List (ℕ × ℕ))
  (hF : Facts x dg (Vs x dg sol)) (hn : nX x = I.n) (hlen : lenX x = P.len)
  (hD : ∀ c < ncX x, ∀ k : Fin P.len, ∀ A ∈ stl x c k,
    DagSpec I P K ρs (dagOf x dg c k A) (canon x c k) A k)
  (hfuel : ∀ c < ncX x, ∀ k < lenX x, 2 ^ (canon x c k).length ≤ fuelX x)
  (hcps : ∀ c < ncX x, ((cps x).getD c []).length = P.len)
theorem dc_states (c : ℕ) (k : ℕ) (hk : k < lenX x) :
    (decodeC x dg sol c).2.2.1.getD k [] =
      (stl x c k).map (fun A => (A, solV (keys x dg) sol (pK c k A), Wof x dg sol c k A)) := by
  unfold decodeC
  simp only
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp [Wof, wsOf]
include hlen in
theorem xOf_eq (c : ℕ) (k : Fin P.len) (C : Finset (Fin I.n)) :
    xOf (I := I) (P := P) (decodeC x dg sol c) k C =
      ((stl x c k).map (fun A => Vs x dg sol (pK c k A) * walkLaw I.n (Wof x dg sol c k A) C)).sum := by
  unfold xOf
  rw [dc_states x dg sol c k (by rw [hlen]; exact k.2), List.map_map]
  congr 1; apply List.map_congr_left; intro A _
  simp only [Function.comp, qOf_solV]
include hn hlen in
theorem yOf_eq (c : ℕ) (j : Fin I.n) (k : Fin P.len) :
    yOf (I := I) (P := P) (decodeC x dg sol c) j k = Vs x dg sol (yK j k) := by
  have hj' : (j : ℕ) < nX x := by rw [hn]; exact j.2
  have hk' : (k : ℕ) < lenX x := by rw [hlen]; exact k.2
  unfold yOf decodeC
  simp [hj', hk', qOf_solV]
theorem HOf_eq (c : ℕ) (k : Fin P.len) :
    HOf (I := I) (P := P) (decodeC x dg sol c) k = jobsF I.n (hAt x c k) := rfl
include hF hn hlen hD
theorem state_facts {c : ℕ} (hc : c < ncX x) (k : Fin P.len) {A : List ℕ} (hA : A ∈ stl x c k) :
    let p := Vs x dg sol (pK c k A)
    let W := Wof x dg sol c k A
    0 ≤ p ∧ FlowOK W ∧ outW W 0 = p ∧ (∀ a ∈ W, ∀ j, a.2.2.1 = some j → j < I.n) ∧
    (∀ C, p * walkLaw I.n W C ≠ 0 →
      C ∈ P.configs K k ∧ C ∩ jobsF I.n (hAt x c k) = jobsF I.n A ∧ Colorful ρs C) ∧
    (∀ S : Finset (Finset (Fin I.n)), (∀ C, C ∈ P.configs K k → C ∩ jobsF I.n (hAt x c k) = jobsF I.n A →
      Colorful ρs C → C ∈ S) → ∑ C ∈ S, p * walkLaw I.n W C = p) ∧
    (∀ j : Fin I.n, ∑ C ∈ (P.configs K k).filter (fun C => j ∈ C), p * walkLaw I.n W C = labW W j) ∧
    (0 < p → (∀ C, walkLaw I.n W C ≠ 0 → C ∈ P.configs K k ∧ C ∩ jobsF I.n (hAt x c k) = jobsF I.n A) ∧
      ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
        walkLaw I.n W C = labW W j / p) := by
  intro p W
  have hk : (k : ℕ) < lenX x := by rw [hlen]; exact k.2
  obtain ⟨harc, hsnd, -⟩ := hD c hc k A hA
  have hp0 : 0 ≤ p := hF.nn _ (pK_mem x dg hc hk hA)
  have hfl : FlowOK W := flow_Wof x dg sol hF hc hk hA (fun a ha => (harc a ha).1)
  have hroot : outW W 0 = p := root_Wof x dg sol hF hc hk hA
  have hlab : ∀ a ∈ W, ∀ j, a.2.2.1 = some j → j < I.n := fun a ha j hj =>
    (harc _ (mem_withW _ _ a ha)).2 j hj
  have hsp : 0 < p → (∀ C, walkLaw I.n W C ≠ 0 →
      C ∈ P.configs K k ∧ C ∩ jobsF I.n (hAt x c k) = jobsF I.n A ∧ Colorful ρs C) ∧
      ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
        walkLaw I.n W C = labW W j / p := by
    intro hp
    have := hsnd (wsOf x dg sol c k A) (wsOf_length x dg sol c k A) hfl (by rw [← hroot] at hp; exact hp)
    rw [← jobsF_canon' x I.n hn c k]
    refine ⟨this.1, fun j => ?_⟩
    have h2 := this.2 j
    rw [show outW (withW (dagOf x dg c k A) (wsOf x dg sol c k A)) 0 = p from hroot] at h2
    exact h2
  refine ⟨hp0, hfl, hroot, hlab, fun C hC => ?_, fun S hS => ?_, fun j => ?_, fun hp => ?_⟩
  · have hp : 0 < p := lt_of_le_of_ne hp0 (fun h => hC (by rw [← h]; ring))
    exact (hsp hp).1 C (fun h => hC (by rw [h]; ring))
  · rcases eq_or_lt_of_le hp0 with h | hp
    · rw [← h]; simp
    · rw [← Finset.mul_sum, walkLaw_sum_on I.n W S (fun C hC => by
        obtain ⟨h1, h2, h3⟩ := (hsp hp).1 C hC; exact hS C h1 h2 h3), mul_one]
  · rcases eq_or_lt_of_le hp0 with h | hp
    · rw [← h, labW_zero W hfl (by rw [hroot, ← h])]; simp
    · rw [← Finset.mul_sum]
      have e : ∑ C ∈ (P.configs K k).filter (fun C => j ∈ C), walkLaw I.n W C =
          ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C), walkLaw I.n W C := by
        apply Finset.sum_subset
        · intro C hC; simp only [Finset.mem_filter] at hC ⊢; exact ⟨Finset.mem_univ _, hC.2⟩
        · intro C hC hC'
          by_contra h
          apply hC'
          simp only [Finset.mem_filter] at hC ⊢
          exact ⟨((hsp hp).1 C h).1, hC.2⟩
      rw [e, (hsp hp).2 j]; field_simp
  · exact ⟨fun C hC => ⟨((hsp hp).1 C hC).1, ((hsp hp).1 C hC).2.1⟩, (hsp hp).2⟩
theorem copy_isCopy {c : ℕ} (hc : c < ncX x) :
    P.IsCopy K (yOf (decodeC x dg sol c)) (xOf (decodeC x dg sol c)) ∧
      SuppD ρs (xOf (I := I) (P := P) (decodeC x dg sol c)) := by
  have hk : ∀ k : Fin P.len, (k : ℕ) < lenX x := fun k => by rw [hlen]; exact k.2
  refine ⟨⟨fun k C => ?_, fun k C hC => ?_, fun k => ?_, fun j k => ?_⟩, fun k C hC => ?_⟩
  · rw [xOf_eq x dg sol hlen]
    refine lsum_nonneg _ _ fun A hA => ?_
    exact mul_nonneg (state_facts K ρs x dg sol hF hn hlen hD hc k hA).1 (walkLaw_nonneg _ _ _)
  · rw [xOf_eq x dg sol hlen]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hy
    by_contra h
    exact hC ((state_facts K ρs x dg sol hF hn hlen hD hc k hA).2.2.2.2.1 C h).1
  · simp only [xOf_eq x dg sol hlen]
    rw [sum_swap, ← hF.norm c hc k (hk k)]
    congr 1; apply List.map_congr_left; intro A hA
    exact (state_facts K ρs x dg sol hF hn hlen hD hc k hA).2.2.2.2.2.1 _ (fun C h1 _ _ => h1)
  · simp only [xOf_eq x dg sol hlen]
    rw [sum_swap, yOf_eq x dg sol hn hlen, ← lab_Wof x dg sol hF hc (by rw [hn]; exact j.2) (hk k)]
    congr 1; apply List.map_congr_left; intro A hA
    exact (state_facts K ρs x dg sol hF hn hlen hD hc k hA).2.2.2.2.2.2.1 j
  · rw [xOf_eq x dg sol hlen]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hy
    by_contra h
    exact hC ((state_facts K ρs x dg sol hF hn hlen hD hc k hA).2.2.2.2.1 C h).2.2
include hfuel in
theorem stateMass_eq {c : ℕ} (hc : c < ncX x) (k : Fin P.len) (A' : Finset (Fin I.n))
    (hA' : A' ⊆ jobsF I.n (hAt x c k)) :
    P.stateMassOf K (xOf (decodeC x dg sol c)) (HOf (decodeC x dg sol c)) k A' =
      Vs x dg sol (pK c k (jl A')) := by
  have hk : (k : ℕ) < lenX x := by rw [hlen]; exact k.2
  have hmem := stl_complete' x I.n hn c k (hfuel c hc k hk) A' hA'
  unfold Partition.stateMassOf
  simp only [xOf_eq x dg sol hlen]
  rw [sum_swap]
  rw [← lsum_single (stl x c k) (stl_nodup x c k) (jl A') hmem (fun A => Vs x dg sol (pK c k A))]
  congr 1; apply List.map_congr_left; intro A hA
  have hsf := state_facts K ρs x dg sol hF hn hlen hD hc k hA
  by_cases h : A = jl A'
  · subst h
    rw [if_pos rfl]
    refine hsf.2.2.2.2.2.1 _ fun C h1 h2 _ => ?_
    simp only [Finset.mem_filter]
    exact ⟨h1, by rw [HOf_eq, h2, jobsF_jl]⟩
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun C hC => ?_
    by_contra hne
    obtain ⟨-, h2, -⟩ := hsf.2.2.2.2.1 C hne
    simp only [Finset.mem_filter] at hC
    apply h
    rw [HOf_eq] at hC
    rw [← jl_jobsF (stl_canon' x I.n hn c k A hA), ← h2, hC.2]
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem fin_sum_range (n : ℕ) (f : ℕ → ℝ) : ∑ k : Fin n, f k = ((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range f n, lsum_range]
theorem sort_tl {I : Instance} {P : Partition I.T} (U : Finset (Fin P.len)) (C : Tuple I P) :
    (U.sort (· ≤ ·)).map (fun B => jl (C B)) = tl U C := by
  unfold tl sl
  rw [List.map_map]
  apply List.map_congr_left
  intro B _
  simp [atB]
variable {I : Instance} {P : Partition I.T} (K : ℕ) (ρs : List (List ℕ))
  (x : SIn) (dg : DagF) (sol : List (ℕ × ℕ))
  (hF : Facts x dg (Vs x dg sol)) (hn : nX x = I.n) (hlen : lenX x = P.len)
  (hD : ∀ c < ncX x, ∀ k : Fin P.len, ∀ A ∈ stl x c k,
    DagSpec I P K ρs (dagOf x dg c k A) (canon x c k) A k)
  (hfuel : ∀ c < ncX x, ∀ k < lenX x, 2 ^ (canon x c k).length ≤ fuelX x)
  (hcps : ∀ c < ncX x, ((cps x).getD c []).length = P.len)
theorem Vs_nonneg (key : Key) : 0 ≤ Vs x dg sol key := by
  have h : 0 ≤ valQ (keys x dg) (LPS.toQ sol) key := valQ_nonneg _ _ (fun v hv => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  unfold Vs valR
  exact_mod_cast h
include hlen in
theorem piOf_eq (c : ℕ) :
    piOf (I := I) (P := P) (decodeC x dg sol c) = piF (stl x c) (fun U As => Vs x dg sol (πK c U As)) := by
  funext U C
  have eM : (decodeC x dg sol c).2.2.2 = ((Us (lenX x)).flatMap (fun U => (tupS x c U).map (fun As => (U, As)))).map
      (fun m => (m, solV (keys x dg) sol (πK c m.1 m.2))) := by
    simp only [decodeC, List.map_flatMap, List.map_map]
    rfl
  unfold piOf piF
  rw [eM, lookup_graph, sort_tl]
  have hmem : ((U.sort (· ≤ ·)).map Fin.val, tl U C) ∈
      (Us (lenX x)).flatMap (fun U => (tupS x c U).map (fun As => (U, As))) ↔
      sl U ∈ Us P.len ∧ tl U C ∈ tupT (stl x c) (sl U) := by
    rw [show Us (lenX x) = Us P.len by rw [hlen]]; simp [sl, tupS, tupT]
  by_cases hv : ∀ B, B ∉ U → C B = ∅
  · rw [if_pos hv]
    by_cases hm : sl U ∈ Us P.len ∧ tl U C ∈ tupT (stl x c) (sl U)
    · rw [if_pos (hmem.2 hm), if_pos ⟨hv, hm⟩]
      simp only [qOf_solV]; rfl
    · rw [if_neg (fun h => hm (hmem.1 h)), if_neg (fun h => hm h.2)]
  · rw [if_neg hv, if_neg (fun h => hv h.1)]
include hF hn hlen hD hfuel
theorem copy_consistent {c : ℕ} (hc : c < ncX x) :
    Consistent (fun B => (HOf (I := I) (P := P) (decodeC x dg sol c) B).powerset)
      (P.stateMassOf K (xOf (decodeC x dg sol c)) (HOf (decodeC x dg sol c)))
      (piOf (decodeC x dg sol c)) := by
  have hk : ∀ k : Fin P.len, (k : ℕ) < lenX x := fun k => by rw [hlen]; exact k.2
  rw [piOf_eq x dg sol hlen]
  have hSt : ∀ (B : Fin P.len) (A : Finset (Fin I.n)),
      A ∈ (HOf (I := I) (P := P) (decodeC x dg sol c) B).powerset ↔ jl A ∈ stl x c B := by
    intro B A
    rw [Finset.mem_powerset, HOf_eq]
    constructor
    · exact fun h => stl_complete' x I.n hn c B (hfuel c hc B (hk B)) A h
    · intro h
      have := stl_sub' x I.n hn c B _ h
      rwa [jobsF_jl] at this
  refine consistent_of_rows (stl x c) _ (fun b A hA => stl_canon' x I.n hn c b A hA) hSt
    (fun b => stl_nodup x c b) _ _ (fun U As => ?_) (fun U hU => ?_)
    (fun U hU W hW hne hsub Ds hDs => ?_) (fun B A hA => ?_)
  · exact Vs_nonneg x dg sol _
  · exact hF.pn c hc U (by rw [hlen]; exact hU)
  · have := hF.pm c hc U (by rw [hlen]; exact hU) W ((mem_subs _ _ _).2 ⟨by rw [hlen]; exact hW, hne, hsub⟩) Ds hDs
    rw [lsum_ite] at this
    exact this
  · rw [stateMass_eq K ρs x dg sol hF hn hlen hD hfuel hc B A ((hSt B A).1 hA |> fun h => by
      have := stl_sub' x I.n hn c B _ h; rwa [jobsF_jl] at this)]
    exact hF.ps c hc B (hk B) _ ((hSt B A).1 hA)
include hcps in
theorem copy_blkOK {c : ℕ} (hc : c < ncX x) : BlkOK I P K (decodeC x dg sol c) := by
  have hk : ∀ k : Fin P.len, (k : ℕ) < lenX x := fun k => by rw [hlen]; exact k.2
  refine ⟨by simp [decodeC, hn], fun row hrow => ?_, hcps c hc, by simp [decodeC, hlen], fun k => ?_⟩
  · simp only [decodeC, List.mem_map, List.mem_range] at hrow
    obtain ⟨j, -, rfl⟩ := hrow
    simp [hlen]
  rw [dc_states x dg sol c k (hk k)]
  refine ⟨fun st hst => ?_, ?_, fun A => ?_, fun st hst => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hst
    exact (jl_jobsF (stl_canon' x I.n hn c k A hA)).symm
  · rw [List.map_map]
    refine List.Nodup.map_on (fun A hA B hB h => ?_) (stl_nodup x c k)
    exact jobsF_inj (stl_canon' x I.n hn c k A hA) (stl_canon' x I.n hn c k B hB) h
  · rw [HOf_eq]
    constructor
    · intro h
      exact ⟨_, List.mem_map_of_mem (stl_complete' x I.n hn c k (hfuel c hc k (hk k)) A h), jobsF_jl A⟩
    · rintro ⟨st, hst, rfl⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hst
      exact stl_sub' x I.n hn c k A hA
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hst
    have hsf := state_facts K ρs x dg sol hF hn hlen hD hc k hA
    simp only [qOf_solV]
    refine ⟨hsf.2.1, hsf.2.2.1.symm, hsf.2.2.2.1, fun hp => ?_⟩
    obtain ⟨h1, h2⟩ := hsf.2.2.2.2.2.2.2 hp
    exact ⟨fun C hC => by rw [HOf_eq]; exact h1 C hC, h2⟩
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
noncomputable def phiH (h : ℕ) (t : ℝ) : ℝ :=
  (Finset.range (h + 1)).sup' Finset.nonempty_range_add_one
    (fun ℓ => 2 * ((ℓ : ℝ) / h) * t - ((ℓ : ℝ) / h) ^ 2)
theorem phiH_nonneg (h : ℕ) (t : ℝ) : 0 ≤ phiH h t := by
  unfold phiH
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.2 (Nat.succ_pos h)))
  simp
theorem phiH_ge (h : ℕ) (t : ℝ) (l : ℕ) (hl : l ≤ h) :
    2 * (l : ℝ) * h * t - (h : ℝ) ^ 2 * phiH h t ≤ (l : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp
  · have hle : 2 * ((l : ℝ) / h) * t - ((l : ℝ) / h) ^ 2 ≤ phiH h t :=
      Finset.le_sup' (fun ℓ : ℕ => 2 * ((ℓ : ℝ) / h) * t - ((ℓ : ℝ) / h) ^ 2) (Finset.mem_range.2 (by omega))
    have hh : (0 : ℝ) < h := by exact_mod_cast hpos
    have := mul_le_mul_of_nonneg_left hle (le_of_lt (pow_pos hh 2))
    have e : (h : ℝ) ^ 2 * (2 * ((l : ℝ) / h) * t - ((l : ℝ) / h) ^ 2) = 2 * l * h * t - l ^ 2 := by
      field_simp
    linarith
theorem phiHat_eq {I : Instance} (P : Partition I.T) (q : ℕ) (y : Marg I P) :
    P.PhiHat q y = P.margF y - eta q * ∑ j, ∑ k, phiH (P.hGrid q) (y j k) := rfl
theorem hGrid_eq {I : Instance} (P : Partition I.T) (q : ℕ) (hq : 0 < q) :
    P.hGrid q = 400 * q * I.n * P.len := by
  unfold Partition.hGrid gammaP eta Partition.dy
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have : 4 * ((I.n * P.len : ℕ) : ℝ) / (1 / (q : ℝ) / 100) = ((400 * q * I.n * P.len : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, Nat.ceil_natCast]
def GoodG {n : ℕ} (G : List Arc) (C : Finset (Fin n)) (g : List ℕ) : Prop :=
  g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
    outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
    ∀ j : Fin n, labW (withW G (g.map fun x => (x, 1))) j = if j ∈ C then 1 else 0
noncomputable def gC {n : ℕ} (G : List Arc) (C : Finset (Fin n)) : List ℕ :=
  if h : ∃ g, GoodG G C g then Classical.choose h else []
theorem gC_good {n : ℕ} (G : List Arc) (C : Finset (Fin n)) (h : ∃ g, GoodG G C g) : GoodG G C (gC G C) := by
  unfold gC; rw [dif_pos h]; exact Classical.choose_spec h
theorem qOf_one (a : ℕ) : qOf (a, 1) = a := by simp [qOf]
theorem getD_map_one (g : List ℕ) (e : ℕ) : qOf ((g.map fun x => (x, 1)).getD e (0, 1)) = (g.getD e 0 : ℝ) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases g[e]? <;> simp [qOf]
variable {I : Instance} {P : Partition I.T} (K : ℕ) (ρs : List (List ℕ)) (q : ℕ)
  (x : SIn) (dg : DagF) (y : Marg I P)
  (xs : ℕ → Fin P.len → Finset (Fin I.n) → ℝ) (πs : ℕ → Finset (Fin P.len) → Tuple I P → ℝ)
def Hc (c : ℕ) : Fin P.len → Finset (Fin I.n) := fun B => jobsF I.n (hAt x c B)
noncomputable def filtC (c : ℕ) (k : Fin P.len) (A : List ℕ) : Finset (Finset (Fin I.n)) :=
  (P.configs K k).filter (fun C => C ∩ Hc (I := I) (P := P) x c k = jobsF I.n A ∧ Colorful ρs C)
noncomputable def zY (j k : ℕ) : ℝ := if h : j < I.n ∧ k < P.len then y ⟨j, h.1⟩ ⟨k, h.2⟩ else 0
noncomputable def zT (j k : ℕ) : ℝ :=
  if h : j < I.n ∧ k < P.len then phiH (P.hGrid q) (y ⟨j, h.1⟩ ⟨k, h.2⟩) else 0
noncomputable def zP (c k : ℕ) (A : List ℕ) : ℝ :=
  if h : k < P.len then P.stateMassOf K (xs c) (Hc x c) ⟨k, h⟩ (jobsF I.n A) else 0
noncomputable def zF (c k : ℕ) (A : List ℕ) (e : ℕ) : ℝ :=
  if h : k < P.len then ∑ C ∈ filtC (I := I) (P := P) K ρs x c ⟨k, h⟩ A,
    xs c ⟨k, h⟩ C * ((gC (dagOf x dg c k A) C).getD e 0 : ℝ) else 0
noncomputable def zPi (c : ℕ) (U : List ℕ) (As : List (List ℕ)) : ℝ := πs c (finU U) (tupOf U As)
noncomputable def zV (key : Key) : ℝ :=
  if key.1 = 0 then zY y (key.2.1.getD 0 0) (key.2.1.getD 1 0)
  else if key.1 = 1 then zT q y (key.2.1.getD 0 0) (key.2.1.getD 1 0)
  else if key.1 = 2 then zP K x xs (key.2.1.getD 0 0) (key.2.1.getD 1 0) (key.2.2.getD 0 [])
  else if key.1 = 3 then zF K ρs x dg xs (key.2.1.getD 0 0) (key.2.1.getD 1 0) (key.2.2.getD 0 []) (key.2.1.getD 2 0)
  else if key.1 = 4 then zPi πs (key.2.1.headD 0) key.2.1.tail key.2.2
  else 0
theorem zV_yK (j k : ℕ) : zV K ρs q x dg y xs πs (yK j k) = zY y j k := by simp [zV, yK]
theorem zV_tK (j k : ℕ) : zV K ρs q x dg y xs πs (tK j k) = zT q y j k := by simp [zV, tK]
theorem zV_pK (c k : ℕ) (A : List ℕ) : zV K ρs q x dg y xs πs (pK c k A) = zP K x xs c k A := by
  simp [zV, pK]
theorem zV_fK (c k : ℕ) (A : List ℕ) (e : ℕ) (a : Arc) :
    zV K ρs q x dg y xs πs (fK c k A e a) = zF K ρs x dg xs c k A e := by simp [zV, fK]
theorem zV_πK (c : ℕ) (U : List ℕ) (As : List (List ℕ)) :
    zV K ρs q x dg y xs πs (πK c U As) = zPi πs c U As := by simp [zV, πK]
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
variable {I : Instance} {P : Partition I.T} (K : ℕ) (ρs : List (List ℕ)) (q : ℕ)
  (x : SIn) (dg : DagF) (y : Marg I P)
  (xs : ℕ → Fin P.len → Finset (Fin I.n) → ℝ) (πs : ℕ → Finset (Fin P.len) → Tuple I P → ℝ)
  (hn : nX x = I.n) (hlen : lenX x = P.len)
  (hfuel : ∀ c < ncX x, ∀ k < lenX x, 2 ^ (canon x c k).length ≤ fuelX x)
include hn hlen hfuel in
theorem sum_stl {c : ℕ} (hc : c < ncX x) (k : Fin P.len) (f : Finset (Fin I.n) → ℝ) :
    ((stl x c k).map (fun A => f (jobsF I.n A))).sum = ∑ A' ∈ (Hc (P := P) x c k).powerset, f A' := by
  have hk : (k : ℕ) < lenX x := by rw [hlen]; exact k.2
  have hnd : ((stl x c k).map (jobsF I.n)).Nodup :=
    List.Nodup.map_on (fun A hA B hB h => jobsF_inj (stl_canon' x I.n hn c k A hA)
      (stl_canon' x I.n hn c k B hB) h) (stl_nodup x c k)
  have e0 : (stl x c k).map (fun A => f (jobsF I.n A)) = ((stl x c k).map (jobsF I.n)).map f := by
    rw [List.map_map]; rfl
  rw [e0, ← List.sum_toFinset _ hnd]
  congr 1
  ext A'
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_powerset, Hc]
  constructor
  · rintro ⟨A, hA, rfl⟩; exact stl_sub' x I.n hn c k A hA
  · intro h; exact ⟨_, stl_complete' x I.n hn c k (hfuel c hc k hk) A' h, jobsF_jl A'⟩
theorem fiber_sum (S : Finset (Finset (Fin I.n))) (H : Finset (Fin I.n)) (h : Finset (Fin I.n) → ℝ) :
    ∑ A' ∈ H.powerset, ∑ C ∈ S.filter (fun C => C ∩ H = A'), h C = ∑ C ∈ S, h C :=
  Finset.sum_fiberwise_of_maps_to (fun C _ => Finset.mem_powerset.2 Finset.inter_subset_right) h
theorem filt_sum {c : ℕ} (hS : SuppD ρs (xs c)) (k : Fin P.len) (A : List ℕ) (h : Finset (Fin I.n) → ℝ) :
    ∑ C ∈ filtC K ρs x c k A, xs c k C * h C =
      ∑ C ∈ (P.configs K k).filter (fun C => C ∩ Hc (P := P) x c k = jobsF I.n A), xs c k C * h C := by
  apply Finset.sum_subset
  · intro C hC; simp only [filtC, Finset.mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1⟩
  · intro C hC hC'
    simp only [filtC, Finset.mem_filter] at hC hC'
    have : ¬ Colorful ρs C := fun h => hC' ⟨hC.1, hC.2, h⟩
    rw [hS k C this, zero_mul]
theorem zF_sum (c : ℕ) (k : Fin P.len) (A : List ℕ) (p : Arc → Prop) [DecidablePred p] :
    ∑ e ∈ Finset.range (dagOf x dg c k A).length,
      (if p ((dagOf x dg c k A).getD e (0, 0, none)) then zF K ρs x dg xs c k A e else 0) =
    ∑ C ∈ filtC K ρs x c k A, xs c k C * ∑ e ∈ Finset.range (dagOf x dg c k A).length,
      (if p ((dagOf x dg c k A).getD e (0, 0, none)) then ((gC (dagOf x dg c k A) C).getD e 0 : ℝ) else 0) := by
  have e1 : ∀ e, (if p ((dagOf x dg c k A).getD e (0, 0, none)) then zF K ρs x dg xs c k A e else 0) =
      ∑ C ∈ filtC K ρs x c k A, (if p ((dagOf x dg c k A).getD e (0, 0, none)) then
        xs c k C * ((gC (dagOf x dg c k A) C).getD e 0 : ℝ) else 0) := by
    intro e
    unfold zF
    rw [dif_pos k.2]
    split_ifs <;> simp
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp
theorem sumW_g {n : ℕ} (G : List Arc) (C : Finset (Fin n)) (g : List ℕ) (hg : g.length = G.length)
    (p : Arc → Prop) [DecidablePred p] :
    (((withW G (g.map fun x => (x, 1))).filter fun a => decide (p (a.1, a.2.1, a.2.2.1))).map wOf).sum =
      ∑ e ∈ Finset.range G.length, (if p (G.getD e (0, 0, none)) then (g.getD e 0 : ℝ) else 0) := by
  rw [sumW_withW G _ (by simp [hg]) (fun a => decide (p a))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [decide_eq_true_eq]
  split_ifs
  · exact getD_map_one g e
  · rfl
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem ncX_pos (x : SIn) : 0 < ncX x := by
  unfold ncX cps; split_ifs <;> simp_all [List.length_pos_iff]
theorem outW_g (G : List Arc) (g : List ℕ) (hg : g.length = G.length) (v : ℕ) :
    outW (withW G (g.map fun x => (x, 1))) v =
      ∑ e ∈ Finset.range G.length, (if (G.getD e (0, 0, none)).1 = v then (g.getD e 0 : ℝ) else 0) := by
  rw [outW_withW _ _ (by simp [hg])]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · exact getD_map_one g e
  · rfl
theorem inW_g (G : List Arc) (g : List ℕ) (hg : g.length = G.length) (v : ℕ) :
    inW (withW G (g.map fun x => (x, 1))) v =
      ∑ e ∈ Finset.range G.length, (if (G.getD e (0, 0, none)).2.1 = v then (g.getD e 0 : ℝ) else 0) := by
  rw [inW_withW _ _ (by simp [hg])]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · exact getD_map_one g e
  · rfl
theorem labW_g (G : List Arc) (g : List ℕ) (hg : g.length = G.length) (j : ℕ) :
    labW (withW G (g.map fun x => (x, 1))) j =
      ∑ e ∈ Finset.range G.length, (if (G.getD e (0, 0, none)).2.2 = some j then (g.getD e 0 : ℝ) else 0) := by
  rw [labW_withW _ _ (by simp [hg])]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs
  · exact getD_map_one g e
  · rfl
variable {I : Instance} {P : Partition I.T} (K Δ : ℕ) (ρs : List (List ℕ)) (q : ℕ)
  (x : SIn) (dg : DagF) (y : Marg I P)
  (xs : ℕ → Fin P.len → Finset (Fin I.n) → ℝ) (πs : ℕ → Finset (Fin P.len) → Tuple I P → ℝ)
  (hn : nX x = I.n) (hlen : lenX x = P.len)
  (hfuel : ∀ c < ncX x, ∀ k < lenX x, 2 ^ (canon x c k).length ≤ fuelX x)
  (hD : ∀ c < ncX x, ∀ k : Fin P.len, ∀ A ∈ stl x c k,
    DagSpec I P K ρs (dagOf x dg c k A) (canon x c k) A k)
  (hcopy : ∀ c < ncX x, P.IsCopy K y (xs c) ∧ SuppD ρs (xs c) ∧
    Consistent (fun B => (Hc (P := P) x c B).powerset) (P.stateMassOf K (xs c) (Hc x c)) (πs c))
include hn hD in
theorem good_of_filt {c : ℕ} (hc : c < ncX x) (k : Fin P.len) {A : List ℕ} (hA : A ∈ stl x c k)
    {C : Finset (Fin I.n)} (hC : C ∈ filtC K ρs x c k A) : GoodG (dagOf x dg c k A) C (gC (dagOf x dg c k A) C) := by
  rw [filtC, Finset.mem_filter] at hC
  apply gC_good
  obtain ⟨g, h1, h2, h3, h4⟩ := (hD c hc k A hA).2.2 C hC.1 (by rw [jobsF_canon' x I.n hn]; exact hC.2.1) hC.2.2
  exact ⟨g, h1, h2, h3, h4⟩
theorem rowY (j : ℕ) (hj : j < I.n) (hlen : lenX x = P.len) :
    ((List.range (lenX x)).map (fun k => zV K ρs q x dg y xs πs (yK j k))).sum = ∑ k : Fin P.len, y ⟨j, hj⟩ k := by
  rw [hlen, ← fin_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [zV_yK, zY, hj, k.2]
include hn in
theorem sumY_z (hlen : lenX x = P.len) : sumY x (zV K ρs q x dg y xs πs) = P.margF y := by
  unfold sumY Partition.margF
  rw [hn, ← fin_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact rowY K ρs q x dg y xs πs j j.2 hlen
include hn in
theorem z_obj (hlen : lenX x = P.len) (hq : qX x = q) (hq0 : 0 < q) :
    RS x dg (zV K ρs q x dg y xs πs) (cObj (qX x)) = q * P.PhiHat q y := by
  rw [obj_eq, sumY_z K ρs q x dg y xs πs hn hlen, phiHat_eq, hq]
  have e : ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map
      (fun k => zV K ρs q x dg y xs πs (tK j k))).sum)).sum = ∑ j, ∑ k, phiH (P.hGrid q) (y j k) := by
    rw [hn, ← fin_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlen, ← fin_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [zV_tK, zT, j.2, k.2]
  rw [e]
  unfold eta
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  field_simp
include hn hlen hfuel hD hcopy
theorem z_facts (hq : qX x = q) (hq0 : 0 < q) (hm : mX x = I.m) (hΔ : ΔX x = Δ) (hK : KX x = K)
    (hns : nsX x = P.numSuper) (hbase : P.BaseOK K Δ q y) :
    Facts x dg (zV K ρs q x dg y xs πs) := by
  set Z := zV K ρs q x dg y xs πs with hZ
  have hk' : ∀ k : Fin P.len, (k : ℕ) < lenX x := fun k => by rw [hlen]; exact k.2
  have hc0 := ncX_pos x
  have hy0 : ∀ j k, 0 ≤ y j k := fun j k => by
    rw [← (hcopy 0 hc0).1.2.2.2 j k]
    exact Finset.sum_nonneg fun C _ => (hcopy 0 hc0).1.1 k C
  have hsm0 : ∀ c < ncX x, ∀ k A, 0 ≤ P.stateMassOf K (xs c) (Hc x c) k A := fun c hc k A =>
    Finset.sum_nonneg fun C _ => (hcopy c hc).1.1 k C
  have hSt : ∀ c < ncX x, ∀ (B : Fin P.len) (A : Finset (Fin I.n)),
      A ∈ (Hc (P := P) x c B).powerset ↔ jl A ∈ stl x c B := by
    intro c hc B A
    rw [Finset.mem_powerset]
    constructor
    · exact fun h => stl_complete' x I.n hn c B (hfuel c hc B (hk' B)) A h
    · intro h
      have := stl_sub' x I.n hn c B _ h
      rwa [jobsF_jl] at this
  have hrows : ∀ c < ncX x, _ := fun c hc => rows_of_consistent (stl x c) (fun B => (Hc (P := P) x c B).powerset)
    (fun b A hA => stl_canon' x I.n hn c b A hA) (hSt c hc) (fun b => stl_nodup x c b) _ (πs c) (hcopy c hc).2.2
  have hout : ∀ c < ncX x, ∀ (k : Fin P.len), ∀ A ∈ stl x c k, ∀ v,
      ∑ e ∈ Finset.range (dagOf x dg c k A).length,
        (if ((dagOf x dg c k A).getD e (0, 0, none)).1 = v then zF K ρs x dg xs c k A e else 0) =
      ∑ C ∈ filtC K ρs x c k A, xs c k C *
        outW (withW (dagOf x dg c k A) ((gC (dagOf x dg c k A) C).map fun x => (x, 1))) v := by
    intro c hc k A hA v
    rw [zF_sum (p := fun a => a.1 = v)]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [outW_g _ _ (good_of_filt K ρs x dg hn hD hc k hA hC).1]
  have hin : ∀ c < ncX x, ∀ (k : Fin P.len), ∀ A ∈ stl x c k, ∀ v,
      ∑ e ∈ Finset.range (dagOf x dg c k A).length,
        (if ((dagOf x dg c k A).getD e (0, 0, none)).2.1 = v then zF K ρs x dg xs c k A e else 0) =
      ∑ C ∈ filtC K ρs x c k A, xs c k C *
        inW (withW (dagOf x dg c k A) ((gC (dagOf x dg c k A) C).map fun x => (x, 1))) v := by
    intro c hc k A hA v
    rw [zF_sum (p := fun a => a.2.1 = v)]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [inW_g _ _ (good_of_filt K ρs x dg hn hD hc k hA hC).1]
  have hlb : ∀ c < ncX x, ∀ (k : Fin P.len), ∀ A ∈ stl x c k, ∀ j,
      ∑ e ∈ Finset.range (dagOf x dg c k A).length,
        (if ((dagOf x dg c k A).getD e (0, 0, none)).2.2 = some j then zF K ρs x dg xs c k A e else 0) =
      ∑ C ∈ filtC K ρs x c k A, xs c k C *
        labW (withW (dagOf x dg c k A) ((gC (dagOf x dg c k A) C).map fun x => (x, 1))) j := by
    intro c hc k A hA j
    rw [zF_sum (p := fun a => a.2.2 = some j)]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [labW_g _ _ (good_of_filt K ρs x dg hn hD hc k hA hC).1]
  refine ⟨fun key hkey => ?_, fun j hj => ?_, ?_, ?_, fun j hj k hk l hl => ?_, fun c hc k hk => ?_,
    fun c hc j hj k hk => ?_, fun c hc k hk A hA => ?_, fun c hc k hk A hA v hv => ?_,
    fun c hc U hU => ?_, fun c hc U hU W hW Ds hDs => ?_, fun c hc B hB A hA => ?_⟩
  · rcases keys_cases x dg key hkey with ⟨j, hj, k, hk, rfl⟩ | ⟨j, hj, k, hk, rfl⟩ |
      ⟨c, hc, k, hk, A, hA, rfl⟩ | ⟨c, hc, k, hk, A, hA, e, he, rfl⟩ | ⟨c, hc, U, hU, As, hAs, rfl⟩
    · rw [hZ, zV_yK]; unfold zY; split_ifs
      · exact hy0 _ _
      · rfl
    · rw [hZ, zV_tK]; unfold zT; split_ifs
      · exact phiH_nonneg _ _
      · rfl
    · rw [hZ, zV_pK]; unfold zP; split_ifs
      · exact hsm0 c hc _ _
      · rfl
    · rw [hZ, zV_fK]; unfold zF; split_ifs
      · exact Finset.sum_nonneg fun C _ => mul_nonneg ((hcopy c hc).1.1 _ C) (Nat.cast_nonneg _)
      · rfl
    · rw [hZ, zV_πK]; exact (hcopy c hc).2.2.nonneg _ _
  · rw [rowY K ρs q x dg y xs πs j (by rw [← hn]; exact hj) hlen]
    exact hbase.1 ⟨j, _⟩
  · rw [sumY_z K ρs q x dg y xs πs hn hlen]
    have h := hbase.2.1
    unfold eta at h
    rw [hm, hΔ, hlen, hq]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
    simp only [one_div, div_inv_eq_mul] at h
    push_cast; linarith
  · rw [sumY_z K ρs q x dg y xs πs hn hlen]
    have h := hbase.2.2
    unfold eta at h
    rw [hK, hns, hq]
    rw [one_div, inv_pow, div_inv_eq_mul] at h
    push_cast; linarith
  · have hj' : j < I.n := by rw [← hn]; exact hj
    have hk2 : k < P.len := by rw [← hlen]; exact hk
    rw [hZ, zV_yK, zV_tK]
    simp only [zY, zT, hj', hk2, and_self, dif_pos]
    have hh : P.hGrid q = hX x := by rw [hGrid_eq P q hq0, hX, hn, hlen, hq]
    rw [hh]
    exact phiH_ge _ _ l (by have := hl; simp only [lt_min_iff] at this; omega)
  · have hk2 : k < P.len := by rw [← hlen]; exact hk
    have e1 : ((stl x c k).map (fun A => Z (pK c k A))).sum =
        ((stl x c ((⟨k, hk2⟩ : Fin P.len) : ℕ)).map (fun A => P.stateMassOf K (xs c) (Hc x c) ⟨k, hk2⟩
          (jobsF I.n A))).sum := by
      congr 1; apply List.map_congr_left; intro A _; rw [hZ, zV_pK]; simp [zP, hk2]
    rw [e1, sum_stl x hn hlen hfuel hc ⟨k, hk2⟩ (P.stateMassOf K (xs c) (Hc x c) ⟨k, hk2⟩)]
    unfold Partition.stateMassOf
    rw [fiber_sum]
    exact (hcopy c hc).1.2.2.1 _
  · have hk2 : k < P.len := by rw [← hlen]; exact hk
    have hj' : j < I.n := by rw [← hn]; exact hj
    set kk : Fin P.len := ⟨k, hk2⟩
    rw [lsum_ite]
    unfold arcsCK
    rw [lsum_flatMap]
    have e1 : ∀ A ∈ stl x c k, ((arcsK x dg c k A).map (fun key => if key.2.1.getD 5 0 = j + 1 then Z key else 0)).sum =
        ∑ C ∈ (P.configs K kk).filter (fun C => C ∩ Hc (P := P) x c kk = jobsF I.n A),
          xs c kk C * (if (⟨j, hj'⟩ : Fin I.n) ∈ C then 1 else 0) := by
      intro A hA
      rw [arcsK_sum]
      have e2 : (∑ e ∈ Finset.range (dagOf x dg c k A).length,
          if (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))).2.1.getD 5 0 = j + 1 then
            Z (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) else 0) =
          ∑ e ∈ Finset.range (dagOf x dg c k A).length,
            (if ((dagOf x dg c k A).getD e (0, 0, none)).2.2 = some j then zF K ρs x dg xs c k A e else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hZ, zV_fK]; simp only [fK, List.getD_cons_succ, List.getD_cons_zero, labC_eq]
      rw [e2, hlb c hc kk A hA j, ← filt_sum K ρs x xs (hcopy c hc).2.1 kk A]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [(good_of_filt K ρs x dg hn hD hc kk hA hC).2.2.2 ⟨j, hj'⟩]
    rw [List.map_congr_left e1]
    rw [sum_stl x hn hlen hfuel hc kk (fun A' => ∑ C ∈ (P.configs K kk).filter (fun C => C ∩ Hc (P := P) x c kk = A'),
      xs c kk C * (if (⟨j, hj'⟩ : Fin I.n) ∈ C then 1 else 0)), fiber_sum]
    rw [hZ, zV_yK]; simp only [zY, hj', hk2, and_self, dif_pos]
    rw [← (hcopy c hc).1.2.2.2 ⟨j, hj'⟩ kk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs <;> simp
  · have hk2 : k < P.len := by rw [← hlen]; exact hk
    set kk : Fin P.len := ⟨k, hk2⟩
    rw [lsum_ite, arcsK_sum]
    have e2 : (∑ e ∈ Finset.range (dagOf x dg c k A).length,
        if (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))).2.1.getD 3 0 = 0 then
          Z (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) else 0) =
        ∑ e ∈ Finset.range (dagOf x dg c k A).length,
          (if ((dagOf x dg c k A).getD e (0, 0, none)).1 = 0 then zF K ρs x dg xs c k A e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hZ, zV_fK]; simp only [fK, List.getD_cons_succ, List.getD_cons_zero]
    have e3 : ∑ C ∈ filtC K ρs x c kk A, xs c kk C *
        outW (withW (dagOf x dg c k A) ((gC (dagOf x dg c k A) C).map fun x => (x, 1))) 0 =
        ∑ C ∈ filtC K ρs x c kk A, xs c kk C * 1 := by
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [(good_of_filt K ρs x dg hn hD hc kk hA hC).2.2.1]
    rw [e2, hout c hc kk A hA 0, e3, filt_sum K ρs x xs (hcopy c hc).2.1 kk A]
    rw [hZ, zV_pK]; simp only [zP, hk2, dif_pos, mul_one]
    rfl
  · have hk2 : k < P.len := by rw [← hlen]; exact hk
    set kk : Fin P.len := ⟨k, hk2⟩
    obtain ⟨-, hv0, hvt⟩ := (mem_nodes _ v).1 hv
    rw [arcsK_sum]
    have e2 : ∀ e ∈ Finset.range (dagOf x dg c k A).length,
        ((if (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))).2.1.getD 4 0 = v then (1 : ℝ) else 0) -
          (if (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))).2.1.getD 3 0 = v then 1 else 0)) *
          Z (fK c k A e ((dagOf x dg c k A).getD e (0, 0, none))) =
        (if ((dagOf x dg c k A).getD e (0, 0, none)).2.1 = v then zF K ρs x dg xs c k A e else 0) -
          (if ((dagOf x dg c k A).getD e (0, 0, none)).1 = v then zF K ρs x dg xs c k A e else 0) := by
      intro e _
      rw [hZ, zV_fK]; simp only [fK, List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, hin c hc kk A hA v, hout c hc kk A hA v,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun C hC => ?_
    have hg := good_of_filt K ρs x dg hn hD hc kk hA hC
    rw [← mul_sub, hg.2.1.2 v hv0 (by rw [topNode_withW _ _ (by simp [hg.1])]; exact hvt), sub_self, mul_zero]
  · have := (hrows c hc).1 U (by rw [← hlen]; exact hU)
    simp only [hZ, zV_πK, zPi]
    exact this
  · obtain ⟨hWU, hne, hsub⟩ := (mem_subs _ _ _).1 hW
    rw [lsum_ite]
    simp only [hZ, zV_πK, zPi]
    exact (hrows c hc).2.1 U (by rw [← hlen]; exact hU) W (by rw [← hlen]; exact hWU) hne hsub Ds hDs
  · have hB2 : B < P.len := by rw [← hlen]; exact hB
    have hA' : jobsF I.n A ∈ (Hc (P := P) x c ⟨B, hB2⟩).powerset :=
      Finset.mem_powerset.2 (stl_sub' x I.n hn c B A hA)
    have := (hrows c hc).2.2 ⟨B, hB2⟩ (jobsF I.n A) hA'
    rw [jl_jobsF (stl_canon' x I.n hn c B A hA)] at this
    simp only [hZ, zV_πK, zPi, zV_pK, zP, hB2, dif_pos]
    exact this
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
theorem phiH_le (h : ℕ) (y t : ℝ) (ht : 0 ≤ t) (hl : ∀ l ≤ h, 2 * (l : ℝ) * h * y - (h : ℝ) ^ 2 * t ≤ (l : ℝ) ^ 2) :
    phiH h y ≤ t := by
  unfold phiH
  refine Finset.sup'_le _ _ fun l hl' => ?_
  have hlh : l ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl')
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · simp; exact ht
  · have hh : (0 : ℝ) < h := by exact_mod_cast hpos
    have := hl l hlh
    have e : 2 * ((l : ℝ) / h) * y - ((l : ℝ) / h) ^ 2 = (2 * l * h * y - l ^ 2) / h ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (pow_pos hh 2)]
    linarith
variable {I : Instance} {P : Partition I.T} (K Δ : ℕ) (ρs : List (List ℕ)) (q : ℕ)
  (x : SIn) (dg : DagF)
  (hn : nX x = I.n) (hlen : lenX x = P.len)
include hn hlen in
theorem sumY_eq (V : Key → ℝ) (y : Marg I P) (hy : ∀ j k, y j k = V (yK j k)) : sumY x V = P.margF y := by
  unfold sumY Partition.margF
  rw [hn, ← fin_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hlen, ← fin_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hy]
include hn hlen in
theorem obj_le (V : Key → ℝ) (hF : Facts x dg V) (y : Marg I P) (hy : ∀ j k, y j k = V (yK j k))
    (hq : qX x = q) (hq0 : 0 < q) (hfh : hX x + 1 ≤ fuelX x) :
    RS x dg V (cObj (qX x)) ≤ q * P.PhiHat q y := by
  rw [obj_eq, sumY_eq x hn hlen V y hy, phiHat_eq, hq]
  have hh : P.hGrid q = hX x := by rw [hGrid_eq P q hq0, hX, hn, hlen, hq]
  have hT : ∑ j, ∑ k, phiH (P.hGrid q) (y j k) ≤ ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map
      (fun k => V (tK j k))).sum)).sum := by
    rw [hn, ← fin_sum_range]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hlen, ← fin_sum_range]
    refine Finset.sum_le_sum fun k _ => ?_
    have hj : (j : ℕ) < nX x := by rw [hn]; exact j.2
    have hk : (k : ℕ) < lenX x := by rw [hlen]; exact k.2
    rw [hh, hy]
    refine phiH_le _ _ _ (hF.nn _ (tK_mem x dg hj hk)) fun l hl => ?_
    exact hF.epi j hj k hk l (by simp only [lt_min_iff]; omega)
  unfold eta
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have e : (q : ℝ) * (P.margF y - 1 / q * ∑ j, ∑ k, phiH (P.hGrid q) (y j k)) =
      q * P.margF y - ∑ j, ∑ k, phiH (P.hGrid q) (y j k) := by field_simp
  rw [e]; linarith
theorem obj_bound (V : Key → ℝ) (hF : Facts x dg V) :
    RS x dg V (cObj (qX x)) ≤ (qX x : ℝ) * nX x := by
  rw [obj_eq]
  have h1 : sumY x V ≤ nX x := by
    unfold sumY
    rw [lsum_range]
    calc ∑ j ∈ Finset.range (nX x), ((List.range (lenX x)).map (fun k => V (yK j k))).sum
        ≤ ∑ j ∈ Finset.range (nX x), (1 : ℝ) := Finset.sum_le_sum fun j hj => hF.job j (Finset.mem_range.1 hj)
      _ = nX x := by simp
  have h2 : 0 ≤ ((List.range (nX x)).map (fun j => ((List.range (lenX x)).map (fun k => V (tK j k))).sum)).sum := by
    refine lsum_nonneg _ _ fun j hj => lsum_nonneg _ _ fun k hk => ?_
    exact hF.nn _ (tK_mem x dg (List.mem_range.1 hj) (List.mem_range.1 hk))
  have h3 : (0 : ℝ) ≤ qX x := Nat.cast_nonneg _
  nlinarith
theorem Hc_untracked (h0 : (HsX x).length = 0) : Hc (I := I) (P := P) x 0 = fun _ => ∅ := by
  funext B
  have : (HsX x).length = 0 := h0
  simp only [HsX] at this
  simp [Hc, hAt, cps, this, jobsF]
theorem Hc_tracked (h0 : (HsX x).length ≠ 0) (c : ℕ) (hc : c < (HsX x).length) :
    Hc (I := I) (P := P) x c = famOf (HsX x)[c] := by
  funext B
  have : (HsX x).length ≠ 0 := h0
  simp only [HsX] at this hc
  simp only [Hc, hAt, cps, this, if_false, famOf]
  rw [List.getD_eq_getElem _ _ hc]
  rfl
theorem ncX_eq (h0 : (HsX x).length ≠ 0) : ncX x = (HsX x).length := by
  have : (HsX x).length ≠ 0 := h0
  simp only [HsX] at this
  simp [ncX, cps, this, HsX]
theorem ncX_one (h0 : (HsX x).length = 0) : ncX x = 1 := by
  have : (HsX x).length = 0 := h0
  simp only [HsX] at this
  simp [ncX, cps, this]
theorem copies_of_stage (y : Marg I P) (hy : y ∈ StageSetD P K Δ q ρs ((HsX x).map famOf)) (c : ℕ) (hc : c < ncX x) :
    ∃ xc : Fin P.len → Finset (Fin I.n) → ℝ, ∃ πc : Finset (Fin P.len) → Tuple I P → ℝ,
      P.IsCopy K y xc ∧ SuppD ρs xc ∧
      Consistent (fun B => (Hc (P := P) x c B).powerset) (P.stateMassOf K xc (Hc x c)) πc := by
  by_cases h0 : (HsX x).length = 0
  · rw [ncX_one x h0] at hc
    have hc0 : c = 0 := by omega
    subst hc0
    obtain ⟨x0, h1, h2⟩ := hy.2.1
    obtain ⟨π, hπ⟩ := consistent_empty K y x0 h1
    refine ⟨x0, π, h1, h2, ?_⟩
    rw [Hc_untracked x h0]; exact hπ
  · rw [ncX_eq x h0] at hc
    obtain ⟨xc, h1, h2, π, h3⟩ := hy.2.2 _ (List.mem_map_of_mem (List.getElem_mem hc))
    refine ⟨xc, π, h1, h2, ?_⟩
    rw [Hc_tracked x h0 c hc]; exact h3
end CoordBoundaries.Throughput.SLP
end

section
open Classical
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2
variable {I : Instance} {P : Partition I.T} (K Δ : ℕ) (ρs : List (List ℕ)) (q : ℕ)
  (x : SIn) (dg : DagF)
  (hn : nX x = I.n) (hlen : lenX x = P.len)
  (hD : ∀ c < ncX x, ∀ k : Fin P.len, ∀ A ∈ stl x c k,
    DagSpec I P K ρs (dagOf x dg c k A) (canon x c k) A k)
  (hfuel : ∀ c < ncX x, ∀ k < lenX x, 2 ^ (canon x c k).length ≤ fuelX x)
  (hcps : ∀ c < ncX x, ((cps x).getD c []).length = P.len)
  (hq : qX x = q) (hq0 : 0 < q) (hm : mX x = I.m) (hΔ : ΔX x = Δ) (hK : KX x = K)
  (hns : nsX x = P.numSuper) (hfh : hX x + 1 ≤ fuelX x)
include hn hlen hq hq0 hm hΔ hK hns in
theorem base_ok (V : Key → ℝ) (hF : Facts x dg V) (y : Marg I P) (hy : ∀ j k, y j k = V (yK j k)) :
    P.BaseOK K Δ q y := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hj : (j : ℕ) < nX x := by rw [hn]; exact j.2
    have := hF.job j hj
    rw [hlen, ← fin_sum_range] at this
    calc ∑ k, y j k = ∑ k : Fin P.len, V (yK j k) := Finset.sum_congr rfl fun k _ => hy j k
      _ ≤ 1 := this
  · have h := hF.den1
    rw [sumY_eq x hn hlen V y hy, hm, hΔ, hlen, hq] at h
    unfold eta
    simp only [one_div, div_inv_eq_mul]
    push_cast at h; linarith
  · have h := hF.den2
    rw [sumY_eq x hn hlen V y hy, hK, hns, hq] at h
    unfold eta
    rw [one_div, inv_pow, div_inv_eq_mul]
    push_cast at h; linarith
include hn hlen hD hfuel hq hq0 hm hΔ hK hns in
theorem stage_point (y : Marg I P) (hy : y ∈ StageSetD P K Δ q ρs ((HsX x).map famOf)) :
    ∃ z, Facts x dg z ∧ RS x dg z (cObj (qX x)) = q * P.PhiHat q y := by
  have hch : ∀ c : ℕ, ∃ xc : Fin P.len → Finset (Fin I.n) → ℝ, ∃ πc : Finset (Fin P.len) → Tuple I P → ℝ,
      c < ncX x → P.IsCopy K y xc ∧ SuppD ρs xc ∧
        Consistent (fun B => (Hc (P := P) x c B).powerset) (P.stateMassOf K xc (Hc x c)) πc := by
    intro c
    by_cases h : c < ncX x
    · obtain ⟨xc, πc, hh⟩ := copies_of_stage K Δ ρs q x y hy c h
      exact ⟨xc, πc, fun _ => hh⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h' => absurd h' h⟩
  choose xs πs hxs using hch
  refine ⟨zV K ρs q x dg y xs πs, z_facts K Δ ρs q x dg y xs πs hn hlen hfuel hD (fun c hc => hxs c hc)
    hq hq0 hm hΔ hK hns hy.1, z_obj K ρs q x dg y xs πs hn hlen hq hq0⟩
include hn hlen hD hfuel hq hq0 hm hΔ hK hns hfh in
theorem final_opt (sol : List (ℕ × ℕ)) (h : LPS.lpF (lpData x dg) = some sol) (c : ℕ)
    (y' : Marg I P) (hy' : y' ∈ StageSetD P K Δ q ρs ((HsX x).map famOf)) :
    P.PhiHat q y' ≤ P.PhiHat q (yOf (decodeC x dg sol c)) := by
  obtain ⟨hsat, hopt⟩ := lp_sound x dg sol h
  have hF := (facts_iff x dg _).1 hsat
  obtain ⟨z, hz, hzobj⟩ := stage_point K Δ ρs q x dg hn hlen hD hfuel hq hq0 hm hΔ hK hns y' hy'
  have h1 := hopt z ((facts_iff x dg z).2 hz)
  have h2 := obj_le q x dg hn hlen _ hF (yOf (decodeC x dg sol c)) (fun j k => yOf_eq x dg sol hn hlen c j k)
    hq hq0 hfh
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  rw [hzobj] at h1
  have := le_trans h1 h2
  exact le_of_mul_le_mul_left this hq'
include hn hlen hD hfuel hq hq0 hm hΔ hK hns in
theorem final_compl (hne : (StageSetD P K Δ q ρs ((HsX x).map famOf)).Nonempty) :
    ∃ sol, LPS.lpF (lpData x dg) = some sol := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, -⟩ := stage_point K Δ ρs q x dg hn hlen hD hfuel hq hq0 hm hΔ hK hns y hy
  exact lp_compl x dg z ((facts_iff x dg z).2 hz) ((qX x : ℝ) * nX x)
    (fun z' hz' => obj_bound x dg z' ((facts_iff x dg z').1 hz'))
theorem lastH_eq (sol : List (ℕ × ℕ)) (hlen : lenX x = P.len) :
    (decode x dg sol).2.1 = lastH P (HsX x) := by
  unfold decode decodeC lastH
  simp only
  by_cases h0 : (HsX x).length = 0
  · have h0' : HsX x = [] := List.length_eq_zero_iff.1 h0
    rw [ncX_one x h0, h0']
    have : x.2.2.2.1.length = 0 := h0
    simp [cps, this, hlen]
  · rw [ncX_eq x h0]
    have : x.2.2.2.1.length ≠ 0 := h0
    have hne : HsX x ≠ [] := fun h => h0 (by rw [h]; rfl)
    simp only [cps, this, if_false]
    rw [List.getLastD_eq_getLast? , List.getLast?_eq_getLast hne]
    rw [List.getD_eq_getElem _ _ (by unfold HsX; omega), List.getLast_eq_getElem]
    rfl
include hn hlen hD hfuel hcps hq hq0 hm hΔ hK hns hfh in
theorem final_sound (sol : List (ℕ × ℕ)) (h : LPS.lpF (lpData x dg) = some sol) :
    let d := decode x dg sol
    BlkOK I P K d ∧ d.2.1 = lastH P (HsX x) ∧
      yOf d ∈ StageSetD P K Δ q ρs ((HsX x).map famOf) ∧
      (∀ y' ∈ StageSetD P K Δ q ρs ((HsX x).map famOf), P.PhiHat q y' ≤ P.PhiHat q (yOf d)) ∧
      P.IsCopy K (yOf d) (xOf d) ∧ SuppD ρs (xOf (P := P) d) ∧
      Consistent (fun B => (HOf (P := P) d B).powerset) (P.stateMassOf K (xOf d) (HOf d)) (piOf d) := by
  intro d
  obtain ⟨hsat, -⟩ := lp_sound x dg sol h
  have hF := (facts_iff x dg _).1 hsat
  have hc : ncX x - 1 < ncX x := by have := ncX_pos x; omega
  obtain ⟨hcopy, hsupp⟩ := copy_isCopy K ρs x dg sol hF hn hlen hD hc
  refine ⟨copy_blkOK K ρs x dg sol hF hn hlen hD hfuel hcps hc, lastH_eq x dg sol hlen, ⟨?_, ⟨_, hcopy, hsupp⟩, ?_⟩,
    fun y' hy' => final_opt K Δ ρs q x dg hn hlen hD hfuel hq hq0 hm hΔ hK hns hfh sol h _ y' hy', hcopy, hsupp,
    copy_consistent K ρs x dg sol hF hn hlen hD hfuel hc⟩
  · exact base_ok K Δ q x dg hn hlen hq hq0 hm hΔ hK hns _ hF _ (fun j k => yOf_eq x dg sol hn hlen _ j k)
  · intro H hH
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hH
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have h0 : (HsX x).length ≠ 0 := by omega
    have hic : i < ncX x := by rw [ncX_eq x h0]; exact hi
    obtain ⟨hcp, hsp⟩ := copy_isCopy K ρs x dg sol hF hn hlen hD hic
    refine ⟨xOf (decodeC x dg sol i), hcp, hsp, piOf (decodeC x dg sol i), ?_⟩
    have hH' : HOf (I := I) (P := P) (decodeC x dg sol i) = famOf (HsX x)[i] := by
      rw [← Hc_tracked x h0 i hi]; rfl
    have := copy_consistent K ρs x dg sol hF hn hlen hD hfuel hic
    rw [hH'] at this
    exact this
end CoordBoundaries.Throughput.SLP
end

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg Smp M1 M2
theorem len_le_T {I : Instance} (P : Partition I.T) : P.len ≤ I.T := by
  have key : ∀ i (h : i < P.len + 1), i ≤ P.pt ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; exact Nat.zero_le _
    | succ i ih =>
      intro h
      have h1 := ih (by omega)
      have h2 : P.pt ⟨i, by omega⟩ < P.pt ⟨i + 1, h⟩ := P.pt_mono (by simp [Fin.lt_def])
      omega
  have := key P.len (by omega)
  have e : (⟨P.len, by omega⟩ : Fin (P.len + 1)) = Fin.last P.len := rfl
  rw [e, P.pt_last] at this
  exact this
theorem length_subs_le (fuel : ℕ) (acc : List (List ℕ)) (l : List ℕ) :
    (l.foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) acc).length ≤ acc.length * 2 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    refine le_trans (ih _) ?_
    have : ((acc ++ acc.map (· ++ [a])).take fuel).length ≤ acc.length * 2 := by
      simp only [List.length_take, List.length_append, List.length_map]; omega
    calc _ ≤ acc.length * 2 * 2 ^ l.length := Nat.mul_le_mul_right _ this
      _ = acc.length * 2 ^ (a :: l).length := by simp [pow_succ]; ring
theorem length_subsC_le (fuel : ℕ) (l : List ℕ) : (subsC fuel l).length ≤ 2 ^ l.length := by
  have := length_subs_le fuel [[]] l
  unfold subsC; simpa using this
theorem lsum_le {α : Type} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ a ∈ l, f a ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    nlinarith
theorem szOut_decode (x : SIn) (dg : DagF) (sol : List (ℕ × ℕ)) (S G : ℕ)
    (hS : ∀ k < lenX x, (stl x (ncX x - 1) k).length ≤ S)
    (hG : ∀ k < lenX x, ∀ A ∈ stl x (ncX x - 1) k, (dagOf x dg (ncX x - 1) k A).length ≤ G) :
    szOut (decode x dg sol) ≤ lenX x + lenX x * (S * (G + 1)) := by
  unfold szOut decode decodeC
  simp only [List.length_map, List.length_range]
  apply Nat.add_le_add_left
  rw [List.map_map]
  calc _ ≤ (List.range (lenX x)).length * (S * (G + 1)) := lsum_le _ _ _ (fun k hk => by
        have hk' := List.mem_range.1 hk
        simp only [Function.comp, List.map_map]
        calc _ ≤ (stl x (ncX x - 1) k).length * (G + 1) := lsum_le _ _ _ (fun A hA => by
              simp only [Function.comp, withW, List.length_zipWith, List.length_map, arcsK, List.length_range]
              have := hG k hk' A hA
              omega)
          _ ≤ S * (G + 1) := Nat.mul_le_mul_right _ (hS k hk'))
    _ = _ := by simp
theorem nsX_eq {I : Instance} (P : Partition I.T) (pl : PartL) (hP : PartOf pl P) (x : SIn) (hx : x.2.1 = pl) :
    nsX x = P.numSuper := by
  unfold nsX Partition.numSuper
  rw [hx]
  have hnd := List.nodup_eraseDupsBy_eq pl.2
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext b
  simp only [List.mem_toFinset, List.mem_eraseDupsBy_eq, Finset.mem_image, Finset.mem_univ, true_and]
  obtain ⟨h1, -, -, h4⟩ := hP
  constructor
  · intro hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    refine ⟨⟨k, by omega⟩, ?_⟩
    have := h4 ⟨k, by omega⟩
    rw [List.getD_eq_getElem _ _ hk] at this
    exact this.symm
  · rintro ⟨k, rfl⟩
    have := h4 k
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    rw [← this]; exact List.getElem_mem _
def P4Spec (dg : (ℕ × ℕ) × PartL × List (List ℕ) × ℕ × List ℕ × List ℕ × LInst → List Arc) : Prop :=
    ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL) (K : ℕ)
      (ρs : List (List ℕ)) (k : Fin P.len) (hl al : List ℕ), PartOf pl P →
      K ≤ c * (Nat.log 2 I.T + 1) →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      hl.Nodup → hl.length ≤ 8 * K → (∀ j ∈ hl, j < I.n) → al.Nodup → (∀ j ∈ al, j ∈ hl) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      let G := dg ((K, fuel), pl, ρs, (k : ℕ), hl, al, ofInst I)
      G.length ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ∧
      (∀ a ∈ G, a.1 < a.2.1 ∧ ∀ j, a.2.2 = some j → j < I.n) ∧
      (∀ ws : List (ℕ × ℕ), ws.length = G.length → FlowOK (withW G ws) →
        0 < outW (withW G ws) 0 →
        (∀ C, walkLaw I.n (withW G ws) C ≠ 0 →
          C ∈ P.configs K k ∧ C ∩ jobsF I.n hl = jobsF I.n al ∧ Colorful ρs C) ∧
        ∀ j : Fin I.n, ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin I.n) => j ∈ C),
          walkLaw I.n (withW G ws) C = labW (withW G ws) j / outW (withW G ws) 0) ∧
      ∀ C ∈ P.configs K k, C ∩ jobsF I.n hl = jobsF I.n al → Colorful ρs C →
        ∃ g : List ℕ, g.length = G.length ∧ FlowOK (withW G (g.map fun x => (x, 1))) ∧
          outW (withW G (g.map fun x => (x, 1))) 0 = 1 ∧
          ∀ j : Fin I.n, labW (withW G (g.map fun x => (x, 1))) j = if j ∈ C then 1 else 0
theorem two_pow_le (T c K : ℕ) (hK : K ≤ c * (Nat.log 2 T + 1)) : 2 ^ (8 * K) ≤ (T + 2) ^ (16 * c) := by
  have h1 : 2 ^ (Nat.log 2 T) ≤ T + 1 := by
    rcases eq_or_ne T 0 with h | h
    · simp [h]
    · exact le_trans (Nat.pow_log_le_self 2 h) (by omega)
  have h2 : 2 ^ (Nat.log 2 T + 1) ≤ (T + 2) ^ 2 := by rw [pow_succ]; nlinarith
  calc 2 ^ (8 * K) ≤ 2 ^ ((Nat.log 2 T + 1) * (8 * c)) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ = (2 ^ (Nat.log 2 T + 1)) ^ (8 * c) := by rw [pow_mul]
    _ ≤ ((T + 2) ^ 2) ^ (8 * c) := Nat.pow_le_pow_left h2 _
    _ = (T + 2) ^ (16 * c) := by rw [← pow_mul]; ring_nf
end CoordBoundaries.Throughput.SLP
end

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg Smp M1 M2
theorem hX_bound (q n len T X : ℕ) (hlT : len ≤ T) (hNT : n * T + 1 ≤ X) :
    400 * q * n * len + 1 ≤ (400 * q + 1) * X := by
  have a1 : 400 * q * n * len ≤ 400 * q * (n * T) := by
    rw [mul_assoc (400 * q)]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlT)
  have a2 : (400 * q + 1) * (n * T + 1) ≤ (400 * q + 1) * X := Nat.mul_le_mul_left _ hNT
  nlinarith [a1, a2]
theorem sz_bound (L X A B : ℕ) (hL : L ≤ X) (hX : 2 ≤ X) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    L + L * (A * (B + 1)) ≤ X ^ 3 * A * B := by
  have hX3 : X ^ 3 = X * X * X := by ring
  rw [hX3]
  have h3 : 3 ≤ X * X := by nlinarith
  have hAB : 1 ≤ A * B := Nat.one_le_iff_ne_zero.2 (by positivity)
  have b1 : L * (A * B) ≤ X * (A * B) := Nat.mul_le_mul_right _ hL
  have b2 : L * A ≤ X * (A * B) := Nat.mul_le_mul hL (Nat.le_mul_of_pos_right _ hB)
  have b3 : L ≤ X * (A * B) := le_trans hL (Nat.le_mul_of_pos_right _ hAB)
  have e1 : L + L * (A * (B + 1)) ≤ X * (A * B) * 3 := by
    have : L + L * (A * (B + 1)) = L + L * (A * B) + L * A := by ring
    rw [this]; omega
  calc L + L * (A * (B + 1)) ≤ X * (A * B) * 3 := e1
    _ ≤ X * (A * B) * (X * X) := Nat.mul_le_mul_left _ h3
    _ = X * X * X * A * B := by ring
theorem slp_spec (dg : DagF) (hdg : P4Spec dg) :
    ∀ q : ℕ, 100 ≤ q → ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL)
      (K Δ : ℕ) (ρs : List (List ℕ)) (Hsl : List (List (List ℕ))), PartOf pl P → 1 ≤ K →
      K ≤ c * (Nat.log 2 I.T + 1) → 1 ≤ Δ →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      Hsl.length ≤ 400 * q ^ 2 * I.n + 2 →
      (∀ l ∈ Hsl, l.length = P.len ∧ ∀ h ∈ l, h.Nodup ∧ h.length ≤ 8 * K ∧ ∀ j ∈ h, j < I.n) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      (∀ d, slpF ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) dg LPS.lpF = some d →
        BlkOK I P K d ∧ d.2.1 = lastH P Hsl ∧
        yOf d ∈ StageSetD P K Δ q ρs (Hsl.map famOf) ∧
        (∀ y' ∈ StageSetD P K Δ q ρs (Hsl.map famOf), P.PhiHat q y' ≤ P.PhiHat q (yOf d)) ∧
        P.IsCopy K (yOf d) (xOf d) ∧ SuppD ρs (xOf (P := P) d) ∧
        Consistent (fun B => (HOf (P := P) d B).powerset) (P.stateMassOf K (xOf d) (HOf d)) (piOf d) ∧
        szOut d ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e) ∧
      ((StageSetD P K Δ q ρs (Hsl.map famOf)).Nonempty →
        ∃ d, slpF ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) dg LPS.lpF = some d) := by
  intro q hq c
  obtain ⟨e4, he4⟩ := hdg c
  refine ⟨e4 + 16 * c + 400 * q + 8, ?_⟩
  intro I hI P pl K Δ ρs Hsl hP hK1 hKc hΔ hρ hHl hHs fuel hfuel
  set X := (ρs.length + 1) * (I.n + 2) * (I.T + 2) with hXdef
  set x : SIn := ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) with hx
  have hT2 : I.T + 2 ≤ X := by
    have : 1 ≤ (ρs.length + 1) * (I.n + 2) := by nlinarith
    calc I.T + 2 = 1 * (I.T + 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have hNT : I.n * I.T + 1 ≤ X := by
    have : (I.n + 2) * (I.T + 2) ≤ X := by
      rw [hXdef, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  have hX2 : 2 ≤ X := by omega
  have hXpow : ∀ a, a ≤ e4 + 16 * c + 400 * q + 8 → X ^ a ≤ fuel := fun a ha =>
    le_trans (Nat.pow_le_pow_right (by omega) ha) hfuel
  have hn : nX x = I.n := by simp [x, nX, ofInst]
  have hlen : lenX x = P.len := hP.1
  have hns : nsX x = P.numSuper := nsX_eq P pl hP x rfl
  have hcps : ∀ i < ncX x, ((cps x).getD i []).length = P.len := by
    intro i hi
    by_cases h0 : Hsl.length = 0
    · have : ncX x = 1 := ncX_one x h0
      have hi0 : i = 0 := by omega
      subst hi0
      have h0' : x.2.2.2.1.length = 0 := h0
      simp [cps, h0', hlen]
    · rw [ncX_eq x h0] at hi
      have hi' : i < Hsl.length := hi
      have h0' : x.2.2.2.1.length ≠ 0 := h0
      simp only [cps, h0', if_false]
      show (Hsl.getD i []).length = P.len
      rw [List.getD_eq_getElem _ _ hi']
      exact (hHs _ (List.getElem_mem hi')).1
  have hAt_ok : ∀ i < ncX x, ∀ k < lenX x, (hAt x i k).Nodup ∧ (hAt x i k).length ≤ 8 * K := by
    intro i hi k hk
    by_cases h0 : Hsl.length = 0
    · have h0' : x.2.2.2.1.length = 0 := h0
      have : hAt x i k = [] := by
        unfold hAt; simp only [cps, h0', if_true]
        rcases i with _ | i
        · simp
        · simp
      rw [this]; simp
    · rw [ncX_eq x h0] at hi
      have hi' : i < Hsl.length := hi
      have h0' : x.2.2.2.1.length ≠ 0 := h0
      have hl := hHs _ (List.getElem_mem hi')
      have hk' : k < (Hsl[i]).length := by rw [hl.1, ← hlen]; exact hk
      have : hAt x i k = Hsl[i][k] := by
        unfold hAt; simp only [cps, h0', if_false]
        show (Hsl.getD i []).getD k [] = _
        rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hk']
      rw [this]
      have := hl.2 _ (List.getElem_mem hk')
      exact ⟨this.1, this.2.1⟩
  have hcan : ∀ i < ncX x, ∀ k < lenX x, (canon x i k).length ≤ 8 * K := fun i hi k hk =>
    le_trans (canon_length_le x i k (hAt_ok i hi k hk).1) (hAt_ok i hi k hk).2
  have h8K : 2 ^ (8 * K) ≤ X ^ (16 * c) := le_trans (two_pow_le I.T c K hKc) (Nat.pow_le_pow_left hT2 _)
  have hstl : ∀ i < ncX x, ∀ k < lenX x, (stl x i k).length ≤ X ^ (16 * c) := fun i hi k hk =>
    le_trans (length_subsC_le _ _) (le_trans (Nat.pow_le_pow_right (by norm_num) (hcan i hi k hk)) h8K)
  have hfuel' : ∀ i < ncX x, ∀ k < lenX x, 2 ^ (canon x i k).length ≤ fuelX x := fun i hi k hk =>
    le_trans (Nat.pow_le_pow_right (by norm_num) (hcan i hi k hk)) (le_trans h8K (hXpow _ (by omega)))
  have hP4 : ∀ i < ncX x, ∀ k : Fin P.len, ∀ A ∈ stl x i k,
      (dagOf x dg i k A).length ≤ X ^ e4 ∧ DagSpec I P K ρs (dagOf x dg i k A) (canon x i k) A k := by
    intro i hi k A hA
    have hk : (k : ℕ) < lenX x := by rw [hlen]; exact k.2
    have h := he4 I hI P pl K ρs k (canon x i k) A hP hKc hρ (canon_nodup (canon_canon x i k))
      (hcan i hi k hk) (fun j hj => by have := (canon_canon x i k).2 j hj; rwa [hn] at this)
      (canon_nodup (stl_canon x i k A hA)) (fun j hj => (sub_of_mem_subsC _ _ _ hA).subset hj) fuel
      (hXpow e4 (by omega))
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hfh : hX x + 1 ≤ fuelX x := by
    have hlT := len_le_T P
    have h1 : 400 * q + 1 ≤ X ^ (400 * q + 1) :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hX2 _)
    have h2 : hX x + 1 ≤ (400 * q + 1) * X := by
      show 400 * q * nX x * lenX x + 1 ≤ _
      rw [hn, hlen]
      exact hX_bound q I.n P.len I.T X hlT hNT
    calc hX x + 1 ≤ (400 * q + 1) * X := h2
      _ ≤ X ^ (400 * q + 1) * X := Nat.mul_le_mul_right _ h1
      _ = X ^ (400 * q + 2) := by ring
      _ ≤ fuel := hXpow _ (by omega)
  have hD := fun i hi k A hA => (hP4 i hi k A hA).2
  constructor
  · intro d hd
    simp only [slpF, Option.map_eq_some_iff] at hd
    obtain ⟨sol, hsol, rfl⟩ := hd
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := final_sound K Δ ρs q x dg hn hlen hD hfuel' hcps rfl (by omega)
      rfl rfl rfl hns hfh sol hsol
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    have hc : ncX x - 1 < ncX x := by have := ncX_pos x; omega
    have hsz := szOut_decode x dg sol (X ^ (16 * c)) (X ^ e4) (fun k hk => hstl _ hc k hk)
      (fun k hk A hA => (hP4 _ hc ⟨k, by rw [← hlen]; exact hk⟩ A hA).1)
    have hlX : lenX x ≤ X := by rw [hlen]; have := len_le_T P; omega
    have hA1 : 1 ≤ X ^ (16 * c) := Nat.one_le_pow _ _ (by omega)
    have hB1 : 1 ≤ X ^ e4 := Nat.one_le_pow _ _ (by omega)
    have key := sz_bound (lenX x) X _ _ hlX hX2 hA1 hB1
    calc szOut (decode x dg sol) ≤ _ := hsz
      _ ≤ X ^ 3 * X ^ (16 * c) * X ^ e4 := key
      _ = X ^ (3 + 16 * c + e4) := by rw [pow_add, pow_add]
      _ ≤ X ^ (e4 + 16 * c + 400 * q + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  · intro hne
    obtain ⟨sol, hsol⟩ := final_compl K Δ ρs q x dg hn hlen hD hfuel' rfl (by omega) rfl rfl rfl hns hne
    exact ⟨decode x dg sol, by simp [slpF, hsol]⟩
end CoordBoundaries.Throughput.SLP
end

section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg Smp M1 M2
theorem exists_stageLP' : ∃ slp : (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × List (List (List ℕ)) × LInst →
      Option OutL,
    ComputableInPolyTime slp
      (encPair (encPair encNat (encPair encNat (encPair encNat encUnary)))
        (encPair encPL (encPair encRho (encPair (encList (encList (encList encNat))) encL))))
      (encOption encOut) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL)
      (K Δ : ℕ) (ρs : List (List ℕ)) (Hsl : List (List (List ℕ))), PartOf pl P → 1 ≤ K →
      K ≤ c * (Nat.log 2 I.T + 1) → 1 ≤ Δ →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      Hsl.length ≤ 400 * q ^ 2 * I.n + 2 →
      (∀ l ∈ Hsl, l.length = P.len ∧ ∀ h ∈ l, h.Nodup ∧ h.length ≤ 8 * K ∧ ∀ j ∈ h, j < I.n) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      (∀ d, slp ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) = some d →
        BlkOK I P K d ∧ d.2.1 = lastH P Hsl ∧
        yOf d ∈ StageSetD P K Δ q ρs (Hsl.map famOf) ∧
        (∀ y' ∈ StageSetD P K Δ q ρs (Hsl.map famOf), P.PhiHat q y' ≤ P.PhiHat q (yOf d)) ∧
        P.IsCopy K (yOf d) (xOf d) ∧ SuppD ρs (xOf (P := P) d) ∧
        Consistent (fun B => (HOf (P := P) d B).powerset) (P.stateMassOf K (xOf d) (HOf d)) (piOf d) ∧
        szOut d ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e) ∧
      ((StageSetD P K Δ q ρs (Hsl.map famOf)).Nonempty →
        ∃ d, slp ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) = some d) := by
  obtain ⟨dg, hdgP, hdg⟩ := M2.exists_dag
  exact ⟨fun x => slpF x dg LPS.lpF, slpF_t dg hdgP, slp_spec dg hdg⟩
end CoordBoundaries.Throughput.SLP
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M2
open Alg Smp M1
theorem exists_stageLP : ∃ slp : (ℕ × ℕ × ℕ × ℕ) × PartL × List (List ℕ) × List (List (List ℕ)) × LInst →
      Option OutL,
    ComputableInPolyTime slp
      (encPair (encPair encNat (encPair encNat (encPair encNat encUnary)))
        (encPair encPL (encPair encRho (encPair (encList (encList (encList encNat))) encL))))
      (encOption encOut) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (pl : PartL)
      (K Δ : ℕ) (ρs : List (List ℕ)) (Hsl : List (List (List ℕ))), PartOf pl P → 1 ≤ K →
      K ≤ c * (Nat.log 2 I.T + 1) → 1 ≤ Δ →
      (∀ ρ ∈ ρs, ρ.length = I.n ∧ ∀ x ∈ ρ, x ≤ c * (Nat.log 2 I.T + 1)) →
      Hsl.length ≤ 400 * q ^ 2 * I.n + 2 →
      (∀ l ∈ Hsl, l.length = P.len ∧ ∀ h ∈ l, h.Nodup ∧ h.length ≤ 8 * K ∧ ∀ j ∈ h, j < I.n) →
      ∀ fuel : ℕ, ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
      (∀ d, slp ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) = some d →
        BlkOK I P K d ∧ d.2.1 = lastH P Hsl ∧
        yOf d ∈ StageSetD P K Δ q ρs (Hsl.map famOf) ∧
        (∀ y' ∈ StageSetD P K Δ q ρs (Hsl.map famOf), P.PhiHat q y' ≤ P.PhiHat q (yOf d)) ∧
        P.IsCopy K (yOf d) (xOf d) ∧ SuppD ρs (xOf (P := P) d) ∧
        Consistent (fun B => (HOf (P := P) d B).powerset) (P.stateMassOf K (xOf d) (HOf d)) (piOf d) ∧
        szOut d ≤ ((ρs.length + 1) * (I.n + 2) * (I.T + 2)) ^ e) ∧
      ((StageSetD P K Δ q ρs (Hsl.map famOf)).Nonempty →
        ∃ d, slp ((q, Δ, K, fuel), pl, ρs, Hsl, ofInst I) = some d) := by
  first
  | exact @CoordBoundaries.Throughput.SLP.exists_stageLP'
  | exact CoordBoundaries.Throughput.SLP.exists_stageLP'
  | (apply CoordBoundaries.Throughput.SLP.exists_stageLP' <;> assumption)
end CoordBoundaries.Throughput.M2
end


