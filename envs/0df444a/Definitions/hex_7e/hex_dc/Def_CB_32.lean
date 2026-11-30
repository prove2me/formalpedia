-- Prove2me | Definitions.hex_7e.hex_dc.Def_CB_32
-- name    : CB_32
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:46:07.886139+00:00
-- url     : https://prove2.me/theorems/7edc43fe-f7ab-5988-8bab-9ce6f5ecef44
-- title:
--   Coordinating Boundaries library, part 32
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.MRG.Main`, `Solutions.MRG.Cands1`, `Solutions.MRG.PTEq` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_31`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_d9.hex_3e.Def_Complexitylib_0ebd467_Foundations_Data_List_EraseDupsBy
import Definitions.hex_bf.hex_b2.Def_CB_31

section
open Classical
namespace CoordBoundaries.Throughput
namespace MRG
open Struct
def candsOf (corPts : ℕ → Instance → List ℕ) (_K0 : ℕ → ℕ) (m q K₀ : ℕ) (I : Instance) (Δ : ℕ) :
    List (Partition I.T × ℕ) :=
  if h : (elemList I.T (corPts (16 * m * q) I)).getD 0 0 = 0 ∧
      (elemList I.T (corPts (16 * m * q) I)).getD
        ((elemList I.T (corPts (16 * m * q) I)).length - 1) 0 = I.T ∧
      ∀ a < (elemList I.T (corPts (16 * m * q) I)).length - 1,
        (elemList I.T (corPts (16 * m * q) I)).getD a 0 <
          (elemList I.T (corPts (16 * m * q) I)).getD (a + 1) 0 then
    (List.range q).map fun l =>
      (levelPart I.T ((elemList I.T (corPts (16 * m * q) I)).length - 1)
        (lvG Δ (2 * K₀ * q ^ 7) l) (2 * K₀ * q ^ 7)
        (fun a => (elemList I.T (corPts (16 * m * q) I)).getD a 0) h.1 h.2.1 h.2.2 lvG_pos,
       2 * Δ * (2 * K₀ * q ^ 7) ^ l * K₀)
  else []
theorem partA_arith {q m S N r nb OPT : ℕ} (hq : 100 ≤ q) (hm : 1 ≤ m)
    (hS : (1 - 6 / ((16 * m * q : ℕ) : ℝ)) * (OPT : ℝ) ≤ (S : ℝ)) (hSN : S ≤ N + m * r)
    (hr : r ≤ nb) (hnb : 16 * m * q * nb ≤ 4 * S) :
    (1 - 1 / (q : ℝ)) * (OPT : ℝ) ≤ (N : ℝ) ∧ 2 * m * r * q ≤ N := by
  have h1 : 16 * m * q * r ≤ 16 * m * q * nb := Nat.mul_le_mul_left _ hr
  have e1 : 16 * m * q * r = 16 * (m * r * q) := by ring
  have e2 : 2 * m * r * q = 2 * (m * r * q) := by ring
  have hmr : m * r ≤ m * r * q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, by omega⟩
  have h4 : 4 * (m * r * q) ≤ S := by omega
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℕ) < q := by omega
    exact_mod_cast this
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : 0 < 1 / (q : ℝ) := by positivity
  have hx1 : 1 / (q : ℝ) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hq0 (by norm_num)]; norm_cast; omega
  have hk : 6 / ((16 * m * q : ℕ) : ℝ) ≤ 6 / 16 * (1 / q) := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have hO0 : (0 : ℝ) ≤ OPT := by positivity
  have hS' : (1 - 6 / 16 * (1 / (q : ℝ))) * OPT ≤ S :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hO0) hS
  have h4' : 4 * ((m : ℝ) * r * q) ≤ S := by exact_mod_cast h4
  have hSN' : (S : ℝ) ≤ N + m * r := by exact_mod_cast hSN
  have hmrS : (m : ℝ) * r ≤ S * (1 / q) / 4 := by
    rw [le_div_iff₀ (by norm_num), mul_one_div, le_div_iff₀ hq0]; linarith
  have h5 : (1 - 6 / 16 * (1 / (q : ℝ))) * OPT * (1 - 1 / q / 4) ≤ S * (1 - 1 / q / 4) :=
    mul_le_mul_of_nonneg_right hS' (by linarith)
  nlinarith [mul_nonneg (mul_nonneg hx0.le hx0.le) hO0]
theorem merge_main_K (corPts : ℕ → Instance → List ℕ) (K0 : ℕ → ℕ) (h : Struct.CorSpec corPts K0)
    (I : Instance) (hI : I.Valid) (hm : 1 ≤ I.m) (q : ℕ) (hq : 100 ≤ q) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hbig : 5 * (I.m * K0 (16 * I.m * q) + (16 * I.m * q) ^ 3) * Δ *
      (2 * (I.m * K0 (16 * I.m * q) + (16 * I.m * q) ^ 3) * q ^ 7) ^ q ≤ OPT I) :
    let K₀ := I.m * K0 (16 * I.m * q) + (16 * I.m * q) ^ 3
    let cs := candsOf corPts K0 I.m q K₀ I Δ
    cs.length ≤ q ∧ (∀ cd ∈ cs, 1 ≤ cd.2 ∧ cd.2 ≤ Δ * (2 * K₀ * q ^ 7) ^ q) ∧
    ∃ cd ∈ cs, ∃ O : Sched I, cd.1.Certifies q Δ cd.2 O := by
  intro K₀' cs
  set k := 16 * I.m * q with hkdef
  set K₀ := I.m * K0 k + k ^ 3 with hK₀def
  have hk12 : 12 ≤ k := by
    have : 1 * 1 ≤ I.m * q := Nat.mul_le_mul hm (by omega)
    have e : 16 * I.m * q = 16 * (I.m * q) := by ring
    omega
  have hK1 : 1 ≤ K₀ := by
    have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hq1 : 1 ≤ q := by omega
  have hΓ1 : 1 ≤ 2 * K₀ * q ^ 7 := by
    have := Nat.one_le_pow 7 q hq1
    nlinarith
  have hK0big : K₀ ≤ 5 * K₀ * Δ * (2 * K₀ * q ^ 7) ^ q := by
    have h1 : 1 ≤ (2 * K₀ * q ^ 7) ^ q := Nat.one_le_pow _ _ hΓ1
    calc K₀ = 1 * K₀ * 1 * 1 := by ring
      _ ≤ 5 * K₀ * Δ * (2 * K₀ * q ^ 7) ^ q := by gcongr; all_goals omega
  have hk3 : k ^ 3 ≤ OPT I := by omega
  obtain ⟨hv, σ, hσF, hσS, hblk, hcap, hnb⟩ := h k hk12 I hI hk3
  have hS0 : 0 < (lineJobs σ).card := by
    have hO1 : (1 : ℝ) ≤ OPT I := by
      have : 1 ≤ OPT I := le_trans (Nat.one_le_pow _ _ (by omega)) hk3
      exact_mod_cast this
    have hk' : (6 : ℝ) / k ≤ 1 / 2 := by
      have : (12 : ℝ) ≤ k := by exact_mod_cast hk12
      rw [div_le_iff₀ (by linarith)]; linarith
    have : (0 : ℝ) < (lineJobs σ).card := by nlinarith
    exact_mod_cast this
  obtain ⟨j0, hj0⟩ := Finset.card_pos.1 hS0
  have hT : 0 < I.T := by
    have := d_le_T I j0
    have := (hI j0).2
    omega
  set pts := corPts k I with hpts
  have h0mem : 0 ∈ pts := by
    obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 hv.2.1
    rw [hys]; exact List.mem_cons_self
  have hc0 : (elemList I.T pts).getD 0 0 = 0 := elemList_getD_zero h0mem
  have hcr : (elemList I.T pts).getD ((elemList I.T pts).length - 1) 0 = I.T := elemList_getD_last hT
  have hcm : ∀ a < (elemList I.T pts).length - 1,
      (elemList I.T pts).getD a 0 < (elemList I.T pts).getD (a + 1) 0 := fun a ha => elemList_strict ha
  have hcs : cs = (List.range q).map fun l =>
      (levelPart I.T ((elemList I.T pts).length - 1) (lvG Δ (2 * K₀ * q ^ 7) l) (2 * K₀ * q ^ 7)
        (fun a => (elemList I.T pts).getD a 0) hc0 hcr hcm lvG_pos,
       2 * Δ * (2 * K₀ * q ^ 7) ^ l * K₀) := by
    show candsOf corPts K0 I.m q K₀ I Δ = _
    unfold candsOf
    rw [dif_pos ⟨hc0, hcr, hcm⟩]
  obtain ⟨hal, hcnt, hcount⟩ := merge_core hI hT hv hσF hblk hcap
  have hlen := elemList_length_le hm hT hv
  have hr_nb : (elemList I.T pts).length - 1 ≤ numBlocks pts := by unfold numBlocks; omega
  obtain ⟨hopt, hden⟩ := partA_arith hq hm hσS hcount hr_nb hnb
  have hcnt' : ∀ a < (elemList I.T pts).length - 1,
      (elemJobs (fun a => (elemList I.T pts).getD a 0) (mergeSched I (fun a => (elemList I.T pts).getD a 0)
        ((elemList I.T pts).length - 1) σ) a).card ≤ K₀ := fun a ha => by
    have := hcnt a ha
    omega
  obtain ⟨l, hl, O', hcert⟩ := levels_certify (τ := fun a => (elemList I.T pts).getD a 0)
    (r := (elemList I.T pts).length - 1) hI hq hK1 hΔ hm hc0 hcr hcm _ (mergeSched_feasible hI hσF)
    hal hcnt' hopt hden hbig
  rw [hcs]
  refine ⟨by simp, ?_, ⟨_, List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩, O', hcert⟩⟩
  intro cd hcd
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hcd
  have hl'q := List.mem_range.1 hl'
  have h2K : 2 * K₀ ≤ 2 * K₀ * q ^ 7 := Nat.le_mul_of_pos_right _ (by positivity)
  have hGl : 1 ≤ (2 * K₀ * q ^ 7) ^ l' := Nat.one_le_pow _ _ hΓ1
  refine ⟨?_, ?_⟩
  · show 1 ≤ 2 * Δ * (2 * K₀ * q ^ 7) ^ l' * K₀
    have : 1 * 1 * 1 * 1 ≤ 2 * Δ * (2 * K₀ * q ^ 7) ^ l' * K₀ := by gcongr; all_goals omega
    omega
  · show 2 * Δ * (2 * K₀ * q ^ 7) ^ l' * K₀ ≤ Δ * (2 * K₀ * q ^ 7) ^ q
    calc 2 * Δ * (2 * K₀ * q ^ 7) ^ l' * K₀ = Δ * ((2 * K₀ * q ^ 7) ^ l' * (2 * K₀)) := by ring
      _ ≤ Δ * ((2 * K₀ * q ^ 7) ^ l' * (2 * K₀ * q ^ 7)) := by gcongr
      _ = Δ * (2 * K₀ * q ^ 7) ^ (l' + 1) := by ring
      _ ≤ Δ * (2 * K₀ * q ^ 7) ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hΓ1 hl'q)
def candsEncL (L : List ℕ) (T q K₀ Δ : ℕ) : List ℤ :=
  if L.getD 0 0 = 0 ∧ L.getD (L.length - 1) 0 = T ∧ ∀ a < L.length - 1, L.getD a 0 < L.getD (a + 1) 0 then
    [(q : ℤ)] ++ (List.range q).flatMap (fun l =>
      [((lvLen (L.length - 1) (lvG Δ (2 * K₀ * q ^ 7) l) : ℕ) : ℤ)] ++
      (List.range (lvLen (L.length - 1) (lvG Δ (2 * K₀ * q ^ 7) l) + 1)).map
        (fun c => ((L.getD (min (c * lvG Δ (2 * K₀ * q ^ 7) l) (L.length - 1)) 0 : ℕ) : ℤ)) ++
      (List.range (lvLen (L.length - 1) (lvG Δ (2 * K₀ * q ^ 7) l))).map
        (fun c => ((c / (2 * K₀ * q ^ 7) : ℕ) : ℤ)) ++
      [((2 * Δ * (2 * K₀ * q ^ 7) ^ l * K₀ : ℕ) : ℤ)])
  else [0]
theorem ofFn_val_eq {n : ℕ} (f : ℕ → ℤ) : List.ofFn (fun i : Fin n => f i) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
theorem merge_main (corPts : ℕ → Instance → List ℕ) (K0 : ℕ → ℕ) (h : Struct.CorSpec corPts K0) :
    ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, 100 ≤ q → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ I : Instance, I.Valid → I.m = m →
      ∀ Δ : ℕ, 1 ≤ Δ → 5 * K₀ * Δ * (2 * K₀ * q ^ 7) ^ q ≤ OPT I →
        let cs := candsOf corPts K0 m q K₀ I Δ
        cs.length ≤ q ∧ (∀ cd ∈ cs, 1 ≤ cd.2 ∧ cd.2 ≤ Δ * (2 * K₀ * q ^ 7) ^ q) ∧
        ∃ cd ∈ cs, ∃ O : Sched I, cd.1.Certifies q Δ cd.2 O := by
  intro m hm q hq
  refine ⟨m * K0 (16 * m * q) + (16 * m * q) ^ 3, ?_, ?_⟩
  · have : 1 ≤ (16 * m * q) ^ 3 := Nat.one_le_pow _ _ (by positivity)
    omega
  intro I hI hIm Δ hΔ hbig
  subst hIm
  exact merge_main_K corPts K0 h I hI hm q hq Δ hΔ hbig
theorem encCands_candsOf (corPts : ℕ → Instance → List ℕ) (K0 : ℕ → ℕ) (m q K₀ : ℕ) (I : Instance)
    (Δ : ℕ) : encCands (candsOf corPts K0 m q K₀ I Δ) =
      candsEncL (elemList I.T (corPts (16 * m * q) I)) I.T q K₀ Δ := by
  unfold candsOf candsEncL
  split_ifs with h
  · unfold encCands
    rw [List.length_map, List.length_range, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro l _
    unfold encPartition
    simp only [levelPart_len, List.append_assoc]
    congr 1
    congr 1
    · exact ofFn_val_eq (fun c => ((elemList I.T (corPts (16 * m * q) I)).getD
        (min (c * lvG Δ (2 * K₀ * q ^ 7) l) ((elemList I.T (corPts (16 * m * q) I)).length - 1)) 0 : ℤ))
    · congr 1
      exact ofFn_val_eq (fun c => ((c / (2 * K₀ * q ^ 7) : ℕ) : ℤ))
  · rfl
end MRG
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput.MRG
open Alg M1 Struct
theorem foldr_max_le_iff (l : List ℕ) (b : ℕ) : l.foldr max 0 ≤ b ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.foldr_cons, ih]
theorem tL_ofInst (I : Instance) : tL (ofInst I) = I.T := by
  unfold tL ofInst Instance.T
  simp only [List.map_ofFn]
  apply le_antisymm
  · rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact Finset.le_sup (f := I.d) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    exact (foldr_max_le_iff _ _).1 le_rfl _ (List.mem_ofFn.2 ⟨j, rfl⟩)
theorem elemL_sorted (T : ℕ) (pts : List ℕ) : (elemL T pts).SortedLT := by
  have hp : (elemL T pts).Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (((pts.map (· % T)) ++ [T]).dedup)
    exact this.imp (by intro a b h; simpa using h)
  have hn : (elemL T pts).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)
  exact hp.sortedLE.sortedLT_of_nodup hn
theorem elemL_eq (T : ℕ) (pts : List ℕ) : elemL T pts = elemList T pts := by
  apply (elemL_sorted T pts).eq_of_mem_iff elemList_sorted
  intro x
  rw [mem_elemList]
  unfold elemL
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_dedup]
  simp [or_comm]
theorem okL_iff (E : List ℕ) (T : ℕ) : okL E T = true ↔
    (E.getD 0 0 = 0 ∧ E.getD (E.length - 1) 0 = T ∧ ∀ a < E.length - 1, E.getD a 0 < E.getD (a + 1) 0) := by
  unfold okL
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]
def plOf {T : ℕ} (P : Partition T) : PartL := (List.ofFn P.pt, List.ofFn P.sb)
theorem partOf_plOf {T : ℕ} (P : Partition T) : PartOf (plOf P) P := by
  refine ⟨by simp [plOf], by simp [plOf], ?_, ?_⟩
  · intro i; unfold plOf; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  · intro k; unfold plOf; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
theorem ofFn_val_eqN {n : ℕ} (f : ℕ → ℕ) : List.ofFn (fun i : Fin n => f i) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
theorem candsLK_eq (corPtsL : ℕ × LInst → List ℕ) (K0 : ℕ → ℕ) (I : Instance) (q Δ fuel : ℕ)
    (hf : q ≤ fuel) (hk : 16 * I.m * q ≤ fuel) :
    candsLK corPtsL K0 (q, Δ, fuel, ofInst I) =
      (candsOf (fun k I => corPtsL (k, ofInst I)) K0 I.m q
          (I.m * K0 (16 * I.m * q) + (16 * I.m * q) ^ 3) I Δ).map fun cd => (plOf cd.1, cd.2) := by
  unfold candsLK candsOf
  simp only [tL_ofInst, elemL_eq, min_eq_left hf]
  have hm : (ofInst I).1 = I.m := rfl
  simp only [hm]
  split_ifs with h1 h2 h2
  · rw [List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp, plOf, Prod.mk.injEq, and_true]
    constructor
    · exact (ofFn_val_eqN (n := lvLen _ _ + 1) _).symm
    · exact (ofFn_val_eqN (n := lvLen _ _) _).symm
  · exact absurd ((okL_iff _ _).1 h1.2) h2
  · exact absurd ⟨hk, (okL_iff _ _).2 h2⟩ h1
  · rfl
theorem cands1_correct (corPtsL : ℕ × LInst → List ℕ) (K0 : ℕ → ℕ)
    (h : CorSpec (fun k I => corPtsL (k, ofInst I)) K0) :
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H0 e Kc : ℕ, ∀ Δ : ℕ, 1 ≤ Δ → ∀ I : Instance, I.Valid → 1 ≤ I.m →
      I.m ≤ mb → H0 * Δ ≤ OPT I → ∀ fuel : ℕ, ((I.n + 2) * (Δ + 2)) ^ e ≤ fuel →
      (∀ cd ∈ candsLK corPtsL K0 (q, Δ, fuel, ofInst I), cd.2 ≤ Kc * Δ) ∧
      ∃ cd ∈ candsLK corPtsL K0 (q, Δ, fuel, ofInst I), ∃ P : Partition I.T, PartOf cd.1 P ∧ 1 ≤ cd.2 ∧
        ∃ O : Sched I, P.Certifies q Δ cd.2 O := by
  intro q hq mb
  let Kf : ℕ → ℕ := fun m => m * K0 (16 * m * q) + (16 * m * q) ^ 3
  refine ⟨∑ m ∈ Finset.range (mb + 1), 5 * Kf m * (2 * Kf m * q ^ 7) ^ q, 16 * mb * q + q,
    ∑ m ∈ Finset.range (mb + 1), (2 * Kf m * q ^ 7) ^ q, ?_⟩
  intro Δ hΔ I hI hm hmb hH fuel hfuel
  have hmem : I.m ∈ Finset.range (mb + 1) := Finset.mem_range.2 (by omega)
  have hefuel : 16 * mb * q + q ≤ fuel := by
    have h1 : 16 * mb * q + q < 2 ^ (16 * mb * q + q) := Nat.lt_two_pow_self
    have h2 : 2 ^ (16 * mb * q + q) ≤ ((I.n + 2) * (Δ + 2)) ^ (16 * mb * q + q) :=
      Nat.pow_le_pow_left (by nlinarith) _
    omega
  have hq_fuel : q ≤ fuel := by omega
  have hk_fuel : 16 * I.m * q ≤ fuel := by
    have : 16 * I.m * q ≤ 16 * mb * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmb)
    omega
  have hbig : 5 * Kf I.m * Δ * (2 * Kf I.m * q ^ 7) ^ q ≤ OPT I := by
    have := Finset.single_le_sum (f := fun m => 5 * Kf m * (2 * Kf m * q ^ 7) ^ q)
      (fun _ _ => Nat.zero_le _) hmem
    calc 5 * Kf I.m * Δ * (2 * Kf I.m * q ^ 7) ^ q
        = (5 * Kf I.m * (2 * Kf I.m * q ^ 7) ^ q) * Δ := by ring
      _ ≤ (∑ m ∈ Finset.range (mb + 1), 5 * Kf m * (2 * Kf m * q ^ 7) ^ q) * Δ :=
          Nat.mul_le_mul_right _ this
      _ ≤ OPT I := hH
  obtain ⟨_, hbd, cd, hcd, O, hO⟩ := merge_main_K _ K0 h I hI hm q hq Δ hΔ hbig
  rw [candsLK_eq corPtsL K0 I q Δ fuel hq_fuel hk_fuel]
  have hKc : (2 * Kf I.m * q ^ 7) ^ q ≤ ∑ m ∈ Finset.range (mb + 1), (2 * Kf m * q ^ 7) ^ q :=
    Finset.single_le_sum (f := fun m => (2 * Kf m * q ^ 7) ^ q) (fun _ _ => Nat.zero_le _) hmem
  refine ⟨?_, ⟨(plOf cd.1, cd.2), List.mem_map.2 ⟨cd, hcd, rfl⟩, cd.1, partOf_plOf _, (hbd cd hcd).1,
    O, hO⟩⟩
  intro cd' hcd'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcd'
  calc c.2 ≤ Δ * (2 * Kf I.m * q ^ 7) ^ q := (hbd c hc).2
    _ = (2 * Kf I.m * q ^ 7) ^ q * Δ := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hKc
open Turing Turing.MultiTapeTM in
theorem exists_cands1_of (corPtsL : ℕ × LInst → List ℕ) (K0 : ℕ → ℕ)
    (h : CorSpec (fun k I => corPtsL (k, ofInst I)) K0)
    (hpt : ComputableInPolyTime (candsLK corPtsL K0) (encPair encNat (encPair encNat (encPair encUnary encL)))
      (encList (encPair encPL encNat))) :
    ∃ cands : ℕ × ℕ × ℕ × LInst → List (PartL × ℕ),
    ComputableInPolyTime cands (encPair encNat (encPair encNat (encPair encUnary encL)))
      (encList (encPair encPL encNat)) ∧
    ∀ q : ℕ, 100 ≤ q → ∀ mb : ℕ, ∃ H0 e Kc : ℕ, ∀ Δ : ℕ, 1 ≤ Δ → ∀ I : Instance, I.Valid → 1 ≤ I.m →
      I.m ≤ mb → H0 * Δ ≤ OPT I → ∀ fuel : ℕ, ((I.n + 2) * (Δ + 2)) ^ e ≤ fuel →
      (∀ cd ∈ cands (q, Δ, fuel, ofInst I), cd.2 ≤ Kc * Δ) ∧
      ∃ cd ∈ cands (q, Δ, fuel, ofInst I), ∃ P : Partition I.T, PartOf cd.1 P ∧ 1 ≤ cd.2 ∧
        ∃ O : Sched I, P.Certifies q Δ cd.2 O :=
  ⟨candsLK corPtsL K0, hpt, cands1_correct corPtsL K0 h⟩
end CoordBoundaries.Throughput.MRG
end
section
open Classical
namespace CoordBoundaries.Throughput.MRG
open Alg
theorem tP_eq (L : LInst) : tP L = tL L := by
  unfold tP tL
  generalize L.2.map (fun x => x.2.2) = l
  rcases List.eq_nil_or_concat l with rfl | _
  · rfl
  · have hmem : l.foldr max 0 ∈ l ∨ l.foldr max 0 = 0 := by
      clear * -
      induction l with
      | nil => right; rfl
      | cons a l ih =>
        rw [List.foldr_cons]
        rcases le_total a (l.foldr max 0) with h | h
        · rw [max_eq_right h]
          rcases ih with h' | h'
          · left; exact List.mem_cons_of_mem _ h'
          · rw [h'] at h ⊢; left; have : a = 0 := by omega
            rw [this]; exact List.mem_cons_self
        · rw [max_eq_left h]; left; exact List.mem_cons_self
    have hall : ∀ x ∈ l, x ≤ l.foldr max 0 := (foldr_max_le_iff l _).1 le_rfl
    rcases hmem with hm | hm
    · 
      have hne : l.filter (fun d => l.all fun e => decide (e ≤ d)) ≠ [] := by
        intro he
        have : l.foldr max 0 ∈ l.filter (fun d => l.all fun e => decide (e ≤ d)) := by
          rw [List.mem_filter]; exact ⟨hm, by simpa using hall⟩
        rw [he] at this; simp at this
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      rw [hy, List.headD_cons]
      have hy' : y ∈ l.filter (fun d => l.all fun e => decide (e ≤ d)) := by rw [hy]; exact List.mem_cons_self
      rw [List.mem_filter] at hy'
      obtain ⟨hy1, hy2⟩ := hy'
      simp only [List.all_eq_true, decide_eq_true_eq] at hy2
      exact le_antisymm (hall y hy1) (hy2 _ hm)
    · 
      rw [hm]
      rcases List.eq_nil_or_concat l with rfl | _
      · rfl
      · cases hl : l.filter (fun d => l.all fun e => decide (e ≤ d)) with
        | nil => rfl
        | cons y ys =>
          have : y ∈ l := (List.mem_filter.1 (by rw [hl]; exact List.mem_cons_self)).1
          have := hall y this
          rw [hm] at this
          simp only [List.headD_cons]; omega
section SortP
def rk (D : List ℕ) (y : ℕ) : ℕ := D.countP (fun z => decide (z < y))
theorem countP_lt_of {l : List ℕ} {p q : ℕ → Bool} (h : ∀ x ∈ l, p x → q x)
    (h2 : ∃ a ∈ l, q a ∧ ¬ p a) : l.countP p < l.countP q := by
  induction l with
  | nil => obtain ⟨a, ha, _⟩ := h2; simp at ha
  | cons b l ih =>
    rw [List.countP_cons, List.countP_cons]
    have hm := List.countP_mono_left (l := l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨a, ha, hq, hp⟩ := h2
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp [hq, hp]; omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨a, ha', hq, hp⟩
      have hb := h b List.mem_cons_self
      by_cases hpb : p b = true
      · simp [hpb, hb hpb]
        omega
      · rw [if_neg hpb]; split_ifs <;> omega
theorem rk_lt_rk {D : List ℕ} {y y' : ℕ} (hy : y ∈ D) (h : y < y') : rk D y < rk D y' := by
  unfold rk
  apply countP_lt_of
  · intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; omega
  · exact ⟨y, hy, by simpa using h, by simp⟩
theorem rk_lt_length {D : List ℕ} {y : ℕ} (hy : y ∈ D) : rk D y < D.length := by
  unfold rk
  rw [List.countP_lt_length_iff]
  exact ⟨y, hy, by simp⟩
theorem rk_inj {D : List ℕ} {y y' : ℕ} (hy : y ∈ D) (hy' : y' ∈ D) (h : rk D y = rk D y') : y = y' := by
  rcases lt_trichotomy y y' with h1 | h1 | h1
  · have := rk_lt_rk hy h1; omega
  · exact h1
  · have := rk_lt_rk hy' h1; omega
theorem rk_surj {D : List ℕ} (hD : D.Nodup) {i : ℕ} (hi : i < D.length) : ∃ y ∈ D, rk D y = i := by
  have hsub : D.toFinset.image (rk D) ⊆ Finset.range D.length := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (rk_lt_length (List.mem_toFinset.1 hy))
  have hcard : (Finset.range D.length).card ≤ (D.toFinset.image (rk D)).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h => rk_inj (List.mem_toFinset.1 ha)
      (List.mem_toFinset.1 hb) h), List.toFinset_card_of_nodup hD, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : i ∈ D.toFinset.image (rk D) := by rw [heq]; exact Finset.mem_range.2 hi
  obtain ⟨y, hy, hyi⟩ := Finset.mem_image.1 this
  exact ⟨y, List.mem_toFinset.1 hy, hyi⟩
def selR (D : List ℕ) (i : ℕ) : ℕ := (D.find? (fun y => decide (D.countP (fun z => decide (z < y)) = i))).getD 0
theorem selR_spec {D : List ℕ} (hD : D.Nodup) {i : ℕ} (hi : i < D.length) :
    selR D i ∈ D ∧ rk D (selR D i) = i := by
  obtain ⟨y, hy, hyi⟩ := rk_surj hD hi
  have hs : (D.find? (fun y => decide (D.countP (fun z => decide (z < y)) = i))).isSome :=
    List.find?_isSome.2 ⟨y, hy, by simpa [rk] using hyi⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
  unfold selR
  rw [ha, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some ha, by simpa [rk] using List.find?_some ha⟩
theorem sortP_eq_map (A : List ℕ) : sortP A =
    (List.range (A.eraseDupsBy (fun a b => decide (a = b))).length).map
      (selR (A.eraseDupsBy (fun a b => decide (a = b)))) := rfl
theorem sortP_sorted (A : List ℕ) : (sortP A).SortedLT := by
  rw [sortP_eq_map]
  have hD := List.nodup_eraseDupsBy_eq A
  generalize A.eraseDupsBy (fun a b => decide (a = b)) = D at hD ⊢
  apply List.Pairwise.sortedLT
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j hi hj hij
  rw [List.mem_range] at hi hj
  obtain ⟨hi1, hi2⟩ := selR_spec hD hi
  obtain ⟨hj1, hj2⟩ := selR_spec hD hj
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with h | h
  · have := rk_lt_rk hj1 h; omega
  · rw [h] at hj2; omega
theorem mem_sortP (A : List ℕ) (x : ℕ) : x ∈ sortP A ↔ x ∈ A := by
  rw [sortP_eq_map, ← List.mem_eraseDupsBy_eq (l := A)]
  have hD := List.nodup_eraseDupsBy_eq A
  generalize A.eraseDupsBy (fun a b => decide (a = b)) = D at hD ⊢
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact (selR_spec hD (List.mem_range.1 hi)).1
  · intro hx
    have hi := rk_lt_length hx
    obtain ⟨h1, h2⟩ := selR_spec hD hi
    exact List.mem_map.2 ⟨rk D x, List.mem_range.2 hi, rk_inj h1 hx h2⟩
theorem sortP_eq_elemList (T : ℕ) (pts : List ℕ) :
    sortP ((pts.map (· % T)) ++ [T]) = elemList T pts := by
  apply (sortP_sorted _).eq_of_mem_iff elemList_sorted
  intro x
  rw [mem_sortP, mem_elemList]
  simp [or_comm]
end SortP
theorem range_filter_lt (n m : ℕ) :
    (List.range n).filter (fun c => decide (c < m)) = List.range (min m n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : n < m
    · rw [min_eq_right (by omega), min_eq_right (by omega), List.range_succ]; simp [h]
    · rw [min_eq_left (by omega), min_eq_left (by omega)]; simp [h]
theorem range_filter_le (n m : ℕ) :
    (List.range n).filter (fun c => decide (c ≤ m)) = List.range (min (m + 1) n) := by
  rw [← range_filter_lt]; congr 1; funext c; simp
theorem lvLen_le {r g : ℕ} (hg : 0 < g) : lvLen r g ≤ r := by
  unfold lvLen
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.div_eq_of_lt (by omega)]
  · have h1 : r ≤ r * g := Nat.le_mul_of_pos_right _ hg
    have : (r + g - 1) / g < r + 1 := by
      rw [Nat.div_lt_iff_lt_mul hg, Nat.add_mul, one_mul]; omega
    omega
theorem candsP_eq (corPtsL : ℕ × LInst → List ℕ) (x : ℕ × ℕ × ℕ × LInst) :
    candsP corPtsL x = candsLK corPtsL (fun k => 4 * k ^ (k ^ 2 + 3)) x := by
  obtain ⟨q, Δ, fuel, L⟩ := x
  unfold candsP candsLK
  simp only [tP_eq]
  by_cases hg : 16 * L.1 * q ≤ fuel
  · rw [min_eq_right hg, sortP_eq_elemList, ← elemL_eq]
    simp only [hg, decide_true, Bool.true_and, true_and]
    split_ifs with h
    · rw [range_filter_lt, min_comm]
      apply List.map_congr_left
      intro l _
      unfold levP
      rw [range_filter_le, range_filter_lt,
        min_eq_left (Nat.succ_le_succ ((lvLen_le lvG_pos).trans (Nat.sub_le _ _))),
        min_eq_left (Nat.le_succ_of_le ((lvLen_le lvG_pos).trans (Nat.sub_le _ _)))]
    · rfl
  · simp only [hg, decide_false, Bool.false_and, false_and, if_false]
    rfl
end CoordBoundaries.Throughput.MRG
end


