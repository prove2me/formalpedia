-- Prove2me | Definitions.hex_7b.hex_c8.Def_CCT_TM_SORT
-- name    : CCT_TM_SORT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:18:51.163889+00:00
-- url     : https://prove2.me/theorems/7bc8de1c-493c-4c8b-8b0d-0f26114b3f8a
-- title:
--   Verified bottom-up merge sort
-- statement:
--   A verified bottom-up merge sort for the structured word machine: it outputs a permutation of $0,\dots,N-1$ that sorts the keys stably, in $O(N\log N)$ steps.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def srt_seg (f : ℕ → ℕ) (lo len : ℕ) : List ℕ := (List.range len).map (fun t => f (lo + t))

theorem srt_seg_length (f : ℕ → ℕ) (lo len : ℕ) : (srt_seg f lo len).length = len := by
  simp [srt_seg]

theorem srt_seg_zero (f : ℕ → ℕ) (lo : ℕ) : srt_seg f lo 0 = [] := by simp [srt_seg]

theorem srt_seg_succ (f : ℕ → ℕ) (lo len : ℕ) :
    srt_seg f lo (len + 1) = srt_seg f lo len ++ [f (lo + len)] := by
  simp [srt_seg, List.range_succ]

theorem srt_seg_cons (f : ℕ → ℕ) (lo len : ℕ) :
    srt_seg f lo (len + 1) = f lo :: srt_seg f (lo + 1) len := by
  simp only [srt_seg, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left; intro t _; simp only [Function.comp_apply]; congr 1; omega

theorem srt_seg_add (f : ℕ → ℕ) (lo a b : ℕ) :
    srt_seg f lo (a + b) = srt_seg f lo a ++ srt_seg f (lo + a) b := by
  induction b with
  | zero => simp [srt_seg_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, srt_seg_succ, ih, srt_seg_succ, List.append_assoc, Nat.add_assoc]

theorem srt_seg_congr {f g : ℕ → ℕ} {lo len : ℕ} (h : ∀ t < len, f (lo + t) = g (lo + t)) :
    srt_seg f lo len = srt_seg g lo len := by
  unfold srt_seg; apply List.map_congr_left; intro t ht; exact h t (List.mem_range.1 ht)

theorem srt_seg_getElem (f : ℕ → ℕ) (lo len t : ℕ) (ht : t < (srt_seg f lo len).length) :
    (srt_seg f lo len)[t] = f (lo + t) := by
  simp [srt_seg]

theorem srt_seg_mem {f : ℕ → ℕ} {lo len x : ℕ} :
    x ∈ srt_seg f lo len ↔ ∃ t < len, f (lo + t) = x := by
  simp [srt_seg]

def srt_le (kf : ℕ → ℕ) : ℕ → ℕ → Bool := fun a b => decide (kf a ≤ kf b)

theorem srt_merge_L (kf : ℕ → ℕ) (x : ℕ) (xs ys : List ℕ)
    (h : ys = [] ∨ ∃ y ys', ys = y :: ys' ∧ kf x ≤ kf y) :
    List.merge (x :: xs) ys (srt_le kf) = x :: List.merge xs ys (srt_le kf) := by
  rcases h with rfl | ⟨y, ys', rfl, hle⟩
  · simp [List.merge_right]
  · rw [List.cons_merge_cons, if_pos (by simp [srt_le, hle])]

theorem srt_merge_R (kf : ℕ → ℕ) (y : ℕ) (xs ys : List ℕ)
    (h : xs = [] ∨ ∃ x xs', xs = x :: xs' ∧ ¬ kf x ≤ kf y) :
    List.merge xs (y :: ys) (srt_le kf) = y :: List.merge xs ys (srt_le kf) := by
  rcases h with rfl | ⟨x, xs', rfl, hle⟩
  · simp [List.nil_merge]
  · rw [List.cons_merge_cons, if_neg (by simp [srt_le, hle])]

theorem srt_merge_sorted (kf : ℕ → ℕ) (l l' : List ℕ) (h1 : l.Pairwise (fun a b => kf a ≤ kf b))
    (h2 : l'.Pairwise (fun a b => kf a ≤ kf b)) :
    (List.merge l l' (srt_le kf)).Pairwise (fun a b => kf a ≤ kf b) := by
  have : Std.Total (fun a b : ℕ => kf a ≤ kf b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans ℕ (fun a b : ℕ => kf a ≤ kf b) := ⟨fun a b c h h' => le_trans h h'⟩
  exact List.Pairwise.merge h1 h2

theorem srt_merge_perm (kf : ℕ → ℕ) (l l' : List ℕ) :
    (List.merge l l' (srt_le kf)).Perm (l ++ l') := List.merge_perm_append _

def srt_bs (kf : ℕ → ℕ) (g : ℕ → ℕ) (w n : ℕ) : Prop :=
  ∀ a b, a < b → b < n → a / w = b / w → kf (g a) ≤ kf (g b)

theorem srt_seg_pairwise_iff (kf f : ℕ → ℕ) (lo len : ℕ) :
    (srt_seg f lo len).Pairwise (fun a b => kf a ≤ kf b) ↔
      ∀ a b, a < b → b < len → kf (f (lo + a)) ≤ kf (f (lo + b)) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h a b hab hb
    have := h a b (by rw [srt_seg_length]; omega) (by rw [srt_seg_length]; omega) hab
    rwa [srt_seg_getElem, srt_seg_getElem] at this
  · intro h a b ha hb hab
    rw [srt_seg_getElem, srt_seg_getElem]
    rw [srt_seg_length] at ha hb
    exact h a b hab hb

variable {K : ℕ}

theorem srt_seq {s : HS} {r : List HS} {A : ISt} {c c1 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : IRuns K s A c1 P1) (h2 : ∀ A1, P1 A1 → IRuns K (seqs r) A1 (c - c1) P2) (hc : c1 ≤ c) :
    IRuns K (seqs (s :: r)) A c P2 :=
  (IRuns.seqs_cons h1 h2).mono (by omega) (fun _ h => h)

theorem srt_nil {A : ISt} {c : ℕ} {P : ISt → Prop} (h : P A) : IRuns K (seqs []) A c P :=
  (IRuns.seqs_nil A).mono (Nat.zero_le _) (fun _ e => e ▸ h)

theorem srt_ite {x : Fin NV} {a b : HS} {A : ISt} {c : ℕ} {P : ISt → Prop}
    (ha : A.v x < 0 → IRuns K a A (c - 5) P) (hb : ¬ A.v x < 0 → IRuns K b A (c - 5) P)
    (hc : 5 ≤ c) : IRuns K (.ite x a b) A c P :=
  (IRuns.ite ha hb).mono (by omega) (fun _ h => h)

theorem srt_skip {A : ISt} {c : ℕ} {P : ISt → Prop} (h : P A) : IRuns K .skip A c P :=
  (IRuns.skip A).mono (Nat.zero_le _) (fun _ e => e ▸ h)

theorem srt_cost {s : HS} {A : ISt} {c c' : ℕ} {P : ISt → Prop} (h : IRuns K s A c P) (hc : c ≤ c') :
    IRuns K s A c' P := h.mono hc (fun _ h => h)

theorem srt_fr_setv {vs : List (Fin NV)} {as : List (Fin NA)} {A0 A : ISt} (h : Fr vs as A0 A)
    {x : Fin NV} (hx : x ∈ vs) (w : ℤ) : Fr vs as A0 (A.setv x w) := by
  refine ⟨fun y hy => ?_, h.2.1, h.2.2⟩
  simp only [ISt.setv_v]
  rw [if_neg (by rintro rfl; exact hy hx)]; exact h.1 y hy

theorem srt_fr_seta {vs : List (Fin NV)} {as : List (Fin NA)} {A0 A : ISt} (h : Fr vs as A0 A)
    {t : Fin NA} (ht : t ∈ as) (k : ℕ) (w : ℤ) : Fr vs as A0 (A.seta t k w) := by
  refine ⟨h.1, fun s hs => ?_, h.2.2⟩
  funext l
  simp only [ISt.seta_a]
  rw [if_neg (by rintro ⟨rfl, -⟩; exact hs ht)]; exact congrFun (h.2.1 s hs) l

theorem srt_mem_scratch (x : Fin NV) (hx : x.val < 10) : x ∈ scratchV 10 := by
  unfold scratchV; simp [List.mem_filter, hx]

theorem srt_not_mem_scratch (x : Fin NV) (hx : 10 ≤ x.val) : x ∉ scratchV 10 := by
  unfold scratchV; simp [List.mem_filter]; omega

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def srW : Fin NV := 0
def srLo : Fin NV := 1
def srMid : Fin NV := 2
def srHi : Fin NV := 3
def srI : Fin NV := 4
def srJ : Fin NV := 5
def srC : Fin NV := 6
def srT1 : Fin NV := 7
def srT2 : Fin NV := 8
def srT3 : Fin NV := 9

@[simp] theorem srt_ne_srW_srLo : (srW : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srW_srMid : (srW : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srW_srHi : (srW : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srW_srI : (srW : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srW_srJ : (srW : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srW_srC : (srW : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srW_srT1 : (srW : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srW_srT2 : (srW : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srW_srT3 : (srW : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srW_vONE : (srW : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srLo_srW : (srLo : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srLo_srMid : (srLo : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srLo_srHi : (srLo : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srLo_srI : (srLo : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srLo_srJ : (srLo : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srLo_srC : (srLo : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srLo_srT1 : (srLo : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srLo_srT2 : (srLo : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srLo_srT3 : (srLo : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srLo_vONE : (srLo : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srMid_srW : (srMid : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srMid_srLo : (srMid : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srMid_srHi : (srMid : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srMid_srI : (srMid : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srMid_srJ : (srMid : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srMid_srC : (srMid : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srMid_srT1 : (srMid : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srMid_srT2 : (srMid : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srMid_srT3 : (srMid : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srMid_vONE : (srMid : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srHi_srW : (srHi : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srHi_srLo : (srHi : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srHi_srMid : (srHi : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srHi_srI : (srHi : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srHi_srJ : (srHi : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srHi_srC : (srHi : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srHi_srT1 : (srHi : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srHi_srT2 : (srHi : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srHi_srT3 : (srHi : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srHi_vONE : (srHi : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srI_srW : (srI : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srI_srLo : (srI : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srI_srMid : (srI : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srI_srHi : (srI : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srI_srJ : (srI : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srI_srC : (srI : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srI_srT1 : (srI : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srI_srT2 : (srI : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srI_srT3 : (srI : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srI_vONE : (srI : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srJ_srW : (srJ : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srJ_srLo : (srJ : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srJ_srMid : (srJ : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srJ_srHi : (srJ : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srJ_srI : (srJ : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srJ_srC : (srJ : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srJ_srT1 : (srJ : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srJ_srT2 : (srJ : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srJ_srT3 : (srJ : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srJ_vONE : (srJ : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srC_srW : (srC : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srC_srLo : (srC : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srC_srMid : (srC : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srC_srHi : (srC : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srC_srI : (srC : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srC_srJ : (srC : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srC_srT1 : (srC : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srC_srT2 : (srC : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srC_srT3 : (srC : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srC_vONE : (srC : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srT1_srW : (srT1 : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srT1_srLo : (srT1 : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srT1_srMid : (srT1 : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srT1_srHi : (srT1 : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srT1_srI : (srT1 : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srT1_srJ : (srT1 : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srT1_srC : (srT1 : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srT1_srT2 : (srT1 : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srT1_srT3 : (srT1 : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srT1_vONE : (srT1 : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srT2_srW : (srT2 : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srT2_srLo : (srT2 : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srT2_srMid : (srT2 : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srT2_srHi : (srT2 : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srT2_srI : (srT2 : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srT2_srJ : (srT2 : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srT2_srC : (srT2 : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srT2_srT1 : (srT2 : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srT2_srT3 : (srT2 : Fin NV) ≠ srT3 := by decide
@[simp] theorem srt_ne_srT2_vONE : (srT2 : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_srT3_srW : (srT3 : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_srT3_srLo : (srT3 : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_srT3_srMid : (srT3 : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_srT3_srHi : (srT3 : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_srT3_srI : (srT3 : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_srT3_srJ : (srT3 : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_srT3_srC : (srT3 : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_srT3_srT1 : (srT3 : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_srT3_srT2 : (srT3 : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_srT3_vONE : (srT3 : Fin NV) ≠ vONE := by decide
@[simp] theorem srt_ne_vONE_srW : (vONE : Fin NV) ≠ srW := by decide
@[simp] theorem srt_ne_vONE_srLo : (vONE : Fin NV) ≠ srLo := by decide
@[simp] theorem srt_ne_vONE_srMid : (vONE : Fin NV) ≠ srMid := by decide
@[simp] theorem srt_ne_vONE_srHi : (vONE : Fin NV) ≠ srHi := by decide
@[simp] theorem srt_ne_vONE_srI : (vONE : Fin NV) ≠ srI := by decide
@[simp] theorem srt_ne_vONE_srJ : (vONE : Fin NV) ≠ srJ := by decide
@[simp] theorem srt_ne_vONE_srC : (vONE : Fin NV) ≠ srC := by decide
@[simp] theorem srt_ne_vONE_srT1 : (vONE : Fin NV) ≠ srT1 := by decide
@[simp] theorem srt_ne_vONE_srT2 : (vONE : Fin NV) ≠ srT2 := by decide
@[simp] theorem srt_ne_vONE_srT3 : (vONE : Fin NV) ≠ srT3 := by decide

def srtTakeL (pm s1 : Fin NA) : HS :=
  seqs [.aget srT2 pm srI, .add srT3 srI srJ, .sub srT3 srT3 srMid, .aset s1 srT3 srT2,
        .add srI srI vONE]

def srtTakeR (pm s1 : Fin NA) : HS :=
  seqs [.aget srT2 pm srJ, .add srT3 srI srJ, .sub srT3 srT3 srMid, .aset s1 srT3 srT2,
        .add srJ srJ vONE]

def srtCmp (kk pm : Fin NA) : HS :=
  seqs [.aget srT2 pm srI, .aget srT2 kk srT2, .aget srT3 pm srJ, .aget srT3 kk srT3,
        .sub srT1 srT3 srT2]

def srtMergeBody (kk pm s1 : Fin NA) : HS :=
  seqs [ .sub srT1 srI srMid,
         .ite srT1
           (seqs [ .sub srT1 srJ srHi,
                   .ite srT1
                     (seqs [ srtCmp kk pm, .ite srT1 (srtTakeR pm s1) (srtTakeL pm s1) ])
                     (srtTakeL pm s1) ])
           (srtTakeR pm s1),
         .add srC srI srJ, .sub srC srC srMid, .sub srC srC srHi ]

def srtBase (pm s1 s2 : Fin NA) (A0 A : ISt) : Prop := Fr (scratchV 10) [pm, s1, s2] A0 A

structure SrtCtx (K : ℕ) (kk pm s1 s2 : Fin NA) (vn : Fin NV) (A0 : ISt) (N Kmax : ℕ)
    (kf : ℕ → ℕ) : Prop where
  nd : [kk, pm, s1, s2].Nodup
  hvn : 10 ≤ vn.val
  hN : A0.v vn = N
  hone : A0.v vONE = 1
  hkk : ∀ i < N, A0.a kk i = kf i ∧ kf i < Kmax
  room : Room K (2 * N + Kmax + 4)

section
variable {K : ℕ} {kk pm s1 s2 : Fin NA} {vn : Fin NV} {A0 : ISt} {N Kmax : ℕ} {kf : ℕ → ℕ}

theorem SrtCtx.vn_of (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {A : ISt}
    (hb : srtBase pm s1 s2 A0 A) : A.v vn = N := by
  rw [hb.1 vn (srt_not_mem_scratch _ cx.hvn)]; exact cx.hN

theorem SrtCtx.one_of (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {A : ISt}
    (hb : srtBase pm s1 s2 A0 A) : A.v vONE = 1 := by
  rw [hb.1 vONE (srt_not_mem_scratch _ (by decide))]; exact cx.hone

theorem SrtCtx.kk_of (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {A : ISt}
    (hb : srtBase pm s1 s2 A0 A) (i : ℕ) (hi : i < N) : A.a kk i = kf i := by
  have h := cx.nd
  have : kk ∉ [pm, s1, s2] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h; simpa using h.1
  rw [hb.2.1 kk this]; exact (cx.hkk i hi).1

theorem SrtCtx.s1_mem (_cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) : s1 ∈ [pm, s1, s2] := by simp

theorem SrtCtx.pm_ne_s1 (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) : pm ≠ s1 := by
  have h := cx.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
  exact fun e => h.2.1 (Or.inl e)

theorem SrtCtx.kK (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) :
    2 * (N : ℤ) + Kmax + 4 ≤ K := by
  have := cx.room; unfold Room at this; omega

theorem SrtCtx.win (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) (k : ℕ) (hk : k < N) :
    IWin K (k : ℤ) := by
  have := cx.room; unfold Room at this; unfold IWin; omega

theorem SrtCtx.kf_lt (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) (i : ℕ) (hi : i < N) :
    kf i < Kmax := (cx.hkk i hi).2

theorem srt_abs {a : ℤ} {K : ℕ} (h1 : -(K : ℤ) ≤ a) (h2 : a ≤ K) : |a| ≤ (K : ℤ) :=
  abs_le.mpr ⟨h1, h2⟩

def srtCore (pm s1 s2 : Fin NA) (A0 : ISt) (N : ℕ) (kf : ℕ → ℕ) (w lo mid hi : ℕ) (f g : ℕ → ℕ)
    (i j : ℕ) (h : ℕ → ℕ) (B : ISt) : Prop :=
  srtBase pm s1 s2 A0 B ∧ B.v srW = w ∧ B.v srLo = lo ∧ B.v srMid = mid ∧ B.v srHi = hi ∧
  (∀ k < N, B.a pm k = f k) ∧ B.v srI = i ∧ B.v srJ = j ∧ lo ≤ i ∧ i ≤ mid ∧ mid ≤ j ∧ j ≤ hi ∧
  (∀ k < i + j - mid, B.a s1 k = h k) ∧ (∀ k < lo, h k = g k) ∧
  srt_seg h lo (i + j - mid - lo) ++
      List.merge (srt_seg f i (mid - i)) (srt_seg f j (hi - j)) (srt_le kf)
    = List.merge (srt_seg f lo (mid - lo)) (srt_seg f mid (hi - mid)) (srt_le kf)

theorem srt_core_setv {w lo mid hi : ℕ} {f g : ℕ → ℕ} {i j : ℕ} {h : ℕ → ℕ} {B : ISt}
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B) (x : Fin NV) (hx : x.val < 10)
    (hx' : x ≠ srW ∧ x ≠ srLo ∧ x ≠ srMid ∧ x ≠ srHi ∧ x ≠ srI ∧ x ≠ srJ) (z : ℤ) :
    srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h (B.setv x z) := by
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, h7, rest⟩ := hc
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hx'
  refine ⟨srt_fr_setv hb (srt_mem_scratch x hx) z, ?_, ?_, ?_, ?_, h5, ?_, ?_, rest⟩ <;>
    simp only [ISt.setv_v] <;>
    first
    | (rw [if_neg (Ne.symm n1)]; exact h1)
    | (rw [if_neg (Ne.symm n2)]; exact h2)
    | (rw [if_neg (Ne.symm n3)]; exact h3)
    | (rw [if_neg (Ne.symm n4)]; exact h4)
    | (rw [if_neg (Ne.symm n5)]; exact h6)
    | (rw [if_neg (Ne.symm n6)]; exact h7)

theorem srt_core_L (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ} {f g : ℕ → ℕ}
    {i j : ℕ} {h : ℕ → ℕ} {C : ISt} (hN : hi ≤ N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h C) (him : i < mid)
    (hle : j = hi ∨ (j < hi ∧ kf (f i) ≤ kf (f j)))
    (h3 : C.v srT3 = ((i + j - mid : ℕ) : ℤ)) (h2 : C.v srT2 = f i) :
    srtCore pm s1 s2 A0 N kf w lo mid hi f g (i + 1) j (Function.update h (i + j - mid) (f i))
      ((C.seta s1 (C.v srT3).toNat (C.v srT2)).setv srI
        ((C.seta s1 (C.v srT3).toNat (C.v srT2)).v srI +
          (C.seta s1 (C.v srT3).toNat (C.v srT2)).v vONE)) := by
  obtain ⟨hb, hw, hlo, hmid, hhi, hpm, hI, hJ, l1, l2, l3, l4, hs1, hg, hseg⟩ := hc
  have hone := cx.one_of hb
  rw [h3, h2, Int.toNat_natCast]
  simp only [ISt.seta_v, hI, hone]
  have hfr : srtBase pm s1 s2 A0 (C.seta s1 (i + j - mid) (f i)) := srt_fr_seta hb cx.s1_mem _ _
  refine ⟨srt_fr_setv hfr (srt_mem_scratch srI (by decide)) _, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega, l3, l4, ?_, ?_, ?_⟩
  · simp [hw]
  · simp [hlo]
  · simp [hmid]
  · simp [hhi]
  · intro k' hk'
    simp only [ISt.setv_a, ISt.seta_a]
    rw [if_neg (fun e => cx.pm_ne_s1 e.1)]; exact hpm k' hk'
  · simp only [ISt.setv_v, ↓reduceIte]; push_cast; ring
  · simp [hJ]
  · intro k' hk'
    simp only [ISt.setv_a, ISt.seta_a, Function.update_apply]
    by_cases e : k' = i + j - mid
    · simp [e]
    · simp only [e, and_false, if_false]; exact hs1 k' (by omega)
  · intro k' hk'
    rw [Function.update_apply, if_neg (by omega)]; exact hg k' hk'
  · have e2 : srt_seg (Function.update h (i + j - mid) (f i)) lo (i + j - mid - lo)
        = srt_seg h lo (i + j - mid - lo) :=
      srt_seg_congr (fun t ht => by rw [Function.update_apply, if_neg (by omega)])
    have e3 : Function.update h (i + j - mid) (f i) (lo + (i + j - mid - lo)) = f i := by
      rw [Function.update_apply, if_pos (by omega)]
    rw [← hseg, show i + 1 + j - mid - lo = (i + j - mid - lo) + 1 by omega, srt_seg_succ, e2, e3,
      List.append_assoc, List.singleton_append, show mid - i = (mid - (i + 1)) + 1 by omega,
      srt_seg_cons, srt_merge_L]
    rcases hle with rfl | ⟨hjh, hkle⟩
    · left; rw [Nat.sub_self, srt_seg_zero]
    · right
      exact ⟨f j, srt_seg f (j + 1) (hi - (j + 1)),
        by rw [show hi - j = (hi - (j + 1)) + 1 by omega, srt_seg_cons], hkle⟩

theorem srt_core_R (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ} {f g : ℕ → ℕ}
    {i j : ℕ} {h : ℕ → ℕ} {C : ISt} (hN : hi ≤ N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h C) (hjh : j < hi)
    (hle : i = mid ∨ (i < mid ∧ ¬ kf (f i) ≤ kf (f j)))
    (h3 : C.v srT3 = ((i + j - mid : ℕ) : ℤ)) (h2 : C.v srT2 = f j) :
    srtCore pm s1 s2 A0 N kf w lo mid hi f g i (j + 1) (Function.update h (i + j - mid) (f j))
      ((C.seta s1 (C.v srT3).toNat (C.v srT2)).setv srJ
        ((C.seta s1 (C.v srT3).toNat (C.v srT2)).v srJ +
          (C.seta s1 (C.v srT3).toNat (C.v srT2)).v vONE)) := by
  obtain ⟨hb, hw, hlo, hmid, hhi, hpm, hI, hJ, l1, l2, l3, l4, hs1, hg, hseg⟩ := hc
  have hone := cx.one_of hb
  rw [h3, h2, Int.toNat_natCast]
  simp only [ISt.seta_v, hJ, hone]
  have hfr : srtBase pm s1 s2 A0 (C.seta s1 (i + j - mid) (f j)) := srt_fr_seta hb cx.s1_mem _ _
  refine ⟨srt_fr_setv hfr (srt_mem_scratch srJ (by decide)) _, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    l1, l2, by omega, by omega, ?_, ?_, ?_⟩
  · simp [hw]
  · simp [hlo]
  · simp [hmid]
  · simp [hhi]
  · intro k' hk'
    simp only [ISt.setv_a, ISt.seta_a]
    rw [if_neg (fun e => cx.pm_ne_s1 e.1)]; exact hpm k' hk'
  · simp [hI]
  · simp only [ISt.setv_v, ↓reduceIte]; push_cast; ring
  · intro k' hk'
    simp only [ISt.setv_a, ISt.seta_a, Function.update_apply]
    by_cases e : k' = i + j - mid
    · simp [e]
    · simp only [e, and_false, if_false]; exact hs1 k' (by omega)
  · intro k' hk'
    rw [Function.update_apply, if_neg (by omega)]; exact hg k' hk'
  · have e2 : srt_seg (Function.update h (i + j - mid) (f j)) lo (i + j - mid - lo)
        = srt_seg h lo (i + j - mid - lo) :=
      srt_seg_congr (fun t ht => by rw [Function.update_apply, if_neg (by omega)])
    have e3 : Function.update h (i + j - mid) (f j) (lo + (i + j - mid - lo)) = f j := by
      rw [Function.update_apply, if_pos (by omega)]
    rw [← hseg, show i + (j + 1) - mid - lo = (i + j - mid - lo) + 1 by omega, srt_seg_succ, e2, e3,
      List.append_assoc, List.singleton_append, show hi - j = (hi - (j + 1)) + 1 by omega,
      srt_seg_cons, srt_merge_R]
    rcases hle with rfl | ⟨him, hkle⟩
    · left; rw [Nat.sub_self, srt_seg_zero]
    · right
      exact ⟨f i, srt_seg f (i + 1) (mid - (i + 1)),
        by rw [show mid - i = (mid - (i + 1)) + 1 by omega, srt_seg_cons], hkle⟩

theorem srt_takeL_ok (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ}
    {f g : ℕ → ℕ} {i j : ℕ} {h : ℕ → ℕ} {B : ISt} (hN : hi ≤ N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B) (him : i < mid)
    (hle : j = hi ∨ (j < hi ∧ kf (f i) ≤ kf (f j))) :
    IRuns K (srtTakeL pm s1) B 100
      (srtCore pm s1 s2 A0 N kf w lo mid hi f g (i + 1) j (Function.update h (i + j - mid) (f i))) := by
  have kK := cx.kK
  obtain ⟨hb, hw, hlo, hmid, hhi, hpm, hI, hJ, l1, l2, l3, l4, -, -, -⟩ := id hc
  unfold srtTakeL
  refine srt_seq (IRuns.aget srT2 pm srI B (by rw [hI]; exact cx.win i (by omega)))
    (fun B1 e1 => ?_) (by norm_num)
  refine srt_seq (IRuns.add srT3 srI srJ B1 (by rw [e1]; simp [hI, hJ]; apply srt_abs <;> omega))
    (fun B2 e2 => ?_) (by norm_num)
  refine srt_seq (IRuns.sub srT3 srT3 srMid B2
    (by rw [e2, e1]; simp [hI, hJ, hmid]; apply srt_abs <;> omega)) (fun B3 e3 => ?_) (by norm_num)
  have c3 : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B3 := by
    subst e3 e2 e1
    exact srt_core_setv (srt_core_setv (srt_core_setv hc srT2 (by decide) (by decide) _) srT3
      (by decide) (by decide) _) srT3 (by decide) (by decide) _
  have v3 : B3.v srT3 = ((i + j - mid : ℕ) : ℤ) := by
    rw [e3, e2, e1]; simp [hI, hJ, hmid]; omega
  have v2 : B3.v srT2 = f i := by
    rw [e3, e2, e1]; simp [hI, hpm i (by omega)]
  refine srt_seq (IRuns.aset s1 srT3 srT2 B3 (by rw [v3]; exact cx.win _ (by omega)))
    (fun B4 e4 => ?_) (by norm_num)
  have hone3 := cx.one_of c3.1
  have hI3 : B3.v srI = i := c3.2.2.2.2.2.2.1
  have hadd : |B4.v srI + B4.v vONE| ≤ (K : ℤ) := by
    rw [e4]; simp only [ISt.seta_v, hI3, hone3]; apply srt_abs <;> omega
  refine srt_seq (IRuns.add srI srI vONE B4 hadd) (fun B5 e5 => ?_) (by norm_num)
  subst e5 e4
  exact srt_nil (srt_core_L cx hN c3 him hle v3 v2)

theorem srt_takeR_ok (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ}
    {f g : ℕ → ℕ} {i j : ℕ} {h : ℕ → ℕ} {B : ISt} (hN : hi ≤ N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B) (hjh : j < hi)
    (hle : i = mid ∨ (i < mid ∧ ¬ kf (f i) ≤ kf (f j))) :
    IRuns K (srtTakeR pm s1) B 100
      (srtCore pm s1 s2 A0 N kf w lo mid hi f g i (j + 1) (Function.update h (i + j - mid) (f j))) := by
  have kK := cx.kK
  obtain ⟨hb, hw, hlo, hmid, hhi, hpm, hI, hJ, l1, l2, l3, l4, -, -, -⟩ := id hc
  unfold srtTakeR
  refine srt_seq (IRuns.aget srT2 pm srJ B (by rw [hJ]; exact cx.win j (by omega)))
    (fun B1 e1 => ?_) (by norm_num)
  refine srt_seq (IRuns.add srT3 srI srJ B1 (by rw [e1]; simp [hI, hJ]; apply srt_abs <;> omega))
    (fun B2 e2 => ?_) (by norm_num)
  refine srt_seq (IRuns.sub srT3 srT3 srMid B2
    (by rw [e2, e1]; simp [hI, hJ, hmid]; apply srt_abs <;> omega)) (fun B3 e3 => ?_) (by norm_num)
  have c3 : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B3 := by
    subst e3 e2 e1
    exact srt_core_setv (srt_core_setv (srt_core_setv hc srT2 (by decide) (by decide) _) srT3
      (by decide) (by decide) _) srT3 (by decide) (by decide) _
  have v3 : B3.v srT3 = ((i + j - mid : ℕ) : ℤ) := by
    rw [e3, e2, e1]; simp [hI, hJ, hmid]; omega
  have v2 : B3.v srT2 = f j := by
    rw [e3, e2, e1]; simp [hJ, hpm j (by omega)]
  refine srt_seq (IRuns.aset s1 srT3 srT2 B3 (by rw [v3]; exact cx.win _ (by omega)))
    (fun B4 e4 => ?_) (by norm_num)
  have hone3 := cx.one_of c3.1
  have hJ3 : B3.v srJ = j := c3.2.2.2.2.2.2.2.1
  have hadd : |B4.v srJ + B4.v vONE| ≤ (K : ℤ) := by
    rw [e4]; simp only [ISt.seta_v, hJ3, hone3]; apply srt_abs <;> omega
  refine srt_seq (IRuns.add srJ srJ vONE B4 hadd) (fun B5 e5 => ?_) (by norm_num)
  subst e5 e4
  exact srt_nil (srt_core_R cx hN c3 hjh hle v3 v2)

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {K : ℕ} {kk pm s1 s2 : Fin NA} {vn : Fin NV} {A0 : ISt} {N Kmax : ℕ} {kf : ℕ → ℕ}

theorem srt_cmp_ok (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ}
    {f g : ℕ → ℕ} {i j : ℕ} {h : ℕ → ℕ} {B : ISt} (hN : hi ≤ N) (hf : ∀ k < N, f k < N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B) (him : i < mid) (hjh : j < hi) :
    IRuns K (srtCmp kk pm) B 121 (fun B' => srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B' ∧
      B'.v srT1 = (kf (f j) : ℤ) - kf (f i)) := by
  have kK := cx.kK
  obtain ⟨hb, -, -, -, -, hpm, hI, hJ, l1, l2, l3, l4, -, -, -⟩ := id hc
  have hfi := hf i (by omega)
  have hfj := hf j (by omega)
  have kfi := cx.kf_lt _ hfi
  have kfj := cx.kf_lt _ hfj
  unfold srtCmp
  refine srt_seq (IRuns.aget srT2 pm srI B (by rw [hI]; exact cx.win i (by omega)))
    (fun B1 e1 => ?_) (by norm_num)
  have r1 : B1.v srT2 = f i := by rw [e1]; simp [hI, hpm i (by omega)]
  refine srt_seq (IRuns.aget srT2 kk srT2 B1 (by rw [r1]; exact cx.win _ hfi))
    (fun B2 e2 => ?_) (by norm_num)
  have r2 : B2.v srT2 = kf (f i) := by rw [e2, r1]; simp [e1, cx.kk_of hb _ hfi]
  refine srt_seq (IRuns.aget srT3 pm srJ B2 (by rw [e2, e1]; simp [hJ]; exact cx.win j (by omega)))
    (fun B3 e3 => ?_) (by norm_num)
  have r3 : B3.v srT3 = f j := by rw [e3]; simp [e2, e1, hJ, hpm j (by omega)]
  refine srt_seq (IRuns.aget srT3 kk srT3 B3 (by rw [r3]; exact cx.win _ hfj))
    (fun B4 e4 => ?_) (by norm_num)
  have r4 : B4.v srT3 = kf (f j) := by rw [e4, r3]; simp [e3, e2, e1, cx.kk_of hb _ hfj]
  have r4' : B4.v srT2 = kf (f i) := by rw [e4, e3]; simp [r2]
  have c4 : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B4 := by
    subst e4 e3 e2 e1
    exact srt_core_setv (srt_core_setv (srt_core_setv (srt_core_setv hc srT2 (by decide)
      (by decide) _) srT2 (by decide) (by decide) _) srT3 (by decide) (by decide) _) srT3
      (by decide) (by decide) _
  refine srt_seq (IRuns.sub srT1 srT3 srT2 B4 (by rw [r4, r4']; apply srt_abs <;> omega))
    (fun B5 e5 => ?_) (by norm_num)
  subst e5
  exact srt_nil ⟨srt_core_setv c4 srT1 (by decide) (by decide) _, by simp [r4, r4']⟩

theorem srt_merge_step (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ}
    {f g : ℕ → ℕ} {i j : ℕ} {h : ℕ → ℕ} {B : ISt} (hN : hi ≤ N) (hf : ∀ k < N, f k < N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B)
    (hC : B.v srC = (i : ℤ) + j - mid - hi) (hneg : B.v srC < 0) :
    IRuns K (srtMergeBody kk pm s1) B 250 (fun B' => ∃ i' j' h',
      srtCore pm s1 s2 A0 N kf w lo mid hi f g i' j' h' B' ∧
      B'.v srC = (i' : ℤ) + j' - mid - hi ∧ i' + j' = i + j + 1) := by
  have kK := cx.kK
  obtain ⟨hb, -, -, hmid, hhi, -, hI, hJ, l1, l2, l3, l4, -, -, -⟩ := id hc
  unfold srtMergeBody
  refine srt_seq (IRuns.sub srT1 srI srMid B (by rw [hI, hmid]; apply srt_abs <;> omega))
    (fun B1 e1 => ?_) (by norm_num)
  have c1 : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B1 := by
    subst e1; exact srt_core_setv hc srT1 (by decide) (by decide) _
  have t1 : B1.v srT1 = (i : ℤ) - mid := by rw [e1]; simp [hI, hmid]
  refine srt_seq (c1 := 244) (P1 := fun B' => ∃ i' j' h',
      srtCore pm s1 s2 A0 N kf w lo mid hi f g i' j' h' B' ∧ i' + j' = i + j + 1) ?_
    (fun B2 hB2 => ?_) (by norm_num)
  · refine srt_ite (fun hlt => ?_) (fun hge => ?_) (by norm_num)
    · rw [t1] at hlt
      have him : i < mid := by omega
      refine srt_seq (IRuns.sub srT1 srJ srHi B1 (by rw [e1]; simp [hJ, hhi]; apply srt_abs <;> omega))
        (fun B3 e3 => ?_) (by norm_num)
      have c3 : srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h B3 := by
        subst e3; exact srt_core_setv c1 srT1 (by decide) (by decide) _
      have t3 : B3.v srT1 = (j : ℤ) - hi := by rw [e3, e1]; simp [hJ, hhi]
      refine srt_seq (c1 := 238) (srt_ite (fun hlt2 => ?_) (fun hge2 => ?_) (by norm_num))
        (fun B' hB' => srt_nil hB') (by norm_num)
      · rw [t3] at hlt2
        have hjh : j < hi := by omega
        refine srt_seq (srt_cmp_ok cx hN hf c3 him hjh) (fun B4 hB4 => ?_) (by norm_num)
        obtain ⟨c4, t4⟩ := hB4
        refine srt_seq (c1 := 112) (srt_ite (fun hlt3 => ?_) (fun hge3 => ?_) (by norm_num))
          (fun B' hB' => srt_nil hB') (by norm_num)
        · rw [t4] at hlt3
          exact (srt_takeR_ok cx hN c4 hjh (Or.inr ⟨him, by omega⟩)).mono (by norm_num)
            (fun B' hB' => ⟨_, _, _, hB', by omega⟩)
        · rw [t4] at hge3
          exact (srt_takeL_ok cx hN c4 him (Or.inr ⟨hjh, by omega⟩)).mono (by norm_num)
            (fun B' hB' => ⟨_, _, _, hB', by omega⟩)
      · rw [t3] at hge2
        exact (srt_takeL_ok cx hN c3 him (Or.inl (by omega))).mono (by norm_num)
          (fun B' hB' => ⟨_, _, _, hB', by omega⟩)
    · rw [t1] at hge
      exact (srt_takeR_ok cx hN c1 (by omega) (Or.inl (by omega))).mono (by norm_num)
        (fun B' hB' => ⟨_, _, _, hB', by omega⟩)
  · obtain ⟨i', j', h', c2, hs⟩ := hB2
    obtain ⟨-, -, -, hmid2, hhi2, -, hI2, hJ2, m1, m2, m3, m4, -, -, -⟩ := id c2
    refine srt_seq (IRuns.add srC srI srJ B2 (by rw [hI2, hJ2]; apply srt_abs <;> omega))
      (fun B3 e3 => ?_) (by norm_num)
    have a3 : |B3.v srC - B3.v srMid| ≤ (K : ℤ) := by
      rw [e3]; simp [hI2, hJ2, hmid2]; apply srt_abs <;> omega
    refine srt_seq (IRuns.sub srC srC srMid B3 a3) (fun B4 e4 => ?_) (by norm_num)
    have a4 : |B4.v srC - B4.v srHi| ≤ (K : ℤ) := by
      rw [e4, e3]; simp [hI2, hJ2, hmid2, hhi2]; apply srt_abs <;> omega
    refine srt_seq (IRuns.sub srC srC srHi B4 a4) (fun B5 e5 => ?_) (by norm_num)
    refine srt_nil ⟨i', j', h', ?_, ?_, hs⟩
    · subst e5 e4 e3
      exact srt_core_setv (srt_core_setv (srt_core_setv c2 srC (by decide) (by decide) _) srC
        (by decide) (by decide) _) srC (by decide) (by decide) _
    · rw [e5, e4, e3]; simp [hI2, hJ2, hmid2, hhi2]

theorem srt_merge_loop (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w lo mid hi : ℕ}
    {f g : ℕ → ℕ} {B : ISt} (hN : hi ≤ N) (hf : ∀ k < N, f k < N)
    (hc : srtCore pm s1 s2 A0 N kf w lo mid hi f g lo mid g B)
    (hC : B.v srC = (lo : ℤ) + mid - mid - hi) :
    IRuns K (.loop srC (srtMergeBody kk pm s1)) B ((hi - lo) * 255 + 5)
      (fun B' => ∃ h', srtCore pm s1 s2 A0 N kf w lo mid hi f g mid hi h' B') := by
  have H := iloop_while (K := K) srC (srtMergeBody kk pm s1)
    (fun A => ∃ i j h, srtCore pm s1 s2 A0 N kf w lo mid hi f g i j h A ∧
      A.v srC = (i : ℤ) + j - mid - hi)
    (fun A => ((mid : ℤ) + hi - (A.v srI + A.v srJ)).toNat) 250 ?_ B ⟨lo, mid, g, hc, hC⟩
  · have hI : B.v srI = lo := hc.2.2.2.2.2.2.1
    have hJ : B.v srJ = mid := hc.2.2.2.2.2.2.2.1
    have l2 := hc.2.2.2.2.2.2.2.2.2.1
    have l4 := hc.2.2.2.2.2.2.2.2.2.2.2.1
    have hmu : ((mid : ℤ) + hi - (B.v srI + B.v srJ)).toNat = hi - lo := by
      rw [hI, hJ]; omega
    rw [hmu] at H
    refine H.mono (le_refl _) ?_
    rintro A ⟨⟨i, j, h, c, hCA⟩, hnn⟩
    have m2 := c.2.2.2.2.2.2.2.2.2.1
    have m4 := c.2.2.2.2.2.2.2.2.2.2.2.1
    obtain rfl : i = mid := by omega
    obtain rfl : j = hi := by omega
    exact ⟨h, c⟩
  · rintro A ⟨i, j, h, c, hCA⟩ hneg
    refine (srt_merge_step cx hN hf c hCA hneg).mono (le_refl _) ?_
    rintro A' ⟨i', j', h', c', hC', hs⟩
    refine ⟨⟨i', j', h', c', hC'⟩, ?_⟩
    rw [c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1, c'.2.2.2.2.2.2.1, c'.2.2.2.2.2.2.2.1]
    omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem srt_div_blk {w : ℕ} (hw : 0 < w) {x q : ℕ} (h1 : q * w ≤ x) (h2 : x < q * w + w) :
    x / w = q :=
  Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; exact h2)

theorem srt_block_combine (kf : ℕ → ℕ) {f g h' : ℕ → ℕ} {w lo N : ℕ} (hw : 1 ≤ w) (hlt : lo < N)
    (hdvd : 2 * w ∣ lo) (hfs : srt_bs kf f w N)
    (hgh : ∀ k < lo, h' k = g k) (hperm : (srt_seg g 0 lo).Perm (srt_seg f 0 lo))
    (hbs : srt_bs kf g (2 * w) lo)
    (hseg : srt_seg h' lo (min (lo + w) N + min (min (lo + w) N + w) N - min (lo + w) N - lo) ++
      List.merge (srt_seg f (min (lo + w) N) (min (lo + w) N - min (lo + w) N))
        (srt_seg f (min (min (lo + w) N + w) N) (min (min (lo + w) N + w) N - min (min (lo + w) N + w) N))
        (srt_le kf)
      = List.merge (srt_seg f lo (min (lo + w) N - lo))
        (srt_seg f (min (lo + w) N) (min (min (lo + w) N + w) N - min (lo + w) N)) (srt_le kf)) :
    (srt_seg h' 0 (min (lo + 2 * w) N)).Perm (srt_seg f 0 (min (lo + 2 * w) N)) ∧
      srt_bs kf h' (2 * w) (min (lo + 2 * w) N) := by
  have ehi : min (min (lo + w) N + w) N = min (lo + 2 * w) N := by omega
  rw [ehi] at hseg
  generalize hmid : min (lo + w) N = mid at hseg
  generalize hhi : min (lo + 2 * w) N = hi at hseg ⊢
  rw [Nat.sub_self, Nat.sub_self, srt_seg_zero, srt_seg_zero,
    show mid + hi - mid - lo = hi - lo by omega] at hseg
  have hnil : List.merge ([] : List ℕ) [] (srt_le kf) = [] := List.nil_merge _
  rw [hnil, List.append_nil] at hseg
  obtain ⟨m, hm⟩ := hdvd
  have hP : m * (2 * w) = lo := by rw [hm]; ring

  have hs1 : (srt_seg f lo (mid - lo)).Pairwise (fun a b => kf a ≤ kf b) := by
    rw [srt_seg_pairwise_iff]
    intro a b hab hb
    have hd : ∀ x, x < mid - lo → (lo + x) / w = 2 * m := by
      intro x hx
      apply srt_div_blk (by omega)
      · have : 2 * m * w = lo := by rw [← hP]; ring
        rw [this]; omega
      · have : 2 * m * w = lo := by rw [← hP]; ring
        rw [this]; omega
    exact hfs _ _ (by omega) (by omega) (by rw [hd a (by omega), hd b hb])
  have hs2 : (srt_seg f mid (hi - mid)).Pairwise (fun a b => kf a ≤ kf b) := by
    rw [srt_seg_pairwise_iff]
    intro a b hab hb
    have hmw : mid = lo + w := by omega
    have hd : ∀ x, x < hi - mid → (mid + x) / w = 2 * m + 1 := by
      intro x hx
      apply srt_div_blk (by omega)
      · have : (2 * m + 1) * w = lo + w := by rw [← hP]; ring
        rw [this]; omega
      · have : (2 * m + 1) * w = lo + w := by rw [← hP]; ring
        rw [this]; omega
    exact hfs _ _ (by omega) (by omega) (by rw [hd a (by omega), hd b hb])
  have hM := srt_merge_sorted kf _ _ hs1 hs2
  rw [← hseg] at hM
  have hsplit : ∀ (u : ℕ → ℕ), srt_seg u 0 hi = srt_seg u 0 lo ++ srt_seg u lo (hi - lo) := by
    intro u; have := srt_seg_add u 0 lo (hi - lo)
    rwa [Nat.zero_add, show lo + (hi - lo) = hi by omega] at this
  constructor
  · rw [hsplit, hsplit f, srt_seg_congr (g := g) (fun t ht => hgh _ (by omega)), hseg]
    refine hperm.append ((srt_merge_perm kf _ _).trans ?_)
    rw [show hi - lo = (mid - lo) + (hi - mid) by omega, srt_seg_add,
      show lo + (mid - lo) = mid by omega]
  · intro a b hab hb hdiv
    by_cases hbl : b < lo
    · rw [hgh a (by omega), hgh b hbl]; exact hbs a b hab hbl hdiv
    · have hw2 : 0 < 2 * w := by omega
      have hmb : m ≤ b / (2 * w) := (Nat.le_div_iff_mul_le hw2).2 (by omega)
      have hma : m * (2 * w) ≤ a := (Nat.le_div_iff_mul_le hw2).1 (hdiv ▸ hmb)
      rw [srt_seg_pairwise_iff] at hM
      have := hM (a - lo) (b - lo) (by omega) (by omega)
      rwa [show lo + (a - lo) = a by omega, show lo + (b - lo) = b by omega] at this

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def srtMin (vn x : Fin NV) : HS := seqs [.sub srT1 vn x, .ite srT1 (.mov x vn) .skip]

def srtBlockBody (kk pm s1 : Fin NA) (vn : Fin NV) : HS :=
  seqs [.add srMid srLo srW, srtMin vn srMid, .add srHi srMid srW, srtMin vn srHi,
        .mov srI srLo, .mov srJ srMid, .add srC srI srJ, .sub srC srC srMid, .sub srC srC srHi,
        .loop srC (srtMergeBody kk pm s1), .mov srLo srHi, .sub srC srLo vn]

def srtBI (pm s1 s2 : Fin NA) (A0 : ISt) (N : ℕ) (kf : ℕ → ℕ) (w : ℕ) (f : ℕ → ℕ) (lo : ℕ)
    (g : ℕ → ℕ) (A : ISt) : Prop :=
  srtBase pm s1 s2 A0 A ∧ A.v srW = w ∧ A.v srLo = lo ∧ A.v srC = (lo : ℤ) - N ∧
  (∀ k < N, A.a pm k = f k) ∧ lo ≤ N ∧ (lo < N → 2 * w ∣ lo) ∧ (∀ k < lo, A.a s1 k = g k) ∧
  (srt_seg g 0 lo).Perm (srt_seg f 0 lo) ∧ srt_bs kf g (2 * w) lo

theorem srt_setv_self (A : ISt) (x : Fin NV) : A.setv x (A.v x) = A := by
  cases A; simp [ISt.setv]

theorem srt_vn_ne {vn : Fin NV} (h : 10 ≤ vn.val) :
    vn ≠ srW ∧ vn ≠ srLo ∧ vn ≠ srMid ∧ vn ≠ srHi ∧ vn ≠ srI ∧ vn ≠ srJ ∧ vn ≠ srC ∧
      vn ≠ srT1 ∧ vn ≠ srT2 ∧ vn ≠ srT3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at h <;>
    exact absurd h (by decide)

section
variable {K : ℕ} {kk pm s1 s2 : Fin NA} {vn : Fin NV} {A0 : ISt} {N Kmax : ℕ} {kf : ℕ → ℕ}

theorem srt_base_setv {A : ISt} {x : Fin NV} (hx : x.val < 10) {z : ℤ}
    (hb : srtBase pm s1 s2 A0 A) : srtBase pm s1 s2 A0 (A.setv x z) :=
  srt_fr_setv hb (srt_mem_scratch x hx) z

theorem srt_min_ok {x : Fin NV} (hx : x ≠ srT1) (hvx : vn ≠ srT1) {B : ISt} {a n : ℕ}
    (ha : B.v x = a) (hn : B.v vn = n) (hK : |(n : ℤ) - a| ≤ (K : ℤ)) :
    IRuns K (srtMin vn x) B 10
      (fun B' => B' = (B.setv srT1 ((n : ℤ) - a)).setv x ((min a n : ℕ) : ℤ)) := by
  unfold srtMin
  refine srt_seq (IRuns.sub srT1 vn x B (by rw [hn, ha]; exact hK)) (fun B1 e1 => ?_) (by norm_num)
  subst e1
  rw [hn, ha]
  refine srt_seq (c1 := 9) (srt_ite (fun h1 => ?_) (fun h1 => ?_) (by norm_num))
    (fun B' hB' => srt_nil hB') (by norm_num)
  · simp only [ISt.setv_v, ↓reduceIte] at h1
    refine (IRuns.mov x vn _).mono (by norm_num) (fun B' e => ?_)
    rw [e, Nat.min_eq_right (by omega)]
    congr 1
    simp [hvx, hn]
  · simp only [ISt.setv_v, ↓reduceIte] at h1
    refine (IRuns.skip _).mono (by norm_num) (fun B' e => ?_)
    rw [e, Nat.min_eq_left (by omega)]
    have : (B.setv srT1 ((n : ℤ) - a)).v x = a := by simp [hx, ha]
    have h2 := srt_setv_self (B.setv srT1 ((n : ℤ) - a)) x
    rw [this] at h2; exact h2.symm

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {K : ℕ} {kk pm s1 s2 : Fin NA} {vn : Fin NV} {A0 : ISt} {N Kmax : ℕ} {kf : ℕ → ℕ}

theorem srt_block_step (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w : ℕ} {f : ℕ → ℕ}
    (hw : 1 ≤ w) (hwN : w < N) (hf : ∀ k < N, f k < N) (hfs : srt_bs kf f w N)
    {lo : ℕ} {g : ℕ → ℕ} {B : ISt} (hB : srtBI pm s1 s2 A0 N kf w f lo g B) (hlt : lo < N) :
    IRuns K (srtBlockBody kk pm s1 vn) B ((min (lo + 2 * w) N - lo) * 255 + 50)
      (fun B' => ∃ g', srtBI pm s1 s2 A0 N kf w f (min (lo + 2 * w) N) g' B') := by
  obtain ⟨hb, hW, hLo, hC, hpm, hloN, hdvd, hs1, hperm, hbs⟩ := hB
  have kK := cx.kK
  have hN := cx.vn_of hb
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := srt_vn_ne cx.hvn
  unfold srtBlockBody
  refine srt_seq (IRuns.add srMid srLo srW B (by rw [hLo, hW]; apply srt_abs <;> omega))
    (fun B1 e1 => ?_) (by omega)
  subst e1
  refine srt_seq (srt_min_ok (a := lo + w) (n := N) (by decide) n7 (by simp [hLo, hW])
    (by simp [n2, hN]) (by apply srt_abs <;> push_cast <;> omega)) (fun B2 e2 => ?_) (by omega)
  subst e2
  refine srt_seq (IRuns.add srHi srMid srW _ (by refine srt_abs ?_ ?_ <;> simp [hW] <;> omega))
    (fun B3 e3 => ?_) (by omega)
  subst e3
  refine srt_seq (srt_min_ok (a := min (lo + w) N + w) (n := N) (by decide) n7 (by simp [hW])
    (by simp [n2, n3, n7, hN]) (by apply srt_abs <;> push_cast <;> omega)) (fun B4 e4 => ?_)
    (by omega)
  subst e4
  refine srt_seq (IRuns.mov srI srLo _) (fun B5 e5 => ?_) (by omega)
  subst e5
  refine srt_seq (IRuns.mov srJ srMid _) (fun B6 e6 => ?_) (by omega)
  subst e6
  refine srt_seq (IRuns.add srC srI srJ _ (by refine srt_abs ?_ ?_ <;> simp [hLo] <;> omega))
    (fun B7 e7 => ?_) (by omega)
  subst e7
  refine srt_seq (IRuns.sub srC srC srMid _ (by refine srt_abs ?_ ?_ <;> simp [hLo] <;> omega))
    (fun B8 e8 => ?_) (by omega)
  subst e8
  refine srt_seq (IRuns.sub srC srC srHi _ (by refine srt_abs ?_ ?_ <;> simp [hLo, hW] <;> omega))
    (fun B9 e9 => ?_) (by omega)
  subst e9
  refine srt_seq (srt_merge_loop (w := w) (lo := lo) (mid := min (lo + w) N)
    (hi := min (min (lo + w) N + w) N) (f := f) (g := g) cx (by omega) hf ?_ ?_)
    (fun B10 hB10 => ?_) (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_refl _, by omega, le_refl _, by omega, ?_,
      fun _ _ => rfl, ?_⟩
    · repeat' first | exact hb | refine srt_base_setv (by decide) ?_
    · simp [hW]
    · simp [hLo]
    · simp
    · simp [hW]
    · intro k hk; simp [hpm k hk]
    · simp [hLo]
    · simp
    · intro k hk; simp; exact hs1 k (by omega)
    · rw [show lo + min (lo + w) N - min (lo + w) N - lo = 0 by omega, srt_seg_zero,
        List.nil_append]
  · simp [hLo, hW] <;> omega
  obtain ⟨h', c10⟩ := hB10
  obtain ⟨hb10, hW10, -, -, hHi10, hpm10, -, -, -, -, -, -, hs10, hg10, hseg10⟩ := c10
  have hN10 := cx.vn_of hb10
  refine srt_seq (IRuns.mov srLo srHi B10) (fun B11 e11 => ?_) (by omega)
  subst e11
  refine srt_seq (IRuns.sub srC srLo vn _ (by refine srt_abs ?_ ?_ <;> simp [hHi10, n1, hN10] <;> omega))
    (fun B12 e12 => ?_) (by omega)
  subst e12
  obtain ⟨hperm', hbs'⟩ := srt_block_combine kf hw hlt (hdvd hlt) hfs hg10 hperm hbs hseg10
  refine srt_nil ⟨h', ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, hperm', hbs'⟩
  · exact srt_base_setv (by decide) (srt_base_setv (by decide) hb10)
  · simp [hW10]
  · simp [hHi10] <;> omega
  · simp [hHi10, n1, hN10] <;> omega
  · intro k hk; simp [hpm10 k hk]
  · intro _
    rw [show min (lo + 2 * w) N = lo + 2 * w by omega]
    exact Nat.dvd_add (hdvd hlt) (dvd_refl _)
  · intro k hk; simp; exact hs10 k (by omega)

theorem srt_block_loop (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {w : ℕ} {f : ℕ → ℕ}
    (hw : 1 ≤ w) (hwN : w < N) (hf : ∀ k < N, f k < N) (hfs : srt_bs kf f w N)
    {g0 : ℕ → ℕ} {B : ISt} (hB : srtBI pm s1 s2 A0 N kf w f 0 g0 B) :
    IRuns K (.loop srC (srtBlockBody kk pm s1 vn)) B (310 * N + 5)
      (fun B' => ∃ g, srtBI pm s1 s2 A0 N kf w f N g B') := by
  have H := iloop_pot (K := K) srC (srtBlockBody kk pm s1 vn)
    (fun A => ∃ lo g, srtBI pm s1 s2 A0 N kf w f lo g A)
    (fun A => 310 * (N - (A.v srLo).toNat)) ?_ B ⟨0, g0, hB⟩
  · have hLo : B.v srLo = ((0 : ℕ) : ℤ) := hB.2.2.1
    have e : 310 * (N - (B.v srLo).toNat) = 310 * N := by rw [hLo]; simp
    rw [e] at H
    refine H.mono (le_refl _) ?_
    rintro A ⟨⟨lo, g, hA⟩, hnn⟩
    have hlo : lo = N := by have := hA.2.2.2.1; have := hA.2.2.2.2.2.1; omega
    subst hlo; exact ⟨g, hA⟩
  · rintro A ⟨lo, g, hA⟩ hneg
    have hlt : lo < N := by have := hA.2.2.2.1; omega
    refine ⟨_, (srt_block_step cx hw hwN hf hfs hA hlt).mono (le_refl _) ?_⟩
    rintro A' ⟨g', hA'⟩
    refine ⟨⟨_, g', hA'⟩, ?_⟩
    rw [hA.2.2.1, hA'.2.2.1, Int.toNat_natCast, Int.toNat_natCast]
    omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def srtCopyBody (pm s1 : Fin NA) : HS := seqs [.aget srT1 s1 srI, .aset pm srI srT1]

def srtPassBody (kk pm s1 : Fin NA) (vn : Fin NV) : HS :=
  seqs [.setc srLo 0, .sub srC srLo vn, .loop srC (srtBlockBody kk pm s1 vn),
        hfor srI srC vn vONE (srtCopyBody pm s1), .add srW srW srW, .sub srC srW vn]

def srtPI (pm s1 s2 : Fin NA) (A0 : ISt) (N : ℕ) (kf : ℕ → ℕ) (e : ℕ) (f : ℕ → ℕ) (A : ISt) :
    Prop :=
  srtBase pm s1 s2 A0 A ∧ A.v srW = ((2 ^ e : ℕ) : ℤ) ∧ A.v srC = ((2 ^ e : ℕ) : ℤ) - N ∧
  (∀ k < N, A.a pm k = f k) ∧ (srt_seg f 0 N).Perm (List.range N) ∧ srt_bs kf f (2 ^ e) N

theorem srt_perm_lt {f : ℕ → ℕ} {N : ℕ} (h : (srt_seg f 0 N).Perm (List.range N)) :
    ∀ k < N, f k < N := by
  intro k hk
  have : f k ∈ srt_seg f 0 N := srt_seg_mem.2 ⟨k, hk, by rw [Nat.zero_add]⟩
  exact List.mem_range.1 (h.mem_iff.1 this)

section
variable {K : ℕ} {kk pm s1 s2 : Fin NA} {vn : Fin NV} {A0 : ISt} {N Kmax : ℕ} {kf : ℕ → ℕ}

theorem srt_pass_step (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {e : ℕ} {f : ℕ → ℕ}
    {B : ISt} (hP : srtPI pm s1 s2 A0 N kf e f B) (hlt : 2 ^ e < N) :
    IRuns K (srtPassBody kk pm s1 vn) B (400 * N + 50)
      (fun B' => ∃ f', srtPI pm s1 s2 A0 N kf (e + 1) f' B') := by
  obtain ⟨hb, hW, hC, hpm, hperm, hbs⟩ := hP
  have kK := cx.kK
  have hN := cx.vn_of hb
  have hKN : N + 1 ≤ K := by have := cx.room; unfold Room at this; omega
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := srt_vn_ne cx.hvn
  have hf := srt_perm_lt hperm
  have hw1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  unfold srtPassBody
  have s0 : IRuns K (.setc srLo 0) B 2 (· = B.setv srLo 0) := by
    have := IRuns.setc (K := K) srLo 0 B (by simp); rwa [cC_0] at this
  refine srt_seq s0 (fun B1 e1 => ?_) (by omega)
  subst e1
  refine srt_seq (IRuns.sub srC srLo vn _ (by refine srt_abs ?_ ?_ <;> simp [n1, hN] <;> omega))
    (fun B2 e2 => ?_) (by omega)
  subst e2
  refine srt_seq (srt_block_loop (w := 2 ^ e) (f := f) (g0 := f) cx hw1 hlt hf hbs ?_)
    (fun B3 hB3 => ?_) (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_, fun k hk => absurd hk (Nat.not_lt_zero _), ?_, ?_⟩
    · exact srt_base_setv (by decide) (srt_base_setv (by decide) hb)
    · simp [hW]
    · simp
    · simp [n1, hN]
    · intro k hk; simp [hpm k hk]
    · intro _; exact dvd_zero _
    · simp [srt_seg_zero]
    · intro a b _ hb; omega
  obtain ⟨g, hb3, hW3, -, -, -, -, -, hs13, hperm3, hbs3⟩ := hB3
  have hpns : s1 ≠ pm := cx.pm_ne_s1.symm
  refine srt_seq (ifor_runs_le (K := K) srI srC vn vONE (by decide) n4 n6 (srtCopyBody pm s1) N 60
    (fun k B' => srtBase pm s1 s2 A0 B' ∧ B'.v srW = ((2 ^ e : ℕ) : ℤ) ∧
      (∀ k' < N, B'.a s1 k' = g k') ∧ ∀ k' < k, B'.a pm k' = g k')
    B3 (cx.vn_of hb3) (cx.one_of hb3) (by decide) (by decide) hKN ?_ ?_ ?_)
    (fun B4 hB4 => ?_) (by omega)
  · rintro k B' z ⟨h1, h2, h3, h4⟩
    exact ⟨⟨srt_base_setv (by decide) h1, by simp [h2], fun k' hk' => by simp [h3 k' hk'],
      fun k' hk' => by simp [h4 k' hk']⟩,
      ⟨srt_base_setv (by decide) h1, by simp [h2], fun k' hk' => by simp [h3 k' hk'],
      fun k' hk' => by simp [h4 k' hk']⟩⟩
  · exact ⟨hb3, hW3, hs13, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  · rintro k hk B' ⟨h1, h2, h3, h4⟩ hI hCk hO
    unfold srtCopyBody
    refine srt_seq (IRuns.aget srT1 s1 srI B' (by rw [hI]; exact cx.win k hk))
      (fun B5 e5 => ?_) (by norm_num)
    subst e5
    refine srt_seq (IRuns.aset pm srI srT1 _ (by simp [hI]; exact cx.win k hk))
      (fun B6 e6 => ?_) (by norm_num)
    subst e6
    refine srt_nil ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact srt_fr_seta (srt_base_setv (by decide) h1) (by simp) _ _
    · simp [h2]
    · intro k' hk'; simp [hpns, h3 k' hk']
    · intro k' hk'
      simp only [ISt.seta_a, ISt.setv_a, ISt.setv_v, ↓reduceIte, hI, Int.toNat_natCast, true_and,
        srt_ne_srI_srT1, if_false]
      split_ifs with hkk
      · subst hkk; exact h3 _ hk
      · exact h4 k' (by omega)
    · simp [hI]
    · simp [hCk]
    · simp [hO]
  obtain ⟨hb4, hW4, -, hpm4⟩ := hB4
  have hN4 := cx.vn_of hb4
  generalize hp : 2 ^ e = p at hW4 hlt hbs3
  refine srt_seq (IRuns.add srW srW srW B4 (by rw [hW4]; refine srt_abs ?_ ?_ <;> omega))
    (fun B5 e5 => ?_) (by omega)
  subst e5
  refine srt_seq (IRuns.sub srC srW vn _ (by refine srt_abs ?_ ?_ <;> simp [hW4, n0, hN4] <;> omega))
    (fun B6 e6 => ?_) (by omega)
  subst e6
  have hp2 : 2 ^ (e + 1) = 2 * p := by rw [pow_succ, hp, mul_comm]
  refine srt_nil ⟨g, ?_, ?_, ?_, ?_, hperm3.trans hperm, by rw [hp2]; exact hbs3⟩
  · exact srt_base_setv (by decide) (srt_base_setv (by decide) hb4)
  · simp [hW4, hp2]; ring
  · simp [hW4, n0, hN4, hp2]; ring
  · intro k hk; simp [hpm4 k hk]

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def sortProg (kk pm s1 _s2 : Fin NA) (vn : Fin NV) : HS :=
  seqs [hfor srI srC vn vONE (.aset pm srI srI), .setc srW 1, .sub srC srW vn,
        .loop srC (srtPassBody kk pm s1 vn)]

section
variable {K : ℕ} {kk pm s1 s2 : Fin NA} {vn : Fin NV} {A0 : ISt} {N Kmax : ℕ} {kf : ℕ → ℕ}

theorem srt_pass_loop (cx : SrtCtx K kk pm s1 s2 vn A0 N Kmax kf) {f0 : ℕ → ℕ} {B : ISt}
    (hP : srtPI pm s1 s2 A0 N kf 0 f0 B) :
    IRuns K (.loop srC (srtPassBody kk pm s1 vn)) B (Nat.size N * (400 * N + 55) + 5)
      (fun B' => ∃ e f, srtPI pm s1 s2 A0 N kf e f B' ∧ N ≤ 2 ^ e) := by
  have H := iloop_while (K := K) srC (srtPassBody kk pm s1 vn)
    (fun A => ∃ e f, srtPI pm s1 s2 A0 N kf e f A)
    (fun A => Nat.size N + 1 - Nat.size (A.v srW).toNat) (400 * N + 50) ?_ B ⟨0, f0, hP⟩
  · have e0 : Nat.size N + 1 - Nat.size (B.v srW).toNat = Nat.size N := by
      rw [hP.2.1, Int.toNat_natCast, Nat.size_pow]; omega
    rw [e0] at H
    refine H.mono (le_of_eq (by ring)) ?_
    rintro A ⟨⟨e, f, hA⟩, hnn⟩
    refine ⟨e, f, hA, ?_⟩
    have h := hA.2.2.1
    generalize 2 ^ e = p at h ⊢
    omega
  · rintro A ⟨e, f, hA⟩ hneg
    have hlt : 2 ^ e < N := by
      have h := hA.2.2.1
      generalize 2 ^ e = p at h ⊢
      omega
    refine (srt_pass_step cx hA hlt).mono (le_refl _) ?_
    rintro A' ⟨f', hA'⟩
    refine ⟨⟨e + 1, f', hA'⟩, ?_⟩
    rw [hA.2.1, hA'.2.1, Int.toNat_natCast, Int.toNat_natCast, Nat.size_pow, Nat.size_pow]
    have := Nat.lt_size.2 hlt.le
    omega

theorem srt_final {e : ℕ} {f : ℕ → ℕ} {B : ISt} (hP : srtPI pm s1 s2 A0 N kf e f B)
    (hNe : N ≤ 2 ^ e) :
    Fr (scratchV 10) [pm, s1, s2] A0 B ∧ ∃ σ : ℕ → ℕ, (∀ j < N, B.a pm j = σ j ∧ σ j < N) ∧
      ((List.range N).map σ).Nodup ∧ ∀ j1 j2, j1 < j2 → j2 < N → kf (σ j1) ≤ kf (σ j2) := by
  obtain ⟨hb, -, -, hpm, hperm, hbs⟩ := hP
  refine ⟨hb, f, fun j hj => ⟨hpm j hj, srt_perm_lt hperm j hj⟩, ?_, ?_⟩
  · have : (List.range N).map f = srt_seg f 0 N := by simp [srt_seg]
    rw [this]; exact hperm.nodup_iff.2 List.nodup_range
  · intro a b hab hb
    exact hbs a b hab hb (by rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)])

end

theorem sort_ok : SortSpec sortProg := by
  intro K kk pm s1 s2 vn hnd hvn A N Kmax kf hN hone hkk hroom
  have cx : SrtCtx K kk pm s1 s2 vn A N Kmax kf := ⟨hnd, hvn, hN, hone, hkk, hroom⟩
  have kK := cx.kK
  have hKN : N + 1 ≤ K := by have := hroom; unfold Room at this; omega
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := srt_vn_ne hvn
  have hb0 : srtBase pm s1 s2 A A := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  unfold sortProg
  have H1 : IRuns K (hfor srI srC vn vONE (.aset pm srI srI)) A (N * (30 + 7) + 10)
      (fun B => srtBase pm s1 s2 A B ∧ ∀ k' < N, B.a pm k' = k') := by
    refine ifor_runs_le (K := K) srI srC vn vONE (by decide) n4 n6 (.aset pm srI srI) N 30
      (fun k B => srtBase pm s1 s2 A B ∧ ∀ k' < k, B.a pm k' = k') A hN hone (by decide)
      (by decide) hKN ?_ ⟨hb0, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
    · rintro k B z ⟨h1, h2⟩
      exact ⟨⟨srt_base_setv (by decide) h1, fun k' hk' => by simp [h2 k' hk']⟩,
        ⟨srt_base_setv (by decide) h1, fun k' hk' => by simp [h2 k' hk']⟩⟩
    · rintro k hk B ⟨h1, h2⟩ hI hCk hO
      refine (IRuns.aset pm srI srI B (by rw [hI]; exact cx.win k hk)).mono (le_refl _) ?_
      rintro B' rfl
      refine ⟨⟨srt_fr_seta h1 (by simp) _ _, ?_⟩, by simp [hI], by simp [hCk], by simp [hO]⟩
      intro k' hk'
      simp only [ISt.seta_a, hI, Int.toNat_natCast, true_and]
      split_ifs with hkk
      · subst hkk; rfl
      · exact h2 k' (by omega)
  have H2 : ∀ B, (srtBase pm s1 s2 A B ∧ ∀ k' < N, B.a pm k' = k') →
      IRuns K (seqs [.setc srW 1, .sub srC srW vn, .loop srC (srtPassBody kk pm s1 vn)]) B
        (4 + (1 + ((Nat.size N * (400 * N + 55) + 5) + 0)))
        (fun B => Fr (scratchV 10) [pm, s1, s2] A B ∧ ∃ σ : ℕ → ℕ,
          (∀ j < N, B.a pm j = σ j ∧ σ j < N) ∧ ((List.range N).map σ).Nodup ∧
          ∀ j1 j2, j1 < j2 → j2 < N → kf (σ j1) ≤ kf (σ j2)) := by
    rintro B ⟨hb, hpmB⟩
    have hNB := cx.vn_of hb
    have st : IRuns K (.setc srW 1) B 4 (· = B.setv srW 1) := by
      have := IRuns.setc (K := K) srW 1 B (by simp; omega); rwa [cC_1] at this
    refine IRuns.seqs_cons st (fun B1 e1 => ?_)
    subst e1
    refine IRuns.seqs_cons (IRuns.sub srC srW vn _
      (by refine srt_abs ?_ ?_ <;> simp [n0, hNB] <;> omega)) (fun B2 e2 => ?_)
    subst e2
    refine IRuns.seqs_cons (srt_pass_loop (f0 := fun k => k) cx ?_)
      (fun B3 hB3 => ?_)
    · refine ⟨srt_base_setv (by decide) (srt_base_setv (by decide) hb), by simp, ?_, ?_, ?_, ?_⟩
      · simp [n0, hNB]
      · intro k hk; simp [hpmB k hk]
      · have : srt_seg (fun k => k) 0 N = List.range N := by simp [srt_seg]
        rw [this]
      · intro a b hab _ hd
        simp only [pow_zero, Nat.div_one] at hd
        omega
    · obtain ⟨e, f, hP, hNe⟩ := hB3
      exact srt_nil (srt_final hP hNe)
  refine (IRuns.seqs_cons H1 H2).mono ?_ (fun _ h => h)
  generalize Nat.size N = s
  nlinarith [Nat.zero_le (N * s)]

end ChenCapacityTerminals.Exact.HV

end


