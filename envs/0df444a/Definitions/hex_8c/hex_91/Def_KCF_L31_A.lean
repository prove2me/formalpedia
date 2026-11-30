-- Prove2me | Definitions.hex_8c.hex_91.Def_KCF_L31_A
-- name    : KCF_L31_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:49:47.889372+00:00
-- url     : https://prove2.me/theorems/8c9116e1-34a2-4a04-b729-2cdf413ad91b
-- title:
--   Fixing colors of a prefix of vertices
-- statement:
--   For a list instance $I$, a number $w$ and a function $f$, the instance $\mathrm{fix}(I,w,f)$ replaces the list of every vertex $u<w$ by the singleton $\{f(u)\}$. This is the instance maintained by the self-reduction of Lemma 3.1, which fixes colors vertex by vertex.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_06.hex_12.Def_KCF_PT_E
import Definitions.hex_6b.hex_32.Def_KCF_Enc

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def rInst (J : ListInstance) (v col : ℕ) : ListInstance :=
  ⟨J.n, J.G, fun u => if (u : ℕ) = v then {col} else J.L u⟩

def fixI (I : ListInstance) (w : ℕ) (f : ℕ → ℕ) : ListInstance :=
  ⟨I.n, I.G, fun u => if (u : ℕ) < w then {f u} else I.L u⟩

theorem rInst_eq_restrictAt (J : ListInstance) (v : Fin J.n) (col : ℕ) :
    rInst J v col = restrictAt J v col := by
  unfold rInst restrictAt
  congr 1
  funext u
  by_cases h : u = v
  · subst h; simp
  · rw [Function.update_of_ne h, if_neg (fun e => h (Fin.ext e))]

theorem rInst_fixI (I : ListInstance) (v : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    rInst (fixI I v f) v c = fixI I (v + 1) (Function.update f v c) := by
  unfold rInst fixI
  simp only [ListInstance.mk.injEq, heq_eq_eq, true_and]
  funext u
  by_cases h1 : (u : ℕ) = v
  · rw [if_pos h1, if_pos (by omega), h1, Function.update_self]
  · rw [if_neg h1]
    by_cases h2 : (u : ℕ) < v
    · rw [if_pos h2, if_pos (by omega), Function.update_of_ne h1]
    · rw [if_neg h2, if_neg (by omega)]

theorem fixI_zero (I : ListInstance) (f : ℕ → ℕ) : fixI I 0 f = I := by
  unfold fixI; cases I; simp

theorem LN_rInst (J : ListInstance) (v col u : ℕ) :
    LN (rInst J v col) u = if u = v ∧ v < J.n then {col} else LN J u := by
  unfold LN rInst
  by_cases hu : u < J.n
  · simp only [hu, dif_pos]
    by_cases huv : u = v
    · subst huv; simp [hu]
    · simp [huv]
  · simp only [hu, dif_neg, not_false_eq_true]
    split_ifs with h
    · omega
    · rfl

theorem szN_rInst_ne (J : ListInstance) (v col u : ℕ) (h : u ≠ v) :
    szN (rInst J v col) u = szN J u := by
  unfold szN; rw [LN_rInst, if_neg (by tauto)]

theorem szN_rInst_eq (J : ListInstance) (v col : ℕ) (h : v < J.n) :
    szN (rInst J v col) v = 1 := by
  unfold szN; rw [LN_rInst, if_pos ⟨rfl, h⟩]; simp

theorem rInst_n (J : ListInstance) (v col : ℕ) : (rInst J v col).n = J.n := rfl

theorem encList_rInst_prefix (J : ListInstance) (v col j : ℕ) (hj : j < 1 + J.n * J.n) :
    (encList (rInst J v col)).getD j 0 = (encList J).getD j 0 := by
  have hl : j < ((J.n : ℤ) :: adjBits J.G).length := by
    simp only [List.length_cons, length_adjBits]; omega
  have e1 : (encList (rInst J v col)).getD j 0 = ((J.n : ℤ) :: adjBits J.G).getD j 0 := by
    rw [encList_eq]; exact List.getD_append _ _ _ _ hl
  have e2 : (encList J).getD j 0 = ((J.n : ℤ) :: adjBits J.G).getD j 0 := by
    rw [encList_eq]; exact List.getD_append _ _ _ _ hl
  rw [e1, e2]

theorem encList_rInst_list (J : ListInstance) (v col u k : ℕ) (hu : u < J.n) (huv : u ≠ v)
    (hk : k < 1 + szN J u) :
    (encList (rInst J v col)).getD (offN (rInst J v col) u + k) 0 =
      (encList J).getD (offN J u + k) 0 := by
  rw [encList_list (rInst J v col) u k hu (by rw [szN_rInst_ne J v col u huv]; exact hk),
    encList_list J u k hu hk, LN_rInst, if_neg (by tauto)]

theorem encList_rInst_v0 (J : ListInstance) (v col : ℕ) (hv : v < J.n) :
    (encList (rInst J v col)).getD (offN (rInst J v col) v) 0 = 1 := by
  rw [encList_size (rInst J v col) v hv, szN_rInst_eq J v col hv]; rfl

theorem encList_rInst_v1 (J : ListInstance) (v col : ℕ) (hv : v < J.n) :
    (encList (rInst J v col)).getD (offN (rInst J v col) v + 1) 0 = col := by
  rw [encList_list (rInst J v col) v 1 hv (by rw [szN_rInst_eq J v col hv]; omega), LN_rInst,
    if_pos ⟨rfl, hv⟩]
  simp [encFinset]

theorem encList_rInst_ge (J : ListInstance) (v col : ℕ) (hv : J.n ≤ v) :
    encList (rInst J v col) = encList J := by
  rw [encList_eq, encList_eq]
  congr 1
  apply List.flatMap_congr
  intro u hu
  rw [LN_rInst, if_neg (by omega)]

theorem bitSize_append (a b : List ℤ) : bitSize (a ++ b) = bitSize a + bitSize b := by
  simp [bitSize]

theorem bitSize_flatMap_range (g : ℕ → List ℤ) (n : ℕ) :
    bitSize ((List.range n).flatMap g) = ∑ u ∈ Finset.range n, bitSize (g u) := by
  induction n with
  | zero => simp [bitSize]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, bitSize_append, ih, Finset.sum_range_succ]
    simp

theorem bitSize_encList (J : ListInstance) :
    bitSize (encList J) = bitSize ((J.n : ℤ) :: adjBits J.G) +
      ∑ u ∈ Finset.range J.n, bitSize (encFinset (LN J u)) := by
  rw [encList_eq, bitSize_append, bitSize_flatMap_range]

theorem bitSize_encFinset (s : Finset ℕ) :
    bitSize (encFinset s) = 1 + Nat.size s.card + ∑ c ∈ s, (1 + Nat.size c) := by
  have fm : ∀ l : List ℕ, l.flatMap (fun a : ℕ => [(Nat.cast a : ℤ)]) =
      l.map (fun a : ℕ => (Nat.cast a : ℤ)) := by
    intro l; induction l <;> simp_all
  unfold encFinset bitSize
  rw [List.map_cons, List.sum_cons]
  have := List.sum_toFinset (fun c : ℕ => 1 + Nat.size c) (Finset.sort_nodup s (· ≤ ·))
  rw [Finset.sort_toFinset] at this
  rw [this]
  simp [fm, List.map_map, Function.comp_def]

theorem bitSize_encFinset_single (s : Finset ℕ) (col : ℕ) (h : col ∈ s) :
    bitSize (encFinset {col}) ≤ bitSize (encFinset s) := by
  rw [bitSize_encFinset, bitSize_encFinset, Finset.card_singleton, Finset.sum_singleton]
  have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨col, h⟩
  have h2 : Nat.size 1 ≤ Nat.size s.card := Nat.size_le_size h1
  have h3 : 1 + Nat.size col ≤ ∑ c ∈ s, (1 + Nat.size c) :=
    Finset.single_le_sum (f := fun c => 1 + Nat.size c) (fun _ _ => Nat.zero_le _) h
  omega

theorem bitSize_rInst_le (J : ListInstance) (v col : ℕ) (h : v < J.n → col ∈ LN J v) :
    bitSize (encList (rInst J v col)) ≤ bitSize (encList J) := by
  rw [bitSize_encList, bitSize_encList]
  simp only [rInst_n]
  apply Nat.add_le_add (le_of_eq rfl)
  apply Finset.sum_le_sum
  intro u hu
  rw [LN_rInst]
  split_ifs with h1
  · obtain ⟨rfl, hv⟩ := h1
    exact bitSize_encFinset_single _ _ (h hv)
  · exact le_rfl

theorem length_rInst_le (J : ListInstance) (v col : ℕ) (h : v < J.n → col ∈ LN J v) :
    (encList (rInst J v col)).length ≤ (encList J).length := by
  rw [encList_length, encList_length]
  simp only [offN, rInst_n]
  apply Nat.add_le_add (le_of_eq rfl)
  apply Finset.sum_le_sum
  intro u hu
  by_cases huv : u = v
  · subst huv
    have hv : u < J.n := by simpa using hu
    rw [szN_rInst_eq J u col hv]
    have := Finset.card_pos.mpr ⟨col, h hv⟩
    unfold szN; omega
  · rw [szN_rInst_ne J v col u huv]

end KColoringFaster.ListBootstrap.L31


