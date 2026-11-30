-- Prove2me | Definitions.hex_d4.hex_a2.Def_CB_88
-- name    : CB_88
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:21:44.162962+00:00
-- url     : https://prove2.me/theorems/d4a27c16-8982-55b2-ab5d-1d1958b76c17
-- title:
--   Coordinating Boundaries library, part 88
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COLWIT.WMain` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_84`, `Definitions.Def_CB_28`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_72.hex_ba.Def_CB_84
import Definitions.hex_2e.hex_e8.Def_CB_28

section
namespace CoordBoundaries.Throughput.M2.CW
open Alg M1
def relLex (a b : ℕ × ℕ × ℝ) : Prop := a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2)
instance : Std.Total relLex := ⟨fun a b => by
  unfold relLex
  rcases lt_trichotomy a.2.1 b.2.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.2.2 b.2.2 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)⟩
instance : IsTrans (ℕ × ℕ × ℝ) relLex := ⟨fun a b c h1 h2 => by
  unfold relLex at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩⟩
noncomputable instance : DecidableRel relLex := fun _ _ => Classical.dec _
theorem mem_jl {n : ℕ} (C : Finset (Fin n)) (j : ℕ) : j ∈ jl C ↔ ∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ C := by
  unfold jl
  simp only [List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, hc⟩; exact ⟨_, hc, rfl⟩
theorem mem_jl_fin {n : ℕ} (C : Finset (Fin n)) (j : Fin n) : (j : ℕ) ∈ jl C ↔ j ∈ C := by
  rw [mem_jl]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨j.2, h⟩⟩
theorem length_jl {n : ℕ} (C : Finset (Fin n)) : (jl C).length = C.card := by
  simp [jl]
theorem nodup_jl {n : ℕ} (C : Finset (Fin n)) : (jl C).Nodup :=
  (C.sort_nodup _).map Fin.val_injective
section
variable {I : Instance} (P : Partition I.T) (k : Fin P.len) (C : Finset (Fin I.n)) (fuel : ℕ)
abbrev xOf : WIn := (fuel, P.lo k, P.hi k, jl C, ofInst I)
theorem rC_xOf (j : Fin I.n) : rC (xOf P k C fuel) j = max (I.r j) (P.lo k) := by
  simp [rC, R1.job_ofInst]
theorem dC_xOf (j : Fin I.n) : dC (xOf P k C fuel) j = min (min (I.d j) (P.hi k)) fuel := by
  simp [dC, R1.job_ofInst]
theorem pJ_xOf (j : Fin I.n) : pJ (xOf P k C fuel) j = I.p j := by
  simp [pJ, R1.job_ofInst]
theorem complete (hI : I.Valid) (hw : ∃ w, P.WitnessIn k C w) (hhi : P.hi k ≤ fuel) :
    ∃ y, y ∈ layer (xOf P k C fuel) (jl C).length := by
  obtain ⟨w0, ⟨hw0win, hw0ov⟩, hsch, hexec⟩ := hw
  let f : Fin I.n → ℕ × ℝ := fun j => match w0 j with
    | some (i, S) => ((i : ℕ), S)
    | none => (0, 0)
  have hf : ∀ j ∈ C, ∃ i : Fin I.m, w0 j = some (i, (f j).2) ∧ (f j).1 = i := by
    intro j hj
    rw [← hsch] at hj
    simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨i, S⟩, hs⟩ := Option.isSome_iff_exists.1 hj
    refine ⟨i, ?_, ?_⟩ <;> simp [f, hs]
  let Mset : Finset ℕ := C.image fun j => (f j).1
  let rank : ℕ → ℕ := fun i => (Mset.filter (· < i)).card
  have hrank_lt : ∀ i ∈ Mset, rank i < Mset.card := by
    intro i hi
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    have := h hi; simp at this
  have hrank_le : ∀ i, rank i ≤ i := by
    intro i
    calc rank i ≤ (Finset.range i).card :=
          Finset.card_le_card (fun x hx => by simp at hx ⊢; exact hx.2)
      _ = i := Finset.card_range i
  have hrank_inj : ∀ i ∈ Mset, ∀ i' ∈ Mset, rank i = rank i' → i = i' := by
    intro i hi i' hi' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : rank i < rank i' := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
        · have := hsub (show i ∈ Mset.filter (· < i') by simp [hi, hlt]); simp at this
      omega
    · have : rank i' < rank i := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
        · have := hsub (show i' ∈ Mset.filter (· < i) by simp [hi', hlt]); simp at this
      omega
  have hMcard : Mset.card ≤ C.card := Finset.card_image_le
  let a : Fin I.n → ℕ × ℕ × ℝ := fun j => ((j : ℕ), rank (f j).1, (f j).2)
  let l0 := C.toList.map a
  let l := l0.insertionSort relLex
  have hperm : l.Perm l0 := List.perm_insertionSort _ _
  have hmemC : ∀ x ∈ l, ∃ j ∈ C, x = a j := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (hperm.subset hx)
    exact ⟨j, Finset.mem_toList.1 hj, rfl⟩
  have hjobs : l.map (·.1) |>.Perm (C.toList.map Fin.val) := by
    have := hperm.map (·.1)
    simpa [l0, a, List.map_map, Function.comp_def] using this
  have hnd : (l.map (·.1)).Nodup := hjobs.nodup_iff.2 (C.nodup_toList.map Fin.val_injective)
  have hlen : l.length = C.card := by
    rw [hperm.length_eq]; simp [l0]
  set x := xOf P k C fuel with hx
  have hall : ∀ a' ∈ l, a'.1 ∈ x.2.2.2.1 ∧ a'.1 ∉ ((0, P.lo k, []) : Key).2.2 ∧
      a'.2.1 < x.2.2.2.2.1 ∧ a'.2.1 < x.2.2.2.1.length ∧ (rC x a'.1 : ℝ) ≤ a'.2.2 ∧
      a'.2.2 + (pJ x a'.1 : ℝ) ≤ (dC x a'.1 : ℝ) := by
    intro a' ha'
    obtain ⟨j, hj, rfl⟩ := hmemC a' ha'
    obtain ⟨i, hw, hfi⟩ := hf j hj
    have hwin := hw0win j i _ hw
    have hex := hexec j i _ hw
    refine ⟨(mem_jl_fin C j).2 hj, by simp, ?_, ?_, ?_, ?_⟩
    · show rank (f j).1 < I.m
      exact lt_of_le_of_lt (hrank_le _) (hfi ▸ i.2)
    · show rank (f j).1 < (jl C).length
      rw [length_jl]
      exact lt_of_lt_of_le (hrank_lt _ (Finset.mem_image_of_mem _ hj)) hMcard
    · show (rC x j : ℝ) ≤ (f j).2
      rw [hx, rC_xOf]; push_cast; exact max_le hwin.1 hex.1
    · show (f j).2 + (pJ x j : ℝ) ≤ (dC x j : ℝ)
      rw [hx, pJ_xOf, dC_xOf]; push_cast
      refine le_min (le_min hwin.2 hex.2) (le_trans hex.2 (by exact_mod_cast hhi))
  have hpw : l.Pairwise (fun a b : ℕ × ℕ × ℝ =>
      a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 + (pJ x a.1 : ℝ) ≤ b.2.2)) := by
    have h1 : l.Pairwise relLex := List.pairwise_insertionSort relLex l0
    have h2 : l.Pairwise (fun x y : ℕ × ℕ × ℝ => x.1 ≠ y.1) := List.pairwise_map.1 hnd
    refine (h1.and h2).imp_of_mem fun {u v} hu hv ⟨huv, hne⟩ => ?_
    rcases huv with h | ⟨h, hS⟩
    · exact Or.inl h
    · right; refine ⟨h, ?_⟩
      obtain ⟨j, hj, rfl⟩ := hmemC u hu
      obtain ⟨j', hj', rfl⟩ := hmemC v hv
      obtain ⟨i, hw, hfi⟩ := hf j hj
      obtain ⟨i', hw', hfi'⟩ := hf j' hj'
      simp only [a] at h hS hne ⊢
      have hjj : j ≠ j' := fun he => hne (by rw [he])
      have hii : i = i' := by
        have := hrank_inj _ (Finset.mem_image_of_mem _ hj) _ (Finset.mem_image_of_mem _ hj') h
        exact Fin.ext (hfi.symm.trans (this.trans hfi'))
      subst hii
      rw [hx, pJ_xOf]
      rcases hw0ov j j' i _ _ hjj hw hw' with h' | h'
      · exact h'
      · have hp : (1 : ℝ) ≤ I.p j' := by exact_mod_cast (hI j').1
        linarith
  have hhead : ∀ a' ∈ l.head?, ((0, P.lo k, []) : Key).1 < a'.2.1 ∨
      (((0, P.lo k, []) : Key).1 = a'.2.1 ∧ ((((0, P.lo k, []) : Key).2.1 : ℕ) : ℝ) ≤ a'.2.2) := by
    intro a' ha'
    have ha'l : a' ∈ l := List.mem_of_mem_head? ha'
    obtain ⟨j, hj, rfl⟩ := hmemC a' ha'l
    obtain ⟨i, hw, -⟩ := hf j hj
    have hex := hexec j i _ hw
    rcases Nat.eq_zero_or_pos (rank (f j).1) with h0 | h0
    · right; exact ⟨h0.symm, hex.1⟩
    · left; exact h0
  have hstart : ∃ y ∈ layer x 0, y.1 = ((0, P.lo k, []) : Key) :=
    ⟨((0, P.lo k, []), []), by simp [layer, init, hx], rfl⟩
  obtain ⟨y, hy⟩ := walk x l 0 ((0, P.lo k, []), []) hstart hall hnd hpw.isChain hhead
  refine ⟨y, ?_⟩
  rw [zero_add, hlen] at hy
  rw [length_jl]; exact hy
theorem sound (_hhi : P.hi k ≤ fuel) (st : St) (hst : Inv (xOf P k C fuel) (jl C).length st) :
    P.WitnessIn k C (schedOf I st.2) := by
  obtain ⟨hE, hP, -, -, hlen, -, -⟩ := hst
  set x := xOf P k C fuel with hx
  have hnd : (st.2.map (·.1)).Nodup := by
    rw [List.Nodup, List.pairwise_map]; exact hP.imp fun h => h.1
  have hm : ∀ t ∈ st.2, t.2.1 < I.m := fun t ht => (hE t ht).2.2.1
  have hsub : st.2.map (·.1) ⊆ jl C := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact (hE t ht).1
  have hperm : (st.2.map (·.1)).Perm (jl C) :=
    (hnd.subperm hsub).perm_of_length_le (by rw [List.length_map, hlen])
  have hdat : ∀ t ∈ st.2, ∀ j : Fin I.n, t.1 = j →
      I.r j ≤ t.2.2 ∧ P.lo k ≤ t.2.2 ∧ t.2.2 + I.p j ≤ I.d j ∧ t.2.2 + I.p j ≤ P.hi k := by
    intro t ht j htj
    obtain ⟨-, -, -, h4, h5, -⟩ := hE t ht
    rw [htj, hx, rC_xOf] at h4
    rw [htj, hx, pJ_xOf, dC_xOf] at h5
    refine ⟨le_trans (le_max_left _ _) h4, le_trans (le_max_right _ _) h4, ?_, ?_⟩
    · exact le_trans h5 (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans h5 (le_trans (min_le_left _ _) (min_le_right _ _))
  refine ⟨⟨fun j i S hs => ?_, fun j j' i S S' hjj hs hs' => ?_⟩, ?_, fun j i S hs => ?_⟩
  · obtain ⟨t, ht, h1, -, h3⟩ := (R1.schedOf_some hnd hm j i S).1 hs
    obtain ⟨d1, -, d3, -⟩ := hdat t ht j h1
    rw [← h3]
    exact ⟨by exact_mod_cast d1, by exact_mod_cast d3⟩
  · obtain ⟨t, ht, h1, h2, h3⟩ := (R1.schedOf_some hnd hm j i S).1 hs
    obtain ⟨u, hu, u1, u2, u3⟩ := (R1.schedOf_some hnd hm j' i S').1 hs'
    have htu : t ≠ u := fun he => hjj (Fin.ext (h1.symm.trans ((congrArg (·.1) he).trans u1)))
    rw [← h3, ← u3]
    rcases R1.Ex.pairwise_either hP t ht u hu htu with h | h
    · have := h.2 (h2.trans u2.symm)
      rw [hx, h1, pJ_xOf] at this
      left; exact_mod_cast this
    · have := h.2 (u2.trans h2.symm)
      rw [hx, u1, pJ_xOf] at this
      right; exact_mod_cast this
  · ext j
    simp only [scheduled, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [R1.schedOf_isSome hnd hm j, hperm.mem_iff, mem_jl_fin]
  · obtain ⟨t, ht, h1, -, h3⟩ := (R1.schedOf_some hnd hm j i S).1 hs
    obtain ⟨-, d2, -, d4⟩ := hdat t ht j h1
    rw [← h3]
    exact ⟨by exact_mod_cast d2, by exact_mod_cast d4⟩
end
theorem headD_mem {α : Type} {l : List α} {d : α} {y : α} (h : y ∈ l) : l.headD d ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp
theorem wit_spec : ∀ c : ℕ, ∃ e : ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (k : Fin P.len)
      (C : Finset (Fin I.n)), (∃ w, P.WitnessIn k C w) → C.card ≤ c * (Nat.log 2 I.T + 1) →
      ∀ fuel : ℕ, ((I.n + 2) * (I.T + 2)) ^ e ≤ fuel →
        P.WitnessIn k C (schedOf I (wit (fuel, P.lo k, P.hi k, jl C, ofInst I))) := by
  intro c
  refine ⟨c + 1, fun I hI P k C hw hcard fuel hfuel => ?_⟩
  set B := (I.n + 2) * (I.T + 2) with hB
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have hBc : B ^ c ≤ fuel := le_trans (Nat.pow_le_pow_right hB1 (Nat.le_succ c)) hfuel
  have hTB : I.T + 2 ≤ B := by rw [hB]; nlinarith
  have hTB2 : 2 * (I.T + 2) ≤ B := by rw [hB]; nlinarith
  have hBf : B ≤ fuel := le_trans (Nat.le_self_pow (by omega) B) hfuel
  have hhiT : P.hi k ≤ I.T := by
    unfold Partition.hi
    calc P.pt k.succ ≤ P.pt (Fin.last _) := P.pt_mono.monotone (Fin.le_last _)
      _ = I.T := P.pt_last
  have hhi : P.hi k ≤ fuel := by omega
  have h2log : 2 ^ (Nat.log 2 I.T + 1) ≤ B := by
    rcases Nat.eq_zero_or_pos I.T with h0 | h0
    · have : Nat.log 2 I.T = 0 := by rw [h0]; simp
      rw [this]; omega
    · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 h0)
      rw [pow_succ]; omega
  have hpow : 2 ^ C.card ≤ fuel := by
    calc 2 ^ C.card ≤ 2 ^ (c * (Nat.log 2 I.T + 1)) := Nat.pow_le_pow_right (by norm_num) hcard
      _ = (2 ^ (Nat.log 2 I.T + 1)) ^ c := by rw [← pow_mul, mul_comm]
      _ ≤ B ^ c := Nat.pow_le_pow_left h2log c
      _ ≤ fuel := hBc
  have hclog : C.card ≤ Nat.log 2 fuel := Nat.le_log_of_pow_le (by norm_num) hpow
  have htrim : trim (fuel, P.lo k, P.hi k, jl C, ofInst I) = xOf P k C fuel := by
    simp only [trim, xOf]
    rw [List.take_of_length_le (by rw [length_jl]; exact hclog)]
  unfold wit
  rw [htrim]
  obtain ⟨y, hy⟩ := complete P k C fuel hI hw hhi
  have hmem := headD_mem (d := dflt) hy
  exact sound P k C fuel hhi _ (inv_layer _ _ _ hmem)
end CoordBoundaries.Throughput.M2.CW
end


