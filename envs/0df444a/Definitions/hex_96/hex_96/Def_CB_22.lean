-- Prove2me | Definitions.hex_96.hex_96.Def_CB_22
-- name    : CB_22
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:53:23.975132+00:00
-- url     : https://prove2.me/theorems/9696f680-c569-57bd-b367-b60080e3f9a9
-- title:
--   Coordinating Boundaries library, part 22
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ALG0.Sound`, `Solutions.ALG0.Poly`, `Solutions.ALG0.PolyParse`, `Stub:CoordBoundaries.Throughput.Alg.better_polytime` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_ea.hex_46.Def_CB_17

section
open Classical CongruencyTU
namespace CoordBoundaries.Throughput.Alg
def gT (t : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ := ((t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ))
theorem triples_toOut (s : LSched) : triples (toOut s) = some (s.map gT) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    simp only [toOut, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [triples, ih]; rfl
theorem job_ofInst (I : Instance) (j : Fin I.n) : job (ofInst I) j = (I.p j, I.r j, I.d j) := by
  simp [job, ofInst, List.getD_eq_getElem?_getD]
theorem find_gT (s : LSched) (_hnd : (s.map (·.1)).Nodup) (x : ℤ × ℤ × ℤ) (j : ℕ)
    (h : (s.map gT).find? (fun t => t.1 == (j : ℤ)) = some x) :
    ∃ t ∈ s, t.1 = j ∧ x = gT t := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  refine ⟨t, ht, ?_, rfl⟩
  simp [gT] at hp; exact_mod_cast hp
theorem find_gT_of_mem (s : LSched) (hnd : (s.map (·.1)).Nodup) (t : ℕ × ℕ × ℕ) (ht : t ∈ s) :
    (s.map gT).find? (fun u => u.1 == (t.1 : ℤ)) = some (gT t) := by
  cases hf : (s.map gT).find? (fun u => u.1 == (t.1 : ℤ)) with
  | none =>
    rw [List.find?_eq_none] at hf
    have := hf (gT t) (List.mem_map_of_mem ht)
    simp [gT] at this
  | some x =>
    obtain ⟨u, hu, hut, rfl⟩ := find_gT s hnd x t.1 hf
    rw [List.inj_on_of_nodup_map hnd hu ht hut]
theorem feasB_sound' (I : Instance) (s : LSched) (h : feasB (ofInst I) s = true) :
    OutFeasible I (toOut s) ∧ thr I (toOut s) = s.length := by
  simp only [feasB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨hnd, hall⟩, hpair⟩ := h
  have hn : (ofInst I).2.length = I.n := by simp [ofInst]
  have hcond : (∀ t ∈ s.map gT, 0 ≤ t.1 ∧ t.1 < (I.n : ℤ) ∧ 0 ≤ t.2.1 ∧ t.2.1 < (I.m : ℤ)) ∧
      ((s.map gT).map Prod.fst).Nodup := by
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨⟨h1, h2⟩, _⟩, _⟩ := hall t ht
      rw [hn] at h1
      simp only [gT]; refine ⟨by positivity, by exact_mod_cast h1, by positivity, ?_⟩
      exact_mod_cast h2
    · have := hnd.map (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective
      simpa [List.map_map, Function.comp_def, gT] using this
  set σ : Sched I := fun j =>
        match (s.map gT).find? (fun t => t.1 == (j : ℤ)) with
        | none => none
        | some t =>
          if h : t.2.1.toNat < I.m then some (⟨t.2.1.toNat, h⟩, (t.2.2 : ℝ)) else none with hσ
  have hdec : decode I (toOut s) = some σ := by
    unfold decode; rw [triples_toOut]; dsimp only; rw [if_pos hcond]; rfl
  have hchar : ∀ (j : Fin I.n) (i : Fin I.m) (S : ℝ), σ j = some (i, S) →
      ∃ t ∈ s, t.1 = j ∧ t.2.1 = i ∧ S = t.2.2 := by
    intro j i S hj
    simp only [hσ] at hj
    split at hj
    · exact absurd hj (by simp)
    · rename_i x hx
      obtain ⟨t, ht, htj, rfl⟩ := find_gT s hnd x j hx
      split_ifs at hj with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨hi, hS⟩ := hj
      refine ⟨t, ht, htj, ?_, ?_⟩
      · rw [← hi]; simp [gT]
      · rw [← hS]; simp [gT]
  have hsome : ∀ t (ht : t ∈ s), ∃ i S, σ ⟨t.1, (by have := (hall t ht).1.1.1; rw [hn] at this; exact this)⟩ = some (i, S) := by
    intro t ht
    have hm := hall t ht
    simp only [hσ]
    rw [find_gT_of_mem s hnd t ht]
    have h2 : (gT t).2.1.toNat < I.m := by simpa [gT, ofInst] using hm.1.1.2
    dsimp only
    rw [dif_pos h2]
    exact ⟨_, _, rfl⟩
  refine ⟨⟨σ, hdec, ?_, ?_⟩, ?_⟩
  · intro j i S hj
    obtain ⟨t, ht, htj, hti, rfl⟩ := hchar j i S hj
    have hm := hall t ht
    rw [htj, job_ofInst] at hm
    obtain ⟨⟨_, h3⟩, h4⟩ := hm
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  · intro j k i S S' hjk hj hk
    obtain ⟨t, ht, htj, hti, rfl⟩ := hchar j i S hj
    obtain ⟨u, hu, huk, hui, rfl⟩ := hchar k i S' hk
    have := hpair t ht u hu
    rw [htj, huk, job_ofInst, job_ofInst] at this
    rcases this with ((h1 | h1) | h1) | h1
    · exact absurd (Fin.ext h1) hjk
    · exact absurd (hti.trans hui.symm) h1
    · left; exact_mod_cast h1
    · right; exact_mod_cast h1
  · unfold thr; rw [hdec]
    show (scheduled σ).card = s.length
    have : (scheduled σ).map Fin.valEmbedding = (s.map (·.1)).toFinset := by
      ext a
      simp only [scheduled, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨⟨i, S⟩, hiS⟩ := Option.isSome_iff_exists.mp hj
        obtain ⟨t, ht, htj, -, -⟩ := hchar j i S hiS
        exact ⟨t, ht, htj⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨i, S, hiS⟩ := hsome t ht
        exact ⟨_, by rw [hiS]; rfl, rfl⟩
    rw [← Finset.card_map, this, List.toFinset_card_of_nodup hnd, List.length_map]
theorem feasB_nil' (L : LInst) : feasB L [] = true := by
  simp [feasB]
theorem feasB_clean (L : LInst) (s : LSched) : feasB L (clean L s) = true := by
  unfold clean; split_ifs with h
  · exact h
  · exact feasB_nil' L
theorem feasB_better' (L : LInst) (s t : LSched) : feasB L (better L s t) = true := by
  unfold better; split_ifs <;> exact feasB_clean _ _
theorem better_ge_left' (L : LInst) (s t : LSched) :
    (clean L s).length ≤ (better L s t).length := by
  unfold better; split_ifs with h <;> omega
theorem better_ge_right' (L : LInst) (s t : LSched) :
    (clean L t).length ≤ (better L s t).length := by
  unfold better; split_ifs with h <;> omega
theorem getD_flatMap_block {α β : Type} (n : ℕ) (g : α → List β) (hlen : ∀ a, (g a).length = n) (d : β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length) (v : ℕ), v < n →
      (l.flatMap g).getD (i * n + v) d = (g (l[i]'hi)).getD v d := by
  intro l
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi v hv
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hv)]
    | succ i =>
      have hi' : i < l.length := by simp at hi; omega
      have : (i + 1) * n + v = (g a).length + (i * n + v) := by rw [hlen]; ring
      rw [this, List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact ih i hi' v hv
theorem enc_length (I : Instance) : (enc I).length = 2 + 3 * I.n := by
  simp [enc, List.length_flatMap, List.sum_replicate]; ring
theorem enc_getD (I : Instance) (j : ℕ) (hj : j < I.n) (v : ℕ) (hv : v < 3) :
    (enc I).getD (2 + 3 * j + v) 0 =
      [(I.p ⟨j, hj⟩ : ℤ), (I.r ⟨j, hj⟩ : ℤ), (I.d ⟨j, hj⟩ : ℤ)].getD v 0 := by
  unfold enc
  rw [show 2 + 3 * j + v = [(I.m : ℤ), (I.n : ℤ)].length + (j * 3 + v) by simp; ring,
    List.getD_append_right _ _ _ _ (by simp), Nat.add_sub_cancel_left]
  rw [getD_flatMap_block 3 _ (by intro a; simp) 0 (List.finRange I.n) j (by simpa using hj) v hv]
  simp
theorem parse_ext (I : Instance) (y : List ℤ) (hy : enc I <+: y) :
    (parseIn y).1 = ofInst I := by
  obtain ⟨rest, rfl⟩ := hy
  have hg : ∀ i, i < 2 + 3 * I.n → (enc I ++ rest).getD i 0 = (enc I).getD i 0 := fun i hi =>
    List.getD_append _ _ _ _ (by rw [enc_length]; exact hi)
  have h1 : (enc I ++ rest).getD 1 0 = I.n := by rw [hg 1 (by omega)]; simp [enc]
  have h0 : (enc I ++ rest).getD 0 0 = I.m := by rw [hg 0 (by omega)]; simp [enc]
  have hmin : min I.n (enc I ++ rest).length = I.n := by
    rw [List.length_append, enc_length]; omega
  simp only [parseIn, h1, h0, Int.toNat_natCast, ofInst, hmin]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  simp only [List.length_map, List.length_range] at hj1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have e0 := enc_getD I j hj1 0 (by omega)
  have e1 := enc_getD I j hj1 1 (by omega)
  have e2 := enc_getD I j hj1 2 (by omega)
  rw [hg _ (by omega)] ; rw [hg _ (by omega)]; rw [hg _ (by omega)]
  rw [show 2 + 3 * j = 2 + 3 * j + 0 by rfl, e0, show 3 + 3 * j = 2 + 3 * j + 1 by ring, e1,
    show 4 + 3 * j = 2 + 3 * j + 2 by ring, e2]
  simp
theorem parseIn_padIn' (mode : Bool) (k c : ℕ) (I : Instance) :
    parseIn (Wrap.padIn mode k c I) =
      (ofInst I, if I.n ≤ 1 then none else some (k, Wrap.vOf mode I ^ c)) := by
  have hpre : enc I <+: Wrap.padIn mode k c I := by
    unfold Wrap.padIn; split_ifs
    · exact List.prefix_refl _
    · rw [List.append_assoc]; exact List.prefix_append _ _
  have h1 : (Wrap.padIn mode k c I).getD 1 0 = I.n := by
    obtain ⟨rest, hr⟩ := hpre
    rw [← hr, List.getD_append _ _ _ _ (by rw [enc_length]; omega)]; simp [enc]
  have hmin : min I.n (Wrap.padIn mode k c I).length = I.n := by
    obtain ⟨rest, hr⟩ := hpre
    rw [← hr, List.length_append, enc_length]; omega
  ext1
  · exact parse_ext I _ hpre
  · simp only [parseIn, h1, Int.toNat_natCast, hmin]
    unfold Wrap.padIn
    split_ifs with hn hle hle
    · rfl
    · rw [enc_length] at hle; omega
    · simp [enc_length] at hle
    · rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [enc_length]),
        enc_length, Nat.sub_self]
      simp [enc_length]; omega
end CoordBoundaries.Throughput.Alg
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem job_poly {L : γ → LInst} {j : γ → ℕ} (hL : ComputableTidilyInPolyTime L enc encL)
    (hj : ComputableTidilyInPolyTime j enc encNat) :
    ComputableTidilyInPolyTime (fun x => job (L x) (j x)) enc
      (encPair encNat (encPair encNat encNat)) := by
  unfold job
  exact ComputableTidilyInPolyTime.listGetD_binary _ (by fun_prop) hj
end
abbrev encT : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev E1 := encPair (encPair encL encS) encT
theorem test1_poly : ComputableTidilyInPolyTime
    (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) =>
      decide (p.2.1 < p.1.1.2.length) && decide (p.2.2.1 < p.1.1.1) &&
        decide ((job p.1.1 p.2.1).2.1 ≤ p.2.2.2) &&
        decide (p.2.2.2 + (job p.1.1 p.2.1).1 ≤ (job p.1.1 p.2.1).2.2))
    E1 encBool := by
  have hj := job_poly (enc := E1) (L := fun p => p.1.1) (j := fun p => p.2.1) (by fun_prop) (by fun_prop)
  have h1 : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => p.2.1) E1 encNat := by fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => p.2.2.1) E1 encNat := by fun_prop
  have h3 : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => p.2.2.2) E1 encNat := by fun_prop
  have hm : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => p.1.1.1) E1 encNat := by fun_prop
  have hl0 : ComputableInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => p.1.1.2) E1 (encList encT) := by fun_prop
  have hlen := (ComputableInPolyTime.length_list_binary' hl0).tidy
  have hjp : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => (job p.1.1 p.2.1).1) E1 encNat :=
    ComputableTidilyInPolyTime.fst' hj
  have hjr : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => (job p.1.1 p.2.1).2.1) E1 encNat :=
    ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.snd' hj)
  have hjd : ComputableTidilyInPolyTime (fun p : (LInst × LSched) × (ℕ × ℕ × ℕ) => (job p.1.1 p.2.1).2.2) E1 encNat :=
    ComputableTidilyInPolyTime.snd' (ComputableTidilyInPolyTime.snd' hj)
  exact ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.bool_and'
    (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_lt' h1 hlen)
      (ComputableTidilyInPolyTime.binary_lt' h2 hm)) (ComputableTidilyInPolyTime.binary_le' hjr h3))
    (ComputableTidilyInPolyTime.binary_le' (ComputableTidilyInPolyTime.binary_add' h3 hjp) hjd)
abbrev E2 := encPair E1 encT
theorem test2_poly : ComputableTidilyInPolyTime
    (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
      decide (p.1.2.1 = p.2.1) || decide (p.1.2.2.1 ≠ p.2.2.1) ||
        decide (p.1.2.2.2 + (job p.1.1.1 p.1.2.1).1 ≤ p.2.2.2) ||
        decide (p.2.2.2 + (job p.1.1.1 p.2.1).1 ≤ p.1.2.2.2))
    E2 encBool := by
  have hj := job_poly (enc := E2) (L := fun p => p.1.1.1) (j := fun p => p.1.2.1) (by fun_prop) (by fun_prop)
  have hj' := job_poly (enc := E2) (L := fun p => p.1.1.1) (j := fun p => p.2.1) (by fun_prop) (by fun_prop)
  have a1 : ComputableTidilyInPolyTime (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.1.2.1) E2 encNat := by fun_prop
  have a2 : ComputableTidilyInPolyTime (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.1.2.2.1) E2 encNat := by fun_prop
  have a3 : ComputableTidilyInPolyTime (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.1.2.2.2) E2 encNat := by fun_prop
  have b1 : ComputableTidilyInPolyTime (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.2.1) E2 encNat := by fun_prop
  have b2 : ComputableTidilyInPolyTime (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.2.2.1) E2 encNat := by fun_prop
  have b3 : ComputableTidilyInPolyTime (fun p : ((LInst × LSched) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) => p.2.2.2) E2 encNat := by fun_prop
  have c1 := ComputableTidilyInPolyTime.decide_eq' a1 b1
  have c2 := ComputableTidilyInPolyTime.decide_ne a2 b2
  have c3 := ComputableTidilyInPolyTime.binary_le' (ComputableTidilyInPolyTime.binary_add' a3 (ComputableTidilyInPolyTime.fst' hj)) b3
  have c4 := ComputableTidilyInPolyTime.binary_le' (ComputableTidilyInPolyTime.binary_add' b3 (ComputableTidilyInPolyTime.fst' hj')) a3
  exact ComputableTidilyInPolyTime.bool_or.comp ((ComputableTidilyInPolyTime.bool_or.comp
    ((ComputableTidilyInPolyTime.bool_or.comp (c1.prod c2)).prod c3)).prod c4)
theorem feasB_tidy : ComputableTidilyInPolyTime (fun x : LInst × LSched => feasB x.1 x.2)
    (encPair encL encS) encBool := by
  have hs : ComputableTidilyInPolyTime (fun x : LInst × LSched => x.2) (encPair encL encS) encS := by fun_prop
  have hnd0 : ComputableInPolyTime (fun x : LInst × LSched => x.2.map (·.1)) (encPair encL encS) (encList encNat) := by
    fun_prop
  have hnd := (ComputableInPolyTime.decide_nodup hnd0).tidy
  have hall1 := ComputableTidilyInPolyTime.allWithInput (list := fun x : LInst × LSched => x.2)
    (test := fun x t => decide (t.1 < x.1.2.length) && decide (t.2.1 < x.1.1) &&
        decide ((job x.1 t.1).2.1 ≤ t.2.2) && decide (t.2.2 + (job x.1 t.1).1 ≤ (job x.1 t.1).2.2)) hs test1_poly
  have hs2 : ComputableTidilyInPolyTime (fun q : (LInst × LSched) × (ℕ × ℕ × ℕ) => q.1.2) E1 encS := by fun_prop
  have hmid := ComputableTidilyInPolyTime.allWithInput (list := fun q : (LInst × LSched) × (ℕ × ℕ × ℕ) => q.1.2)
    (test := fun q u => decide (q.2.1 = u.1) || decide (q.2.2.1 ≠ u.2.1) ||
        decide (q.2.2.2 + (job q.1.1 q.2.1).1 ≤ u.2.2) ||
        decide (u.2.2 + (job q.1.1 u.1).1 ≤ q.2.2.2)) hs2 test2_poly
  have hall2 := ComputableTidilyInPolyTime.allWithInput (list := fun x : LInst × LSched => x.2)
    (test := fun x t => x.2.all fun u => decide (t.1 = u.1) || decide (t.2.1 ≠ u.2.1) ||
        decide (t.2.2 + (job x.1 t.1).1 ≤ u.2.2) || decide (u.2.2 + (job x.1 u.1).1 ≤ t.2.2)) hs hmid
  exact ComputableTidilyInPolyTime.bool_and.comp ((ComputableTidilyInPolyTime.bool_and.comp (hnd.prod hall1)).prod hall2)
theorem feasB_polytime' :
    ComputableInPolyTime (fun x : LInst × LSched => feasB x.1 x.2) (encPair encL encS) encBool :=
  .of_tidy feasB_tidy
section
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem feasB_poly {L : γ → LInst} {s : γ → LSched}
    (hL : ComputableTidilyInPolyTime L enc encL) (hs : ComputableTidilyInPolyTime s enc encS) :
    ComputableTidilyInPolyTime (fun x => feasB (L x) (s x)) enc encBool :=
  feasB_tidy.comp (hL.prod hs)
@[fun_prop] theorem clean_poly {L : γ → LInst} {s : γ → LSched}
    (hL : ComputableTidilyInPolyTime L enc encL) (hs : ComputableTidilyInPolyTime s enc encS) :
    ComputableTidilyInPolyTime (fun x => clean (L x) (s x)) enc encS := by
  unfold clean
  exact ComputableTidilyInPolyTime.cond (feasB_poly hL hs) hs (ComputableTidilyInPolyTime.const [])
end
theorem better_polytime' :
    ComputableInPolyTime (fun x : LInst × LSched × LSched => better x.1 x.2.1 x.2.2)
      (encPair encL (encPair encS encS)) encS := by
  apply ComputableInPolyTime.of_tidy
  unfold better
  have h1 : ComputableTidilyInPolyTime (fun x : LInst × LSched × LSched => clean x.1 x.2.1)
      (encPair encL (encPair encS encS)) encS := clean_poly (by fun_prop) (by fun_prop)
  have h2 : ComputableTidilyInPolyTime (fun x : LInst × LSched × LSched => clean x.1 x.2.2)
      (encPair encL (encPair encS encS)) encS := clean_poly (by fun_prop) (by fun_prop)
  have l1 := (ComputableTidilyInPolyTime.length_list (encPair encNat (encPair encNat encNat))).comp h1
  have l2 := (ComputableTidilyInPolyTime.length_list (encPair encNat (encPair encNat encNat))).comp h2
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' l1 l2) h2 h1
theorem toOut_polytime' : ComputableInPolyTime toOut encS (encList encIntBin) := by
  apply ComputableInPolyTime.of_tidy
  unfold toOut
  fun_prop
end CoordBoundaries.Throughput.Alg
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem nCap_poly : ComputableInPolyTime (fun y : List ℤ => min (y.getD 1 0).toNat y.length)
    (encList encIntBin) encUnary := by
  have h1 : ComputableInPolyTime (fun y : List ℤ => (y.getD 1 0).toNat) (encList encIntBin) encNat := by
    fun_prop
  have h2 : ComputableInPolyTime (fun y : List ℤ => y.length) (encList encIntBin) encUnary := by
    fun_prop
  simpa only [min_comm] using ComputableInPolyTime.binary_min_unary' h2 h1
theorem parseIn_polytime' : ComputableInPolyTime parseIn (encList encIntBin)
      (encPair encL (encOption (encPair encNat encUnary))) := by
  have hn := nCap_poly
  unfold parseIn
  fun_prop
end CoordBoundaries.Throughput.Alg
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
theorem better_polytime :
    ComputableInPolyTime (fun x : LInst × LSched × LSched => better x.1 x.2.1 x.2.2)
      (encPair encL (encPair encS encS)) encS := by
  first
  | exact @CoordBoundaries.Throughput.Alg.better_polytime'
  | exact CoordBoundaries.Throughput.Alg.better_polytime'
  | (apply CoordBoundaries.Throughput.Alg.better_polytime' <;> assumption)
end CoordBoundaries.Throughput.Alg
end


