-- Prove2me | Definitions.hex_05.hex_8a.Def_CCT_TM_GREEDYA
-- name    : CCT_TM_GREEDYA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:59.412876+00:00
-- url     : https://prove2.me/theorems/058a78b1-a49f-564d-8e66-879d551c8250
-- title:
--   Greedy hitting set with buckets, part 1
-- statement:
--   First half of a verified greedy hitting-set program (bucketed maximum-coverage selection) over groups given as arrays.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_6d.hex_69.Def_CCT_TM_BASE

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section GrMath

variable (start mem : ℕ → ℕ) (d M : ℕ)

def grS (g : ℕ) : Finset ℕ := ((List.range d).map (fun k => mem (start g + k))).toFinset

def grRem (C : Finset ℕ) : List (Finset ℕ) :=
  ((List.range M).filter (fun g => g ∉ C)).map (grS start mem d)

def grU (C : Finset ℕ) (u : ℕ) : ℕ :=
  ((Finset.range M).filter (fun g => g ∉ C ∧ u ∈ grS start mem d g)).card

def grGl (u : ℕ) : List ℕ := (List.range M).filter (fun g => u ∈ grS start mem d g)

def grKf (i : ℕ) : ℕ := mem (start (i / d) + i % d)

def grGP (V : Finset ℕ) (sel : List ℕ) (C : Finset ℕ) : Prop :=
  ∀ rest, Greedy V (grRem start mem d M C) rest → Greedy V (grRem start mem d M ∅) (sel ++ rest)

end GrMath

theorem gr_len_filter_range (M : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range M).filter (fun g => p g)).length = ((Finset.range M).filter p).card := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : p M
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]; simp [h]
    · rw [if_neg h]; simp [h]

theorem gr_uncov (start mem : ℕ → ℕ) (d M : ℕ) (C : Finset ℕ) (u : ℕ) :
    uncoveredCount (grRem start mem d M C) u = grU start mem d M C u := by
  unfold uncoveredCount grRem grU
  rw [List.filter_map, List.length_map, List.filter_filter, ← gr_len_filter_range]
  congr 1
  apply List.filter_congr
  intro g _
  simp [Function.comp, Bool.and_comm]

theorem gr_rem_empty (start mem : ℕ → ℕ) (d M : ℕ) :
    grRem start mem d M ∅ =
      (List.range M).map (fun g => ((List.range d).map (fun k => mem (start g + k))).toFinset) := by
  unfold grRem grS; simp

theorem gr_rem_filter (start mem : ℕ → ℕ) (d M : ℕ) (C C' : Finset ℕ) (v : ℕ)
    (h : ∀ g < M, g ∈ C' ↔ g ∈ C ∨ v ∈ grS start mem d g) :
    (grRem start mem d M C).filter (fun s => v ∉ s) = grRem start mem d M C' := by
  unfold grRem
  rw [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro g hg
  rw [List.mem_range] at hg
  have := h g hg
  by_cases h1 : g ∈ C <;> by_cases h2 : v ∈ grS start mem d g <;> simp_all

theorem gr_gp_nil (start mem : ℕ → ℕ) (d M : ℕ) (V : Finset ℕ) : grGP start mem d M V [] ∅ :=
  fun rest h => by simpa using h

theorem gr_gp_step (start mem : ℕ → ℕ) (d M : ℕ) (V : Finset ℕ) (sel : List ℕ) (C C' : Finset ℕ)
    (v : ℕ) (hgp : grGP start mem d M V sel C)
    (hC : ∀ g < M, g ∈ C' ↔ g ∈ C ∨ v ∈ grS start mem d g) (hv : v ∈ V)
    (hpos : 0 < grU start mem d M C v) (hmax : ∀ u ∈ V, grU start mem d M C u ≤ grU start mem d M C v) :
    grGP start mem d M V (sel ++ [v]) C' := by
  intro rest h
  rw [List.append_assoc, List.singleton_append]
  apply hgp
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [gr_uncov]; exact hpos
  · intro u hu; rw [gr_uncov, gr_uncov]; exact hmax u hu
  · rw [gr_rem_filter start mem d M C C' v hC]; exact h

theorem gr_gp_end (start mem : ℕ → ℕ) (d M : ℕ) (V : Finset ℕ) (sel : List ℕ) (C : Finset ℕ)
    (hgp : grGP start mem d M V sel C) (hall : ∀ g < M, g ∈ C) :
    Greedy V (grRem start mem d M ∅) sel := by
  have e : grRem start mem d M C = [] := by
    unfold grRem
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro g hg; rw [List.mem_range] at hg; simp [hall g hg]
  have := hgp [] (by rw [e]; rfl)
  simpa using this

theorem gr_U_le (start mem : ℕ → ℕ) (d M : ℕ) (C : Finset ℕ) (u : ℕ) : grU start mem d M C u ≤ M := by
  unfold grU
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem gr_Gl_len (start mem : ℕ → ℕ) (d M : ℕ) (u : ℕ) :
    (grGl start mem d M u).length = grU start mem d M ∅ u := by
  unfold grGl grU
  rw [gr_len_filter_range]
  congr 1
  ext g; simp

theorem gr_Gl_len_le (start mem : ℕ → ℕ) (d M : ℕ) (u : ℕ) : (grGl start mem d M u).length ≤ M := by
  rw [gr_Gl_len]; exact gr_U_le _ _ _ _ _ _

theorem gr_mem_Gl (start mem : ℕ → ℕ) (d M : ℕ) (u g : ℕ) :
    g ∈ grGl start mem d M u ↔ g < M ∧ u ∈ grS start mem d g := by
  unfold grGl; simp

theorem gr_U_insert (start mem : ℕ → ℕ) (d M : ℕ) (C : Finset ℕ) (g u : ℕ) (hg : g < M) (hgC : g ∉ C) :
    grU start mem d M C u = grU start mem d M (insert g C) u + if u ∈ grS start mem d g then 1 else 0 := by
  unfold grU
  by_cases hu : u ∈ grS start mem d g
  · rw [if_pos hu]
    have e : (Finset.range M).filter (fun g' => g' ∉ C ∧ u ∈ grS start mem d g') =
        insert g ((Finset.range M).filter (fun g' => g' ∉ insert g C ∧ u ∈ grS start mem d g')) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxC, hxu⟩
        by_cases e : x = g
        · left; exact e
        · right; exact ⟨hx, by simp [e, hxC], hxu⟩
      · rintro (rfl | ⟨hx, hxC, hxu⟩)
        · exact ⟨hg, hgC, hu⟩
        · simp only [not_or] at hxC
          exact ⟨hx, hxC.2, hxu⟩
    rw [e, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hu, Nat.add_zero]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨hx, hxC, hxu⟩
      refine ⟨hx, ⟨fun e => hu (e ▸ hxu), hxC⟩, hxu⟩
    · rintro ⟨hx, ⟨_, hxC⟩, hxu⟩; exact ⟨hx, hxC, hxu⟩

def grR (start mem : ℕ → ℕ) (d g k u : ℕ) : ℕ :=
  ((Finset.range d).filter (fun k' => k ≤ k' ∧ mem (start g + k') = u)).card

theorem gr_R_end (start mem : ℕ → ℕ) (d g u : ℕ) : grR start mem d g d u = 0 := by
  unfold grR
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx; simp at hx; omega

theorem gr_R_step (start mem : ℕ → ℕ) (d g k u : ℕ) (hk : k < d) :
    grR start mem d g k u = grR start mem d g (k + 1) u + if mem (start g + k) = u then 1 else 0 := by
  unfold grR
  by_cases h : mem (start g + k) = u
  · rw [if_pos h]
    have e : (Finset.range d).filter (fun k' => k ≤ k' ∧ mem (start g + k') = u) =
        insert k ((Finset.range d).filter (fun k' => k + 1 ≤ k' ∧ mem (start g + k') = u)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hkx, hxu⟩
        by_cases e : x = k
        · left; exact e
        · right; exact ⟨hx, by omega, hxu⟩
      · rintro (rfl | ⟨hx, hkx, hxu⟩)
        · exact ⟨hk, le_refl _, h⟩
        · exact ⟨hx, by omega, hxu⟩
    rw [e, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, Nat.add_zero]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, hkx, hxu⟩
      refine ⟨hx, ?_, hxu⟩
      rcases Nat.lt_or_ge k x with h1 | h1
      · omega
      · exact absurd (show x = k by omega ▸ hxu) h
    · rintro ⟨hx, hkx, hxu⟩; exact ⟨hx, by omega, hxu⟩

theorem gr_R_zero (start mem : ℕ → ℕ) (d g u : ℕ)
    (hdist : ∀ k1 < d, ∀ k2 < d, mem (start g + k1) = mem (start g + k2) → k1 = k2) :
    grR start mem d g 0 u = if u ∈ grS start mem d g then 1 else 0 := by
  unfold grR grS
  by_cases hu : u ∈ ((List.range d).map (fun k => mem (start g + k))).toFinset
  · rw [if_pos hu]
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hu
    obtain ⟨k0, hk0, e0⟩ := hu
    rw [Finset.card_eq_one]
    refine ⟨k0, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, zero_le, true_and]
    constructor
    · rintro ⟨hx, hxu⟩; exact hdist x hx k0 hk0 (hxu.trans e0.symm)
    · rintro rfl; exact ⟨hk0, e0⟩
  · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hxu
    simp only [Finset.mem_range] at hx
    apply hu
    simp only [List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨x, hx, hxu.2⟩

theorem gr_inc_block (start mem : ℕ → ℕ) (d M c : ℕ) (hd : 1 ≤ d)
    (hdist : ∀ k1 < d, ∀ k2 < d, mem (start M + k1) = mem (start M + k2) → k1 = k2) :
    (((List.range d).map (fun k => M * d + k)).filter (fun i => grKf start mem d i = c)).map (· / d) =
      if c ∈ grS start mem d M then [M] else [] := by
  rw [List.filter_map, List.map_map]
  have e1 : ((List.range d).filter ((fun i => decide (grKf start mem d i = c)) ∘ fun k => M * d + k)) =
      (List.range d).filter (fun k => mem (start M + k) = c) := by
    apply List.filter_congr
    intro k hk
    rw [List.mem_range] at hk
    have h1 : (M * d + k) / d = M := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
    have h2 : (M * d + k) % d = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp [Function.comp, grKf, h1, h2]
  rw [e1]
  have e2 : ((List.range d).filter (fun k => mem (start M + k) = c)).map ((· / d) ∘ fun k => M * d + k) =
      ((List.range d).filter (fun k => mem (start M + k) = c)).map (fun _ => M) := by
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_filter, List.mem_range] at hk
    simp only [Function.comp]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk.1, Nat.zero_add]
  rw [e2]
  unfold grS
  by_cases hu : c ∈ ((List.range d).map (fun k => mem (start M + k))).toFinset
  · rw [if_pos hu]
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hu
    obtain ⟨k0, hk0, e0⟩ := hu
    have e3 : (List.range d).filter (fun k => mem (start M + k) = c) = (List.range d).filter (· = k0) := by
      apply List.filter_congr
      intro k hk; rw [List.mem_range] at hk
      simp only [decide_eq_decide]
      constructor
      · intro h; exact hdist k hk k0 hk0 (h.trans e0.symm)
      · rintro rfl; exact e0
    rw [e3, List.filter_eq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hk0)]
    rfl
  · rw [if_neg hu]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro k hk h
    apply hu
    simp only [List.mem_toFinset, List.mem_map, List.mem_range]
    rw [List.mem_range] at hk
    exact ⟨k, hk, by simpa using h⟩

theorem gr_inc_list (start mem : ℕ → ℕ) (d c : ℕ) (hd : 1 ≤ d) : ∀ (M : ℕ)
    (_hdist : ∀ g < M, ∀ k1 < d, ∀ k2 < d, mem (start g + k1) = mem (start g + k2) → k1 = k2),
    ((List.range (M * d)).filter (fun i => grKf start mem d i = c)).map (· / d) =
      grGl start mem d M c := by
  intro M
  induction M with
  | zero => intro _; simp [grGl]
  | succ M ih =>
    intro hdist
    rw [show (M + 1) * d = M * d + d by ring, List.range_add, List.filter_append, List.map_append,
      ih (fun g hg => hdist g (by omega)),
      gr_inc_block start mem d M c hd (hdist M (by omega))]
    unfold grGl
    rw [List.range_succ, List.filter_append]
    by_cases h : c ∈ grS start mem d M <;> simp [h]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def grPR (K : ℕ) (s : HS) (A : ISt) (Q : ISt → ℕ → Prop) : Prop := ∃ t A', IExec K s A t A' ∧ Q A' t

section PR
variable {K : ℕ}

theorem grPR_of_runs {s : HS} {A : ISt} {c : ℕ} {P : ISt → Prop} {Q : ISt → ℕ → Prop}
    (h : IRuns K s A c P) (hq : ∀ A' t, P A' → t ≤ c → Q A' t) : grPR K s A Q := by
  obtain ⟨t, A', E, p, ht⟩ := h; exact ⟨t, A', E, hq A' t p ht⟩

theorem grPR_to_runs {s : HS} {A : ISt} {c : ℕ} {P : ISt → Prop}
    (h : grPR K s A (fun A' t => P A' ∧ t ≤ c)) : IRuns K s A c P := by
  obtain ⟨t, A', E, p, ht⟩ := h; exact ⟨t, A', E, p, ht⟩

theorem grPR_mono {s : HS} {A : ISt} {Q Q' : ISt → ℕ → Prop} (h : grPR K s A Q)
    (hq : ∀ A' t, Q A' t → Q' A' t) : grPR K s A Q' := by
  obtain ⟨t, A', E, q⟩ := h; exact ⟨t, A', E, hq A' t q⟩

theorem grPR_seq {s1 s2 : HS} {A : ISt} {Q : ISt → ℕ → Prop}
    (h : grPR K s1 A (fun A1 t1 => grPR K s2 A1 (fun A2 t2 => Q A2 (t1 + t2)))) :
    grPR K (.seq s1 s2) A Q := by
  obtain ⟨t1, A1, E1, t2, A2, E2, q⟩ := h
  exact ⟨t1 + t2, A2, IExec.seq _ _ _ _ _ _ _ E1 E2, q⟩

theorem grPR_seqs_cons {s : HS} {r : List HS} {A : ISt} {Q : ISt → ℕ → Prop}
    (h : grPR K s A (fun A1 t1 => grPR K (seqs r) A1 (fun A2 t2 => Q A2 (t1 + t2)))) :
    grPR K (seqs (s :: r)) A Q := grPR_seq h

theorem grPR_seqs_nil {A : ISt} {Q : ISt → ℕ → Prop} (h : Q A 0) : grPR K (seqs []) A Q :=
  ⟨0, A, IExec.skip A, h⟩

theorem grPR_skip {A : ISt} {Q : ISt → ℕ → Prop} (h : Q A 0) : grPR K .skip A Q :=
  ⟨0, A, IExec.skip A, h⟩

theorem grPR_ite {c : Fin NV} {a b : HS} {A : ISt} {Q : ISt → ℕ → Prop}
    (ha : A.v c < 0 → grPR K a A (fun A' t => Q A' (t + 1)))
    (hb : ¬ A.v c < 0 → grPR K b A (fun A' t => Q A' (t + 5))) : grPR K (.ite c a b) A Q := by
  by_cases hc : A.v c < 0
  · obtain ⟨t, A', E, q⟩ := ha hc; exact ⟨t + 1, A', IExec.iteT _ _ _ _ _ _ hc E, q⟩
  · obtain ⟨t, A', E, q⟩ := hb hc; exact ⟨t + 5, A', IExec.iteF _ _ _ _ _ _ hc E, q⟩

theorem grPR_wp {s : HS} {A : ISt} {P : ISt → Prop} {Q : ISt → ℕ → Prop} (h : wp K s P A)
    (hq : ∀ A' t, P A' → t ≤ wcost s → Q A' t) : grPR K s A Q :=
  grPR_of_runs (wp_ok s P A h) hq

theorem gr_loop_pot (c : Fin NV) (body : HS) (Inv : ISt → Prop) (μ : ISt → ℕ)
    (hstep : ∀ A, Inv A → A.v c < 0 → grPR K body A (fun A' t => Inv A' ∧ μ A' + t + 5 ≤ μ A)) :
    ∀ A, Inv A → grPR K (.loop c body) A (fun A' t => Inv A' ∧ ¬ A'.v c < 0 ∧ μ A' + t ≤ μ A + 5) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : A.v c < 0
    · obtain ⟨t1, A1, E1, p1, hμ⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, hc2, hμ2⟩ := ih (μ A1) (by omega) A1 rfl p1
      exact ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 hc E1 E2, p2, hc2, by omega⟩
    · exact ⟨5, A, IExec.loopF _ _ _ hc, h, hc, by omega⟩

end PR

inductive grChn (P : ℕ → ℤ) (top : ℕ) : ℤ → List ℕ → Prop
  | nil : grChn P top (-1) []
  | cons (e u : ℕ) (l : List ℕ) (he : e < top) (hu : P (2 * e) = u)
      (hl : grChn P top (P (2 * e + 1)) l) : grChn P top e (u :: l)

theorem grChn_mono {P P' : ℕ → ℤ} {top top' : ℕ} {e : ℤ} {l : List ℕ} (h : grChn P top e l)
    (hP : ∀ i < 2 * top, P' i = P i) (ht : top ≤ top') : grChn P' top' e l := by
  induction h with
  | nil => exact .nil
  | cons e u l he hu hl ih =>
    refine .cons e u l (by omega) (by rw [hP _ (by omega)]; exact hu) ?_
    rw [hP _ (by omega)]; exact ih

theorem grChn_nil_of {P : ℕ → ℤ} {top : ℕ} {e : ℤ} {l : List ℕ} (h : grChn P top e l) (he : e < 0) :
    l = [] := by
  cases h with
  | nil => rfl
  | cons e u l _ _ _ => omega

theorem grChn_ge {P : ℕ → ℤ} {top : ℕ} {e : ℤ} {l : List ℕ} (h : grChn P top e l) : -1 ≤ e := by
  cases h with
  | nil => omega
  | cons e u l _ _ _ => omega

theorem grChn_cons_of {P : ℕ → ℤ} {top : ℕ} {e : ℤ} {l : List ℕ} (h : grChn P top e l) (he : 0 ≤ e) :
    ∃ l', l = (P (2 * e.toNat)).toNat :: l' ∧ e.toNat < top ∧ 0 ≤ P (2 * e.toNat) ∧
      grChn P top (P (2 * e.toNat + 1)) l' := by
  cases h with
  | nil => omega
  | cons e u l he' hu hl =>
    refine ⟨l, ?_, by simpa using he', ?_, by simpa using hl⟩
    · simp [hu]
    · simp [hu]

theorem gr_sum_upd (S : Finset ℕ) (L : ℕ → List ℕ) (c : ℕ) (hc : c ∈ S) (l : List ℕ) :
    (∑ i ∈ S, (Function.update L c l i).length) + (L c).length = (∑ i ∈ S, (L i).length) + l.length := by
  have e : ∀ i, (Function.update L c l i).length = Function.update (fun i => (L i).length) c l.length i := by
    intro i
    by_cases h : i = c
    · subst h; simp
    · simp [h]
  simp_rw [e]
  rw [Finset.sum_update_of_mem hc, ← Finset.sum_sdiff (Finset.singleton_subset_iff.2 hc)]
  simp
  ring

def grPush (s1 s4 : Fin NA) (u c : Fin NV) : HS :=
  seqs [.add 12 15 c, .aget 6 s1 12, .add 7 2 2, .aset s4 7 u, .add 7 7 vONE, .aset s4 7 6,
        .aset s1 12 2, .add 2 2 vONE, .add 1 1 vONE]

def grMem (gm s1 s4 : Fin NA) : HS :=
  .seq (seqs [.add 12 13 8, .aget 10 gm 12, .aget 11 s1 10, .sub 11 11 vONE, .aset s1 10 11,
        .setc 7 0, .sub 7 7 11]) (.ite 7 (grPush s1 s4 10 11) .skip)

def grCover (gs gm s1 s4 : Fin NA) (vd : Fin NV) : HS :=
  seqs [.aset s1 12 16, .aget 13 gs 6, hfor 8 9 vd vONE (grMem gm s1 s4)]

def grInc (gs gm s1 s3 s4 : Fin NA) (vd : Fin NV) : HS :=
  seqs [.aget 6 s3 4, .add 12 vN 6, .aget 11 s1 12, .ite 11 .skip (grCover gs gm s1 s4 vd),
        .add 4 4 vONE, .sub 7 4 5]

def grSel (gs gm out s1 s2 s3 s4 : Fin NA) (vd : Fin NV) : HS :=
  seqs [.aset out 14 3, .add 14 14 vONE, .aget 4 s2 3, .add 12 3 vONE, .aget 5 s2 12, .sub 7 4 5,
        .loop 7 (grInc gs gm s1 s3 s4 vd)]

def grPop (gs gm out s1 s2 s3 s4 : Fin NA) (vd : Fin NV) : HS :=
  seqs [.add 13 7 7, .aget 3 s4 13, .add 13 13 vONE, .aget 11 s4 13, .aset s1 12 11,
        .sub 1 1 vONE, .aget 11 s1 3, .add 11 11 0, .ite 11 .skip (grSel gs gm out s1 s2 s3 s4 vd)]

def grMain (gs gm out s1 s2 s3 s4 : Fin NA) (vd : Fin NV) : HS :=
  seqs [.sub 12 15 0, .aget 7 s1 12, .ite 7 (.add 0 0 vONE) (grPop gs gm out s1 s2 s3 s4 vd)]

structure GrP where
  K : ℕ
  gs : Fin NA
  gm : Fin NA
  out : Fin NA
  s1 : Fin NA
  s2 : Fin NA
  s3 : Fin NA
  s4 : Fin NA
  vm : Fin NV
  vd : Fin NV
  A0 : ISt
  n : ℕ
  M : ℕ
  d : ℕ
  start : ℕ → ℕ
  mem : ℕ → ℕ
  S2 : ℕ → ℤ
  S3 : ℕ → ℤ

namespace GrP
variable (P : GrP)
def Gl (u : ℕ) : List ℕ := grGl P.start P.mem P.d P.M u
def U (C : Finset ℕ) (u : ℕ) : ℕ := grU P.start P.mem P.d P.M C u
def S (g : ℕ) : Finset ℕ := grS P.start P.mem P.d g
def R : ℕ := P.n + P.M * P.d
def fra : List (Fin NA) := [P.out, P.s1, P.s2, P.s3, P.s4]
end GrP

structure GrCtx (P : GrP) : Prop where
  nd : [P.gs, P.gm, P.out, P.s1, P.s2, P.s3, P.s4].Nodup
  hvm : 20 ≤ P.vm.val
  hvd : 20 ≤ P.vd.val
  hn : P.A0.v vN = P.n
  hM : P.A0.v P.vm = P.M
  hd : P.A0.v P.vd = P.d
  d1 : 1 ≤ P.d
  hone : P.A0.v vONE = 1
  hgs : ∀ g < P.M, P.A0.a P.gs g = P.start g ∧ P.start g + P.d ≤ P.M * P.d
  hgm : ∀ k < P.M * P.d, P.A0.a P.gm k = P.mem k ∧ P.mem k < P.n
  hdist : ∀ g < P.M, ∀ k1 < P.d, ∀ k2 < P.d, P.mem (P.start g + k1) = P.mem (P.start g + k2) → k1 = k2
  room : 100 + 32 * (4 * P.R + 8) + 64 ≤ P.K
  hS : ∀ c < P.n, ∃ s : ℕ, P.S2 c = s ∧ P.S2 (c + 1) = s + (P.Gl c).length ∧
    s + (P.Gl c).length ≤ P.M * P.d ∧ ∀ i < (P.Gl c).length, P.S3 (s + i) = ((P.Gl c).getD i 0 : ℤ)
  hdeg : ∑ u ∈ Finset.range P.n, (P.Gl u).length ≤ P.M * P.d

structure GrCore (P : GrP) (A : ISt) (C : Finset ℕ) (cnt : ℕ → ℕ) (cur : ℕ) (ex : ℕ → Prop)
    (top : ℕ) (L : ℕ → List ℕ) : Prop where
  fr : Fr (scratchV 20) P.fra P.A0 A
  md : A.v 17 = P.M * P.d
  oh : A.v 15 = P.n + P.M
  mo : A.v 16 = -1
  s2 : A.a P.s2 = P.S2
  s3 : A.a P.s3 = P.S3
  csub : C ⊆ Finset.range P.M
  cov : ∀ g < P.M, A.a P.s1 (P.n + g) = if g ∈ C then -1 else 0
  ct : ∀ u < P.n, A.a P.s1 u = cnt u
  ncur : A.v 0 = -(cur : ℤ)
  curM : cur ≤ P.M
  cle : ∀ u < P.n, cnt u ≤ cur
  tp : A.v 2 = top
  tpb : top ≤ P.R
  chn : ∀ c, 1 ≤ c → c ≤ P.M → grChn (A.a P.s4) top (A.a P.s1 (P.n + P.M + c)) (L c)
  lt : ∀ c, ∀ x ∈ L c, x < P.n
  bkt : ∀ u < P.n, 0 < cnt u → u ∈ L (cnt u) ∨ ex u
  lv : A.v 1 = ((∑ c ∈ Finset.Icc 1 P.M, (L c).length : ℕ) : ℤ)
  lvle : ∑ c ∈ Finset.Icc 1 P.M, (L c).length ≤ top

section Basic
variable {P : GrP}

theorem GrCtx.nes (h : GrCtx P) :
    P.gs ≠ P.gm ∧ P.gs ≠ P.out ∧ P.gs ≠ P.s1 ∧ P.gs ≠ P.s2 ∧ P.gs ≠ P.s3 ∧ P.gs ≠ P.s4 ∧
    P.gm ≠ P.out ∧ P.gm ≠ P.s1 ∧ P.gm ≠ P.s2 ∧ P.gm ≠ P.s3 ∧ P.gm ≠ P.s4 ∧
    P.out ≠ P.s1 ∧ P.out ≠ P.s2 ∧ P.out ≠ P.s3 ∧ P.out ≠ P.s4 ∧
    P.s1 ≠ P.s2 ∧ P.s1 ≠ P.s3 ∧ P.s1 ≠ P.s4 ∧ P.s2 ≠ P.s3 ∧ P.s2 ≠ P.s4 ∧ P.s3 ≠ P.s4 := by
  have := h.nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at this
  tauto

theorem GrCtx.win (h : GrCtx P) (i : ℕ) (hi : i ≤ 4 * P.R + 9) : IWin P.K (i : ℤ) := by
  have := h.room; unfold IWin; omega

theorem GrCtx.winz (h : GrCtx P) (i : ℤ) (h0 : 0 ≤ i) (hi : i ≤ 4 * P.R + 9) : IWin P.K i := by
  have := h.room; unfold IWin; omega

theorem GrCtx.abs (h : GrCtx P) (x : ℤ) (h1 : -(4 * (P.R : ℤ) + 9) ≤ x) (h2 : x ≤ 4 * P.R + 9) :
    |x| ≤ (P.K : ℤ) := by
  have := h.room; rw [abs_le]; constructor <;> omega

theorem GrCtx.MR (h : GrCtx P) : P.M ≤ P.M * P.d := Nat.le_mul_of_pos_right _ h.d1

theorem gr_fr_setv {vs : List (Fin NV)} {as : List (Fin NA)} {A0 B : ISt} (h : Fr vs as A0 B)
    (x : Fin NV) (hx : x ∈ vs) (w : ℤ) : Fr vs as A0 (B.setv x w) := by
  refine ⟨fun z hz => ?_, fun t ht => h.2.1 t ht, h.2.2⟩
  have : z ≠ x := fun e => hz (e ▸ hx)
  simp only [ISt.setv_v, if_neg this]; exact h.1 z hz

theorem gr_fr_seta {vs : List (Fin NV)} {as : List (Fin NA)} {A0 B : ISt} (h : Fr vs as A0 B)
    (t : Fin NA) (ht : t ∈ as) (i : ℕ) (w : ℤ) : Fr vs as A0 (B.seta t i w) := by
  refine ⟨fun z hz => h.1 z hz, fun t' ht' => ?_, h.2.2⟩
  have : t' ≠ t := fun e => ht' (e ▸ ht)
  funext l
  simp only [ISt.seta_a, this, false_and, if_false]; exact congrFun (h.2.1 t' ht') l

theorem gr_mem_frv (x : Fin NV) (hx : x.val < 20) : x ∈ scratchV 20 := by
  simp [scratchV, hx]

theorem GrCtx.fr_vN (_h : GrCtx P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v vN = P.n := by
  rw [hf.1 vN (by simp [scratchV, vN, NV])]; exact _h.hn

theorem GrCtx.fr_one (_h : GrCtx P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v vONE = 1 := by
  rw [hf.1 vONE (by simp [scratchV, vONE, NV])]; exact _h.hone

theorem GrCtx.fr_vd (h : GrCtx P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v P.vd = P.d := by
  rw [hf.1 P.vd (by simp [scratchV]; have := h.hvd; omega)]; exact h.hd

theorem GrCtx.fr_vm (h : GrCtx P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.v P.vm = P.M := by
  rw [hf.1 P.vm (by simp [scratchV]; have := h.hvm; omega)]; exact h.hM

theorem GrCtx.fr_gs (h : GrCtx P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.a P.gs = P.A0.a P.gs := by
  have := h.nes
  exact hf.2.1 P.gs (by simp [GrP.fra]; tauto)

theorem GrCtx.fr_gm (h : GrCtx P) {A : ISt} (hf : Fr (scratchV 20) P.fra P.A0 A) : A.a P.gm = P.A0.a P.gm := by
  have := h.nes
  exact hf.2.1 P.gm (by simp [GrP.fra]; tauto)

end Basic

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

@[simp] theorem gr_seta_ne (A : ISt) (t s : Fin NA) (k : ℕ) (w : ℤ) (h : s ≠ t) :
    (A.seta t k w).a s = A.a s := by
  funext l; simp [ISt.seta_a, h]

section
variable {P : GrP}

theorem gr_push_post (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex ex₂ : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (x : ℕ) (hx : x < P.n) (h1 : 1 ≤ cnt x)
    (htop : top + 1 ≤ P.R) (hex : ∀ y, ex y → y = x ∨ ex₂ y) (B : ISt)
    (hv : ∀ z : Fin NV, z ≠ 12 → z ≠ 6 → z ≠ 7 → z ≠ 2 → z ≠ 1 → B.v z = A.v z)
    (hv2 : B.v 2 = top + 1) (hv1 : B.v 1 = ((∑ c ∈ Finset.Icc 1 P.M, (L c).length : ℕ) : ℤ) + 1)
    (ha : ∀ t, t ≠ P.s1 → t ≠ P.s4 → B.a t = A.a t)
    (hs1 : ∀ i, B.a P.s1 i = if i = P.n + P.M + cnt x then (top : ℤ) else A.a P.s1 i)
    (hs4 : ∀ i, B.a P.s4 i = if i = 2 * top + 1 then A.a P.s1 (P.n + P.M + cnt x)
      else if i = 2 * top then (x : ℤ) else A.a P.s4 i)
    (he : B.e = A.e) :
    GrCore P B C cnt cur ex₂ (top + 1) (Function.update L (cnt x) (x :: L (cnt x))) ∧
      (∀ z : Fin NV, z ≠ 12 → z ≠ 6 → z ≠ 7 → z ≠ 2 → z ≠ 1 → B.v z = A.v z) ∧
      B.a P.out = A.a P.out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hcx : cnt x ≤ P.M := (co.cle x hx).trans co.curM
  have hcI : cnt x ∈ Finset.Icc 1 P.M := Finset.mem_Icc.2 ⟨h1, hcx⟩
  have hsum := gr_sum_upd (Finset.Icc 1 P.M) L (cnt x) hcI (x :: L (cnt x))
  simp only [List.length_cons] at hsum
  have hout : B.a P.out = A.a P.out := ha _ n12 n15
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, co.csub, ?_, ?_, ?_, co.curM, co.cle, ?_, htop, ?_, ?_, ?_, ?_, ?_⟩,
    hv, hout⟩
  · refine ⟨fun z hz => ?_, fun t ht => ?_, ?_⟩
    · have : z ∉ ([12, 6, 7, 2, 1] : List (Fin NV)) := by
        intro hm; apply hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [scratchV, NV]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      rw [hv z this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2]; exact co.fr.1 z hz
    · simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      rw [ha t ht.2.1 ht.2.2.2.2]; exact co.fr.2.1 t (by simp [GrP.fra]; tauto)
    · rw [he]; exact co.fr.2.2
  · rw [hv 17 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.md
  · rw [hv 15 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.oh
  · rw [hv 16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.mo
  · rw [ha _ n16.symm n20]; exact co.s2
  · rw [ha _ n17.symm n21]; exact co.s3
  · intro g hg; rw [hs1, if_neg (by omega)]; exact co.cov g hg
  · intro u hu; rw [hs1, if_neg (by omega)]; exact co.ct u hu
  · rw [hv 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.ncur
  · rw [hv2]; push_cast; ring
  · intro c hc1 hc2
    have hmono : ∀ i < 2 * top, B.a P.s4 i = A.a P.s4 i := by
      intro i hi; rw [hs4, if_neg (by omega), if_neg (by omega)]
    by_cases e : c = cnt x
    · subst e
      rw [hs1, if_pos rfl, Function.update_self]
      refine .cons top x _ (by omega) (by rw [hs4, if_neg (by omega), if_pos rfl]) ?_
      rw [hs4, if_pos rfl]
      exact grChn_mono (co.chn _ hc1 hc2) hmono (by omega)
    · rw [hs1, if_neg (by omega), Function.update_of_ne e]
      exact grChn_mono (co.chn c hc1 hc2) hmono (by omega)
  · intro c y hy
    by_cases e : c = cnt x
    · subst e; rw [Function.update_self] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact co.lt _ y hy
    · rw [Function.update_of_ne e] at hy; exact co.lt c y hy
  · intro y hy hpos
    rcases co.bkt y hy hpos with hm | hm
    · left
      by_cases e : cnt y = cnt x
      · rw [e, Function.update_self]; exact List.mem_cons_of_mem _ (e ▸ hm)
      · rw [Function.update_of_ne e]; exact hm
    · rcases hex y hm with rfl | h2
      · left; rw [Function.update_self]; exact List.mem_cons_self
      · right; exact h2
  · have e : (∑ i ∈ Finset.Icc 1 P.M, (Function.update L (cnt x) (x :: L (cnt x)) i).length) =
        (∑ c ∈ Finset.Icc 1 P.M, (L c).length) + 1 := by omega
    rw [hv1, e]; push_cast; ring
  · have := co.lvle; omega

theorem gr_push (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex ex₂ : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (u c : Fin NV)
    (hu12 : u ≠ 12) (hu6 : u ≠ 6) (hu7 : u ≠ 7)
    (x : ℕ) (hx : x < P.n) (hAu : A.v u = x) (hAc : A.v c = cnt x) (h1 : 1 ≤ cnt x)
    (htop : top + 1 ≤ P.R) (hex : ∀ y, ex y → y = x ∨ ex₂ y) :
    IRuns P.K (grPush P.s1 P.s4 u c) A 125
      (fun B => GrCore P B C cnt cur ex₂ (top + 1) (Function.update L (cnt x) (x :: L (cnt x))) ∧
        (∀ z : Fin NV, z ≠ 12 → z ≠ 6 → z ≠ 7 → z ≠ 2 → z ≠ 1 → B.v z = A.v z) ∧
        B.a P.out = A.a P.out) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hone := hc.fr_one co.fr
  have hcx : cnt x ≤ P.M := (co.cle x hx).trans co.curM
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hlv := co.lvle
  refine (wp_ok _ _ A ?_).mono ?_ (fun B h => h)
  swap
  · simp only [grPush, seqs, wcost, cC_0]
    have := cA_le P.s1; have := cA_le P.s4; omega
  simp only [grPush, seqs, wp]
  have hone' : A.v 48 = 1 := hone
  have e1 : ((P.n : ℤ) + P.M + (cnt x : ℤ)).toNat = P.n + P.M + cnt x := by omega
  have e2 : ((top : ℤ) + top).toNat = 2 * top := by omega
  have e3 : ((top : ℤ) + top + 1).toNat = 2 * top + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    gr_push_post hc co x hx h1 htop hex _ (fun z h12 h6 h7 h2 h1 => ?_) ?_ ?_ (fun t h1 h4 => ?_)
    (fun i => ?_) (fun i => ?_) ?_⟩ <;>
  simp only [ISt.setv_v, ISt.seta_v, ISt.setv_a, co.oh, hAc, co.tp, co.lv, hone',
    hu12, hu6, hu7, if_true, if_false, vONE, Fin.reduceEq, e1, e2, e3, hAu]
  all_goals first
    | exact hc.abs _ (by omega) (by omega)
    | exact hc.winz _ (by omega) (by omega)
    | (simp [n18, n18.symm]; done)
    | (simp [*]; done)

theorem gr_core_drop {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ} {x : ℕ}
    (co : GrCore P A C cnt cur (fun y => ex y ∨ y = x) top L) (h0 : cnt x = 0) :
    GrCore P A C cnt cur ex top L :=
  { co with
    bkt := fun y hy hpos => by
      rcases co.bkt y hy hpos with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · subst h; omega }

theorem gr_core_dec (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (x : ℕ) (hx : x < P.n) (B : ISt)
    (hv : ∀ z : Fin NV, z ≠ 12 → z ≠ 10 → z ≠ 11 → z ≠ 7 → B.v z = A.v z)
    (ha : ∀ t, t ≠ P.s1 → B.a t = A.a t)
    (hs1 : ∀ i, B.a P.s1 i = if i = x then ((cnt x - 1 : ℕ) : ℤ) else A.a P.s1 i)
    (he : B.e = A.e) :
    GrCore P B C (Function.update cnt x (cnt x - 1)) cur (fun y => ex y ∨ y = x) top L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have h0 : ∀ z : Fin NV, (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 15 ∨ z = 16 ∨ z = 17) → B.v z = A.v z := by
    intro z hz; apply hv <;> rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hs4 : B.a P.s4 = A.a P.s4 := ha _ n18.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, co.csub, ?_, ?_, ?_, co.curM, ?_, ?_, co.tpb, ?_, co.lt, ?_, ?_,
    co.lvle⟩
  · refine ⟨fun z hz => ?_, fun t ht => ?_, ?_⟩
    · have : z ∉ ([12, 10, 11, 7] : List (Fin NV)) := by
        intro hm; apply hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> simp [scratchV, NV]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      rw [hv z this.1 this.2.1 this.2.2.1 this.2.2.2]; exact co.fr.1 z hz
    · simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      rw [ha t ht.2.1]; exact co.fr.2.1 t (by simp [GrP.fra]; tauto)
    · rw [he]; exact co.fr.2.2
  · rw [h0 17 (by decide)]; exact co.md
  · rw [h0 15 (by decide)]; exact co.oh
  · rw [h0 16 (by decide)]; exact co.mo
  · rw [ha _ n16.symm]; exact co.s2
  · rw [ha _ n17.symm]; exact co.s3
  · intro g hg; rw [hs1, if_neg (by omega)]; exact co.cov g hg
  · intro u hu; rw [hs1]
    by_cases e : u = x
    · subst e; rw [if_pos rfl, Function.update_self]
    · rw [if_neg e, Function.update_of_ne e]; exact co.ct u hu
  · rw [h0 0 (by decide)]; exact co.ncur
  · intro u hu
    by_cases e : u = x
    · subst e; rw [Function.update_self]; have := co.cle u hu; omega
    · rw [Function.update_of_ne e]; exact co.cle u hu
  · rw [h0 2 (by decide)]; exact co.tp
  · intro c hc1 hc2; rw [hs4, hs1, if_neg (by omega)]; exact co.chn c hc1 hc2
  · intro y hy hpos
    by_cases e : y = x
    · right; right; exact e
    · rw [Function.update_of_ne e] at hpos ⊢
      rcases co.bkt y hy hpos with h | h
      · left; exact h
      · right; left; exact h
  · rw [h0 1 (by decide)]; exact co.lv

theorem gr_mem_step (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (g k : ℕ) (hg : g < P.M) (hk : k < P.d)
    (h13 : A.v 13 = P.start g) (h8 : A.v 8 = k) (hpos : 1 ≤ cnt (P.mem (P.start g + k)))
    (htop : top + 1 ≤ P.R) :
    IRuns P.K (grMem P.gm P.s1 P.s4) A 225
      (fun B => ∃ top' L', top' ≤ top + 1 ∧
        (∑ c ∈ Finset.Icc 1 P.M, (L' c).length) + top = (∑ c ∈ Finset.Icc 1 P.M, (L c).length) + top' ∧
        GrCore P B C (Function.update cnt (P.mem (P.start g + k)) (cnt (P.mem (P.start g + k)) - 1))
          cur ex top' L' ∧
        (∀ z : Fin NV, z ≠ 12 → z ≠ 10 → z ≠ 11 → z ≠ 7 → z ≠ 6 → z ≠ 2 → z ≠ 1 → B.v z = A.v z) ∧
        B.a P.out = A.a P.out) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  set x := P.mem (P.start g + k) with hxdef
  have hidx : P.start g + k < P.M * P.d := by have := (hc.hgs g hg).2; omega
  have hxn : x < P.n := (hc.hgm _ hidx).2
  have hgmx : A.a P.gm (P.start g + k) = x := by rw [hc.fr_gm co.fr]; exact (hc.hgm _ hidx).1
  have hone : A.v vONE = 1 := hc.fr_one co.fr
  have hone' : A.v 48 = 1 := hone
  have hcx : cnt x ≤ P.M := (co.cle x hxn).trans co.curM
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have e1 : ((P.start g : ℤ) + (k : ℤ)).toNat = P.start g + k := by omega
  have hs1x : A.a P.s1 x = cnt x := co.ct x hxn
  have ec : ((cnt x - 1 : ℕ) : ℤ) = (cnt x : ℤ) - 1 := by omega
  let Q1 : ISt → Prop := fun B =>
    GrCore P B C (Function.update cnt x (cnt x - 1)) cur (fun y => ex y ∨ y = x) top L ∧
      B.v 7 = -((cnt x - 1 : ℕ) : ℤ) ∧ B.v 10 = x ∧ B.v 11 = ((cnt x - 1 : ℕ) : ℤ) ∧
      (∀ z : Fin NV, z ≠ 12 → z ≠ 10 → z ≠ 11 → z ≠ 7 → B.v z = A.v z) ∧ B.a P.out = A.a P.out
  have hpre : wp P.K (seqs [.add 12 13 8, .aget 10 P.gm 12, .aget 11 P.s1 10, .sub 11 11 vONE,
      .aset P.s1 10 11, .setc 7 0, .sub 7 7 11]) Q1 A := by
    simp only [seqs, wp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try simp only [ISt.setv_v, ISt.seta_v, ISt.setv_a, h13, h8, hone', if_true, if_false, vONE,
        Fin.reduceEq, e1, hgmx, Int.toNat_natCast, hs1x]
    · exact hc.abs _ (by omega) (by omega)
    · exact hc.winz _ (by omega) (by omega)
    · exact hc.winz _ (by omega) (by omega)
    · exact hc.abs _ (by omega) (by omega)
    · exact hc.winz _ (by omega) (by omega)
    · exact hc.abs _ (by omega) (by omega)
    · exact hc.abs _ (by omega) (by omega)
    refine ⟨gr_core_dec hc co x hxn _ (fun z h12 h10 h11 h7 => ?_) (fun t ht => ?_) (fun i => ?_) ?_,
      ?_, ?_, ?_, fun z h12 h10 h11 h7 => ?_, ?_⟩
    · simp [h12, h10, h11, h7]
    · simp [ht]
    · simp only [ISt.setv_a, ISt.seta_a, true_and, ec]
      try (split_ifs <;> rfl)
    · simp
    · simp [ec]
    · simp
    · simp [ec]
    · simp [h12, h10, h11, h7]
    · simp [n12]
  refine (IRuns.seq (c2 := 130) (wp_ok _ Q1 A hpre) (fun B hB => ?_)).mono ?_ (fun B h => h)
  · obtain ⟨co1, hb7, hb10, hb11, hbv, hbo⟩ := hB
    refine (IRuns.ite (ca := 125) (cb := 0) (fun h7 => ?_) (fun h7 => ?_)).mono (by omega) (fun B h => h)
    · have hp : 1 ≤ Function.update cnt x (cnt x - 1) x := by
        rw [Function.update_self]; rw [hb7] at h7; omega
      refine (gr_push (ex₂ := ex) hc co1 10 11 (by decide) (by decide) (by decide) x hxn hb10
        (by rw [hb11, Function.update_self]) hp htop (fun y hy => ?_)).mono (le_refl _) (fun B' h' => ?_)
      · rcases hy with h | h
        · right; exact h
        · left; exact h
      · obtain ⟨c', fv, fo⟩ := h'
        have hI : Function.update cnt x (cnt x - 1) x ∈ Finset.Icc 1 P.M :=
          Finset.mem_Icc.2 ⟨hp, (co1.cle x hxn).trans co1.curM⟩
        have hsum := gr_sum_upd _ L _ hI (x :: L (Function.update cnt x (cnt x - 1) x))
        simp only [List.length_cons] at hsum
        refine ⟨top + 1, _, le_refl _, by omega, c', fun z h12 h10 h11 h7 h6 h2 h1 => ?_,
          by rw [fo, hbo]⟩
        rw [fv z h12 h6 h7 h2 h1, hbv z h12 h10 h11 h7]
    · refine (IRuns.skip B).mono (by omega) (fun B' e => ?_)
      subst e
      have h0 : Function.update cnt x (cnt x - 1) x = 0 := by
        rw [Function.update_self]; rw [hb7] at h7; omega
      exact ⟨top, L, by omega, rfl, gr_core_drop co1 h0, fun z h12 h10 h11 h7 _ _ _ => hbv z h12 h10 h11 h7, hbo⟩
  · simp only [seqs, wcost, cC_0]
    have := cA_le P.s1; have := cA_le P.gm; omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {P : GrP}

theorem GrCtx.vd_ne (hc : GrCtx P) (x : Fin NV) (hx : x.val < 20) : P.vd ≠ x := by
  intro e; have := hc.hvd; rw [e] at this; omega

theorem GrCtx.vm_ne (hc : GrCtx P) (x : Fin NV) (hx : x.val < 20) : P.vm ≠ x := by
  intro e; have := hc.hvm; rw [e] at this; omega

theorem gr_core_frame (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (B : ISt)
    (hv : ∀ z : Fin NV, (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ 20 ≤ z.val) → B.v z = A.v z)
    (ha : ∀ t, t ≠ P.out → B.a t = A.a t) (he : B.e = A.e) : GrCore P B C cnt cur ex top L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hs1 : B.a P.s1 = A.a P.s1 := ha _ n12.symm
  have hs4 : B.a P.s4 = A.a P.s4 := ha _ n15.symm
  refine ⟨⟨fun z hz => ?_, fun t ht => ?_, by rw [he]; exact co.fr.2.2⟩, ?_, ?_, ?_, ?_, ?_, co.csub,
    ?_, ?_, ?_, co.curM, co.cle, ?_, co.tpb, ?_, co.lt, co.bkt, ?_, co.lvle⟩
  · rw [hv z (by right; right; right; right; right; right; simp [scratchV] at hz; omega)]
    exact co.fr.1 z hz
  · simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rw [ha t ht.1]; exact co.fr.2.1 t (by simp [GrP.fra]; tauto)
  · rw [hv 17 (by simp)]; exact co.md
  · rw [hv 15 (by simp)]; exact co.oh
  · rw [hv 16 (by simp)]; exact co.mo
  · rw [ha _ n13.symm]; exact co.s2
  · rw [ha _ n14.symm]; exact co.s3
  · intro g hg; rw [hs1]; exact co.cov g hg
  · intro u hu; rw [hs1]; exact co.ct u hu
  · rw [hv 0 (by simp)]; exact co.ncur
  · rw [hv 2 (by simp)]; exact co.tp
  · intro c hc1 hc2; rw [hs1, hs4]; exact co.chn c hc1 hc2
  · rw [hv 1 (by simp)]; exact co.lv

theorem gr_core_setv (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (x : Fin NV) (hx : 3 ≤ x.val ∧ x.val ≤ 14) (w : ℤ) :
    GrCore P (A.setv x w) C cnt cur ex top L := by
  refine gr_core_frame hc co _ (fun z hz => ?_) (fun t _ => rfl) rfl
  have : z ≠ x := by
    rintro rfl
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | h <;> first | omega | (simp [NV] at hx)
  simp [this]

theorem gr_core_cov (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (g : ℕ) (hg : g < P.M) (B : ISt)
    (hv : ∀ z : Fin NV, z ≠ 13 → B.v z = A.v z)
    (ha : ∀ t, t ≠ P.s1 → B.a t = A.a t)
    (hs1 : ∀ i, B.a P.s1 i = if i = P.n + g then -1 else A.a P.s1 i)
    (he : B.e = A.e) : GrCore P B (insert g C) cnt cur ex top L := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hs4 : B.a P.s4 = A.a P.s4 := ha _ n18.symm
  refine ⟨⟨fun z hz => ?_, fun t ht => ?_, by rw [he]; exact co.fr.2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, co.curM, co.cle, ?_, co.tpb, ?_, co.lt, co.bkt, ?_, co.lvle⟩
  · rw [hv z (by rintro rfl; simp [scratchV, NV] at hz)]; exact co.fr.1 z hz
  · simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rw [ha t ht.2.1]; exact co.fr.2.1 t (by simp [GrP.fra]; tauto)
  · rw [hv 17 (by decide)]; exact co.md
  · rw [hv 15 (by decide)]; exact co.oh
  · rw [hv 16 (by decide)]; exact co.mo
  · rw [ha _ n16.symm]; exact co.s2
  · rw [ha _ n17.symm]; exact co.s3
  · intro x hx; rcases Finset.mem_insert.1 hx with rfl | h
    · simpa using hg
    · exact co.csub h
  · intro g' hg'
    rw [hs1]
    by_cases e : g' = g
    · subst e; simp
    · rw [if_neg (by omega), co.cov g' hg']; simp [e]
  · intro u hu; rw [hs1, if_neg (by omega)]; exact co.ct u hu
  · rw [hv 0 (by decide)]; exact co.ncur
  · rw [hv 2 (by decide)]; exact co.tp
  · intro c hc1 hc2; rw [hs1, hs4, if_neg (by omega)]; exact co.chn c hc1 hc2
  · rw [hv 1 (by decide)]; exact co.lv

def grCovTmp : List (Fin NV) := [12, 13, 10, 11, 7, 6, 2, 1, 8, 9]

theorem gr_cover (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (hcnt : ∀ u < P.n, cnt u = P.U C u)
    (g : ℕ) (hg : g < P.M) (hgC : g ∉ C) (h6 : A.v 6 = g) (h12 : A.v 12 = P.n + g)
    (htop : top + P.d ≤ P.R) :
    IRuns P.K (grCover P.gs P.gm P.s1 P.s4 P.vd) A (232 * P.d + 70)
      (fun B => ∃ cnt' top' L', GrCore P B (insert g C) cnt' cur ex top' L' ∧
        (∀ u < P.n, cnt' u = P.U (insert g C) u) ∧ top' ≤ top + P.d ∧
        (∑ c ∈ Finset.Icc 1 P.M, (L' c).length) + top = (∑ c ∈ Finset.Icc 1 P.M, (L c).length) + top' ∧
        (∀ z : Fin NV, z ∉ grCovTmp → B.v z = A.v z) ∧ B.a P.out = A.a P.out) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hone : A.v vONE = 1 := hc.fr_one co.fr
  have hsg : A.a P.gs g = P.start g := by rw [hc.fr_gs co.fr]; exact (hc.hgs g hg).1
  let Inv : ℕ → ISt → Prop := fun k B => ∃ cnt' top' L', GrCore P B (insert g C) cnt' cur ex top' L' ∧
    (∀ u < P.n, cnt' u = P.U (insert g C) u + grR P.start P.mem P.d g k u) ∧ top' ≤ top + k ∧
    (∑ c ∈ Finset.Icc 1 P.M, (L' c).length) + top = (∑ c ∈ Finset.Icc 1 P.M, (L c).length) + top' ∧
    B.v 13 = P.start g ∧ (∀ z : Fin NV, z ∉ grCovTmp → B.v z = A.v z) ∧ B.a P.out = A.a P.out
  unfold grCover
  refine IRuns.mono (c := 30 + (30 + (P.d * (225 + 7) + 10 + 0))) ?_ (le_of_eq (by ring)) (fun B h => h)
  refine IRuns.seqs_cons (c1 := 30) (c2 := 30 + (P.d * (225 + 7) + 10 + 0))
    (P1 := (· = A.seta P.s1 (P.n + g) (-1)))
    ((IRuns.aset P.s1 12 16 A (by rw [h12]; exact hc.winz _ (by omega) (by omega))).mono (le_refl _)
      (fun B e => by rw [e, h12, co.mo]; norm_cast)) ?_
  intro A1 e1; subst e1
  refine IRuns.seqs_cons (c1 := 30) (c2 := P.d * (225 + 7) + 10 + 0) (P1 := Inv 0)
    ((IRuns.aget 13 P.gs 6 _ (by simp only [ISt.seta_v, h6]; exact hc.winz _ (by omega) (by omega))).mono
      (le_refl _) (fun B e => ?_)) ?_
  · subst e
    have co1 := gr_core_cov hc co g hg (A.seta P.s1 (P.n + g) (-1)) (fun z _ => by simp)
      (fun t ht => by simp [ht]) (fun i => by simp [ISt.seta_a]) rfl
    refine ⟨cnt, top, L, gr_core_setv hc co1 13 (by decide) _, fun u hu => ?_, by omega, rfl, ?_,
      fun z hz => ?_, ?_⟩
    · rw [hcnt u hu, gr_R_zero _ _ _ _ _ (hc.hdist g hg)]
      exact gr_U_insert _ _ _ _ C g u hg hgC
    · simp [h6, hsg, n3]
    · have : z ≠ 13 := by rintro rfl; simp [grCovTmp] at hz
      simp [this]
    · simp [n12]
  intro A2 h2
  refine IRuns.seqs_cons (c1 := P.d * (225 + 7) + 10) (c2 := 0) (P1 := Inv P.d) ?_
    (fun B hB => (IRuns.seqs_nil B).mono (le_refl _) (fun B' e => ?_))
  swap
  · subst e
    obtain ⟨cnt', top', L', co', hcn, ht, hsm, _, hv, ho⟩ := hB
    refine ⟨cnt', top', L', co', fun u hu => ?_, ht, hsm, hv, ho⟩
    rw [hcn u hu, gr_R_end]; rfl
  obtain ⟨cnt0, top0, L0, co0, _, _, _, _, _, _⟩ := id h2
  refine ifor_runs_le 8 9 P.vd vONE (by decide) (hc.vd_ne 8 (by decide)) (hc.vd_ne 9 (by decide))
    (grMem P.gm P.s1 P.s4) P.d 225 Inv A2 (hc.fr_vd co0.fr) (hc.fr_one co0.fr) (by decide) (by decide)
    (by have := hc.room; unfold GrP.R at this; omega) ?_ h2 ?_
  · intro k B w hB
    obtain ⟨cnt', top', L', co', hcn, ht, hsm, h13, hv, ho⟩ := hB
    refine ⟨⟨cnt', top', L', gr_core_setv hc co' 8 (by decide) w, hcn, ht, hsm, by simp [h13],
      fun z hz => ?_, by simp [ho]⟩, ⟨cnt', top', L', gr_core_setv hc co' 9 (by decide) w, hcn, ht,
      hsm, by simp [h13], fun z hz => ?_, by simp [ho]⟩⟩
    · have : z ≠ 8 := by rintro rfl; simp [grCovTmp] at hz
      simp [this, hv z hz]
    · have : z ≠ 9 := by rintro rfl; simp [grCovTmp] at hz
      simp [this, hv z hz]
  · intro k hk B hB hi hc' ho
    obtain ⟨cnt', top', L', co', hcn, ht, hsm, h13, hv, hou⟩ := hB
    have hidx : P.start g + k < P.M * P.d := by have := (hc.hgs g hg).2; omega
    set x := P.mem (P.start g + k) with hx
    have hxn : x < P.n := (hc.hgm _ hidx).2
    have hR1 := gr_R_step P.start P.mem P.d g k x hk
    rw [if_pos hx.symm] at hR1
    have hpos : 1 ≤ cnt' x := by rw [hcn x hxn]; omega
    refine (gr_mem_step hc co' g k hg hk h13 hi hpos (by omega)).mono (le_refl _) (fun B' h' => ?_)
    obtain ⟨top'', L'', ht', hsm', co'', hv', ho'⟩ := h'
    refine ⟨⟨_, top'', L'', co'', fun u hu => ?_, by omega, by omega, ?_, fun z hz => ?_, by rw [ho', hou]⟩,
      ?_, ?_, ?_⟩
    · by_cases e : u = x
      · subst e; rw [Function.update_self, hcn _ hu]; omega
      · rw [Function.update_of_ne e, hcn u hu, gr_R_step P.start P.mem P.d g k u hk,
          if_neg (fun h => e (hx ▸ h.symm))]; rfl
    · rw [hv' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h13
    · simp only [grCovTmp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      rw [hv' z hz.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2.1
        hz.2.2.2.2.2.2.2.1]
      exact hv z (by simp [grCovTmp]; tauto)
    · rw [hv' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hi
    · rw [hv' 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hc'
    · rw [hv' vONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ho

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

namespace GrP
variable (P : GrP)

def Cc (B : ISt) : ℕ := ((Finset.range P.M).filter (fun g => B.a P.s1 (P.n + g) ≠ 0)).card

def Dx (x : ℕ) (B : ISt) : ℕ :=
  ∑ u ∈ Finset.range P.n, if 0 < B.a P.s1 u ∧ u ≠ x then (P.Gl u).length else 0

def Phi (x : ℕ) (B : ISt) : ℕ :=
  200 * (-B.v 0).toNat + 400 * (B.v 1).toNat + 1000 * P.d * (P.M - P.Cc B) + 600 * P.Dx x B
end GrP

section
variable {P : GrP}

theorem gr_Cc_eq {B : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ} {ex : ℕ → Prop} {top : ℕ}
    {L : ℕ → List ℕ} (co : GrCore P B C cnt cur ex top L) : P.Cc B = C.card := by
  unfold GrP.Cc
  congr 1
  ext g
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hg, h⟩
    rw [co.cov g hg] at h
    by_contra hC; rw [if_neg hC] at h; exact h rfl
  · intro hC
    have hg : g < P.M := by simpa using co.csub hC
    refine ⟨hg, ?_⟩
    rw [co.cov g hg, if_pos hC]; norm_num

theorem gr_Dx_mono (x : ℕ) (B B' : ISt) (h : ∀ u < P.n, 0 < B'.a P.s1 u → 0 < B.a P.s1 u) :
    P.Dx x B' ≤ P.Dx x B := by
  unfold GrP.Dx
  apply Finset.sum_le_sum
  intro u hu
  rw [Finset.mem_range] at hu
  by_cases h1 : 0 < B'.a P.s1 u ∧ u ≠ x
  · rw [if_pos h1, if_pos ⟨h u hu h1.1, h1.2⟩]
  · rw [if_neg h1]; exact Nat.zero_le _

theorem gr_Dx_split (x : ℕ) (hx : x < P.n) (B : ISt) :
    P.Dx P.n B = P.Dx x B + if 0 < B.a P.s1 x then (P.Gl x).length else 0 := by
  unfold GrP.Dx
  have hxm : x ∈ Finset.range P.n := Finset.mem_range.2 hx
  rw [← Finset.add_sum_erase _ _ hxm, ← Finset.add_sum_erase _ _ hxm]
  have e : ∑ u ∈ (Finset.range P.n).erase x, (if 0 < B.a P.s1 u ∧ u ≠ P.n then (P.Gl u).length else 0) =
      ∑ u ∈ (Finset.range P.n).erase x, (if 0 < B.a P.s1 u ∧ u ≠ x then (P.Gl u).length else 0) := by
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Finset.mem_erase, Finset.mem_range] at hu
    have h1 : u ≠ P.n := by omega
    simp only [h1, hu.1, ne_eq, not_false_eq_true, and_true]
  rw [e]
  simp only [ne_eq, not_true_eq_false, and_false, if_false, Nat.zero_add]
  have h2 : x ≠ P.n := by omega
  simp only [h2, not_false_eq_true, and_true]
  ring

theorem gr_Dx_le (hc : GrCtx P) (x : ℕ) (B : ISt) : P.Dx x B ≤ P.M * P.d := by
  refine le_trans ?_ hc.hdeg
  unfold GrP.Dx
  apply Finset.sum_le_sum
  intro u _
  split_ifs <;> omega

theorem gr_Phi_frame (x : ℕ) (B B' : ISt) (h0 : B'.v 0 = B.v 0) (h1 : B'.v 1 = B.v 1)
    (hs : B'.a P.s1 = B.a P.s1) : P.Phi x B' = P.Phi x B := by
  unfold GrP.Phi GrP.Cc GrP.Dx; rw [h0, h1, hs]

def grIncTmp : List (Fin NV) := [12, 13, 10, 11, 7, 6, 2, 1, 8, 9, 4]

def GrInc (P : GrP) (v s cur : ℕ) (C0 : Finset ℕ) (As B : ISt) : Prop :=
  ∃ (i : ℕ) (C : Finset ℕ) (cnt : ℕ → ℕ) (top : ℕ) (L : ℕ → List ℕ),
    GrCore P B C cnt cur (fun y => y = v) top L ∧ (∀ u < P.n, cnt u = P.U C u) ∧
    i ≤ (P.Gl v).length ∧ B.v 4 = ((s + i : ℕ) : ℤ) ∧ B.v 7 = (i : ℤ) - (P.Gl v).length ∧
    (∀ g, g ∈ C ↔ g ∈ C0 ∨ g ∈ (P.Gl v).take i) ∧ top ≤ P.n + P.d * C.card ∧
    (∀ z : Fin NV, z ∉ grIncTmp → B.v z = As.v z) ∧ B.a P.out = As.a P.out

theorem gr_cov_sub : ∀ z : Fin NV, z ∈ grCovTmp → z ∈ grIncTmp := by decide

theorem gr_take_succ (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]; rfl

theorem gr_inc_step (hc : GrCtx P) (v s cur : ℕ) (C0 : Finset ℕ) (As : ISt) (hv : v < P.n)
    (hs : ∀ i < (P.Gl v).length, P.S3 (s + i) = ((P.Gl v).getD i 0 : ℤ))
    (hsl : s + (P.Gl v).length ≤ P.M * P.d)
    (h5 : As.v 5 = ((s + (P.Gl v).length : ℕ) : ℤ)) (B : ISt) (hB : GrInc P v s cur C0 As B)
    (hneg : B.v 7 < 0) :
    grPR P.K (grInc P.gs P.gm P.s1 P.s3 P.s4 P.vd) B (fun B' t => GrInc P v s cur C0 As B' ∧
      P.Phi v B' + 200 * (-B'.v 7).toNat + t + 5 ≤ P.Phi v B + 200 * (-B.v 7).toNat) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hc.nes
  obtain ⟨i, C, cnt, top, L, co, hcnt, hi, h4, h7, hC, htop, hfr, hout⟩ := hB
  have hil : i < (P.Gl v).length := by rw [h7] at hneg; omega
  set g := (P.Gl v).getD i 0 with hgdef
  have hgm : g ∈ P.Gl v := by rw [hgdef, List.getD_eq_getElem _ _ hil]; exact List.getElem_mem hil
  have hgM : g < P.M := ((gr_mem_Gl _ _ _ _ v g).1 hgm).1
  have hvg : v ∈ P.S g := ((gr_mem_Gl _ _ _ _ v g).1 hgm).2
  have hs3 : B.a P.s3 (s + i) = g := by rw [co.s3]; exact hs i hil
  have hB5 : B.v 5 = ((s + (P.Gl v).length : ℕ) : ℤ) := by rw [hfr 5 (by decide)]; exact h5
  have hvN : B.v vN = P.n := hc.fr_vN co.fr
  have hvN' : B.v 40 = P.n := hvN
  have hone : B.v vONE = 1 := hc.fr_one co.fr
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hCM : C.card ≤ P.M := by simpa using Finset.card_le_card co.csub
  unfold grInc

  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 6 P.s3 4 B (by rw [h4]; exact hc.win _ (by omega)))
    (fun B1 t1 e1 ht1 => ?_))
  subst e1
  set B1 := B.setv 6 (B.a P.s3 (B.v 4).toNat) with hB1
  have b16 : B1.v 6 = g := by
    rw [hB1, ISt.setv_v, if_pos rfl, h4, Int.toNat_natCast, hs3]
  have co1 := gr_core_setv hc co 6 (by decide) (B.a P.s3 (B.v 4).toNat)

  refine grPR_seqs_cons (grPR_of_runs (IRuns.add 12 vN 6 B1 (by
      rw [b16, show B1.v vN = P.n by simp [hB1, vN, hvN']]; exact hc.abs _ (by omega) (by omega)))
    (fun B2 t2 e2 ht2 => ?_))
  subst e2
  set B2 := B1.setv 12 (B1.v vN + B1.v 6) with hB2
  have b212 : B2.v 12 = ((P.n + g : ℕ) : ℤ) := by
    simp only [hB2, ISt.setv_v, if_pos rfl, b16, show B1.v vN = P.n by simp [hB1, vN, hvN']]; push_cast; ring
  have co2 := gr_core_setv hc co1 12 (by decide) (B1.v vN + B1.v 6)

  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 11 P.s1 12 B2 (by
      rw [b212]; exact hc.win _ (by omega))) (fun B3 t3 e3 ht3 => ?_))
  subst e3
  set B3 := B2.setv 11 (B2.a P.s1 (B2.v 12).toNat) with hB3
  have b311 : B3.v 11 = if g ∈ C then -1 else 0 := by
    simp only [hB3, ISt.setv_v, if_pos rfl, b212, Int.toNat_natCast]
    rw [show B2.a P.s1 = B.a P.s1 by simp [hB2, hB1]]; exact co.cov g hgM
  have co3 := gr_core_setv hc co2 11 (by decide) (B2.a P.s1 (B2.v 12).toNat)
  have b34 : B3.v 4 = B.v 4 := by simp [hB3, hB2, hB1]
  have b35 : B3.v 5 = B.v 5 := by simp [hB3, hB2, hB1]
  have b3fr : ∀ z : Fin NV, z ≠ 6 → z ≠ 12 → z ≠ 11 → B3.v z = B.v z := by
    intro z a b c; simp [hB3, hB2, hB1, a, b, c]
  have b3s1 : B3.a P.s1 = B.a P.s1 := by simp [hB3, hB2, hB1]
  have b3out : B3.a P.out = B.a P.out := by simp [hB3, hB2, hB1]
  have b30 : B3.v 0 = B.v 0 := b3fr 0 (by decide) (by decide) (by decide)
  have b31 : B3.v 1 = B.v 1 := b3fr 1 (by decide) (by decide) (by decide)
  have hPhi3 : P.Phi v B3 = P.Phi v B := gr_Phi_frame v B B3 b30 b31 b3s1

  have tail : ∀ (B4 : ISt) (C' : Finset ℕ) (cnt' : ℕ → ℕ) (top' : ℕ) (L' : ℕ → List ℕ),
      GrCore P B4 C' cnt' cur (fun y => y = v) top' L' → (∀ u < P.n, cnt' u = P.U C' u) →
      (∀ g', g' ∈ C' ↔ g' ∈ C0 ∨ g' ∈ (P.Gl v).take (i + 1)) → top' ≤ P.n + P.d * C'.card →
      B4.v 4 = B.v 4 → B4.v 5 = B.v 5 → (∀ z : Fin NV, z ∉ grIncTmp → B4.v z = As.v z) →
      B4.a P.out = As.a P.out →
      grPR P.K (seqs [.add 4 4 vONE, .sub 7 4 5]) B4 (fun B' t => GrInc P v s cur C0 As B' ∧
        P.Phi v B' = P.Phi v B4 ∧ (-B'.v 7).toNat + 1 = (-B.v 7).toNat ∧ t ≤ 2) := by
    intro B4 C' cnt' top' L' co4 hcn hC' ht' h44 h45 hfr4 hout4
    have hone4 : B4.v vONE = 1 := hc.fr_one co4.fr
    have hone4' : B4.v 48 = 1 := hone4
    refine grPR_seqs_cons (grPR_of_runs (IRuns.add 4 4 vONE B4 (by
      rw [h44, h4, hone4]; exact hc.abs _ (by omega) (by omega))) (fun B5 t5 e5 ht5 => ?_))
    subst e5
    refine grPR_seqs_cons (grPR_of_runs (IRuns.sub 7 4 5 _ (by
      simp only [ISt.setv_v, if_pos rfl, Fin.reduceEq, if_false, h44, h45, h4, hB5, hone4', vONE]
      exact hc.abs _ (by omega) (by omega))) (fun B6 t6 e6 ht6 => ?_))
    subst e6
    refine grPR_seqs_nil ?_
    have co6 := gr_core_setv hc (gr_core_setv hc co4 4 (by decide) (B4.v 4 + B4.v vONE)) 7 (by decide)
      ((B4.setv 4 (B4.v 4 + B4.v vONE)).v 4 - (B4.setv 4 (B4.v 4 + B4.v vONE)).v 5)
    have v7 : ((B4.setv 4 (B4.v 4 + B4.v vONE)).setv 7 ((B4.setv 4 (B4.v 4 + B4.v vONE)).v 4 -
        (B4.setv 4 (B4.v 4 + B4.v vONE)).v 5)).v 7 = ((i + 1 : ℕ) : ℤ) - (P.Gl v).length := by
      simp only [ISt.setv_v, if_pos rfl, Fin.reduceEq, if_false, h44, h45, h4, hB5, hone4', vONE]
      push_cast; ring
    refine ⟨⟨i + 1, C', cnt', top', L', co6, hcn, hil, ?_, v7, hC', ht', fun z hz => ?_, ?_⟩, ?_, ?_, by omega⟩
    · simp only [ISt.setv_v, Fin.reduceEq, if_false, if_pos rfl, h44, h4, hone4', vONE]; push_cast; ring
    · have a : z ≠ 7 := by rintro rfl; simp [grIncTmp] at hz
      have b : z ≠ 4 := by rintro rfl; simp [grIncTmp] at hz
      simp only [ISt.setv_v, a, b, if_false]; exact hfr4 z hz
    · simpa using hout4
    · exact gr_Phi_frame v _ _ (by simp) (by simp) (by simp)
    · rw [v7, h7]; omega
  refine grPR_seqs_cons (grPR_ite (fun hc11 => ?_) (fun hc11 => ?_))
  ·
    have hgC : g ∈ C := by by_contra h; rw [b311, if_neg h] at hc11; exact lt_irrefl _ hc11
    refine grPR_skip ?_
    refine grPR_mono (tail B3 C cnt top L co3 hcnt (fun g' => ?_) htop b34 b35 (fun z hz => ?_)
      (by rw [b3out]; exact hout)) (fun B' t h => ?_)
    · rw [gr_take_succ _ _ hil, hC g', List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · rw [h]; exact (hC g).1 hgC
    · rw [b3fr z (by rintro rfl; simp [grIncTmp] at hz) (by rintro rfl; simp [grIncTmp] at hz)
        (by rintro rfl; simp [grIncTmp] at hz)]
      exact hfr z hz
    · obtain ⟨hI, hP, hT, ht⟩ := h
      refine ⟨hI, ?_⟩
      rw [hP, hPhi3]; omega
  ·
    have hgC : g ∉ C := by intro h; rw [b311, if_pos h] at hc11; exact hc11 (by norm_num)
    have hCM' : C.card + 1 ≤ P.M := by
      have : insert g C ⊆ Finset.range P.M := by
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | h
        · simpa using hgM
        · exact co.csub h
      have := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem hgC] at this; simpa using this
    have htop' : top + P.d ≤ P.R := by
      rw [hR]; have : P.d * C.card + P.d ≤ P.M * P.d := by nlinarith
      omega
    have b36 : B3.v 6 = g := by
      rw [hB3, ISt.setv_v, if_neg (by decide), hB2, ISt.setv_v, if_neg (by decide)]; exact b16
    have b312 : B3.v 12 = (P.n : ℤ) + g := by
      rw [hB3, ISt.setv_v, if_neg (by decide), b212]; push_cast; ring
    obtain ⟨t4, B4, E4, ⟨cnt', top', L', co4, hcn4, ht4, hsum4, hfr4, hout4⟩, ht4le⟩ :=
      gr_cover hc co3 hcnt g hgM hgC b36 b312 htop'
    refine ⟨t4, B4, E4, ?_⟩
    have hfr4' : ∀ z : Fin NV, z ∉ grCovTmp → B4.v z = B.v z := by
      intro z hz
      rw [hfr4 z hz, b3fr z (by rintro rfl; simp [grCovTmp] at hz) (by rintro rfl; simp [grCovTmp] at hz)
        (by rintro rfl; simp [grCovTmp] at hz)]
    have h44 : B4.v 4 = B.v 4 := hfr4' 4 (by simp [grCovTmp])
    have h45 : B4.v 5 = B.v 5 := hfr4' 5 (by simp [grCovTmp])
    refine grPR_mono (tail B4 (insert g C) cnt' top' L' co4 hcn4 (fun g' => ?_) ?_ h44 h45
      (fun z hz => ?_) (by rw [hout4, b3out]; exact hout)) (fun B' t h => ?_)
    · rw [gr_take_succ _ _ hil, Finset.mem_insert, hC g', List.mem_append, List.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
    · rw [Finset.card_insert_of_notMem hgC]; rw [Nat.mul_succ]; omega
    · rw [hfr4' z (fun h => hz (gr_cov_sub z h))]
      exact hfr z hz
    · obtain ⟨hI, hP, hT, ht⟩ := h
      refine ⟨hI, ?_⟩
      have hlv : (∑ c ∈ Finset.Icc 1 P.M, (L' c).length) ≤ (∑ c ∈ Finset.Icc 1 P.M, (L c).length) + P.d := by
        omega
      have hD : P.Dx v B4 ≤ P.Dx v B := by
        apply gr_Dx_mono
        intro u hu h
        rw [co4.ct u hu, hcn4 u hu] at h
        rw [co.ct u hu, hcnt u hu]
        have := gr_U_insert P.start P.mem P.d P.M C g u hgM hgC
        unfold GrP.U at h ⊢; push_cast at h ⊢; omega
      have hPhi : P.Phi v B4 + 600 * P.d ≤ P.Phi v B := by
        unfold GrP.Phi
        rw [gr_Cc_eq co4, gr_Cc_eq co, Finset.card_insert_of_notMem hgC, co4.ncur, co.ncur, co4.lv,
          co.lv]
        simp only [neg_neg, Int.toNat_natCast]
        have e1 : P.M - C.card = (P.M - (C.card + 1)) + 1 := by omega
        have e2 : 1000 * P.d * ((P.M - (C.card + 1)) + 1) =
            1000 * P.d * (P.M - (C.card + 1)) + 1000 * P.d := by ring
        rw [e1, e2]
        generalize 1000 * P.d * (P.M - (C.card + 1)) = Y
        omega
      rw [hP]
      omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def GrMain (P : GrP) (B : ISt) : Prop :=
  ∃ (C : Finset ℕ) (cnt : ℕ → ℕ) (cur top : ℕ) (L : ℕ → List ℕ) (sel : List ℕ),
    GrCore P B C cnt cur (fun _ => False) top L ∧ (∀ u < P.n, cnt u = P.U C u) ∧
    top ≤ P.n + P.d * C.card ∧ B.v 14 = sel.length ∧ (∀ k < sel.length, B.a P.out k = sel.getD k 0) ∧
    grGP P.start P.mem P.d P.M (Finset.range P.n) sel C ∧ sel.length ≤ C.card

section
variable {P : GrP}

theorem gr_U_anti (C C' : Finset ℕ) (h : C ⊆ C') (u : ℕ) : P.U C' u ≤ P.U C u := by
  unfold GrP.U grU
  apply Finset.card_le_card
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_range] at hg ⊢
  exact ⟨hg.1, fun h' => hg.2.1 (h h'), hg.2.2⟩

theorem gr_U_zero (C : Finset ℕ) (u : ℕ) (h : ∀ g < P.M, u ∈ P.S g → g ∈ C) : P.U C u = 0 := by
  unfold GrP.U grU
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg h'
  exact h'.1 (h g (Finset.mem_range.1 hg) h'.2)

theorem gr_U_pos (C : Finset ℕ) (u : ℕ) (h : 0 < P.U C u) : ∃ g < P.M, g ∉ C ∧ u ∈ P.S g := by
  unfold GrP.U grU at h
  obtain ⟨g, hg⟩ := Finset.card_pos.1 h
  simp only [Finset.mem_filter, Finset.mem_range] at hg
  exact ⟨g, hg.1, hg.2.1, hg.2.2⟩

theorem gr_core_ex {B : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ} {ex : ℕ → Prop} {top : ℕ}
    {L : ℕ → List ℕ} (co : GrCore P B C cnt cur ex top L) {ex₂ : ℕ → Prop}
    (h : ∀ y < P.n, ex y → 0 < cnt y → y ∈ L (cnt y) ∨ ex₂ y) : GrCore P B C cnt cur ex₂ top L :=
  { co with
    bkt := fun y hy hpos => by
      rcases co.bkt y hy hpos with h1 | h1
      · exact Or.inl h1
      · exact h y hy h1 hpos }

theorem gr_sel (hc : GrCtx P) {B : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur top : ℕ}
    {L : ℕ → List ℕ} {sel : List ℕ} (x : ℕ)
    (co : GrCore P B C cnt cur (fun y => y = x) top L) (hcnt : ∀ u < P.n, cnt u = P.U C u)
    (hx : x < P.n) (hcx : cnt x = cur) (hcur : 1 ≤ cur) (h3 : B.v 3 = x)
    (htop : top ≤ P.n + P.d * C.card) (h14 : B.v 14 = sel.length)
    (hout : ∀ k < sel.length, B.a P.out k = sel.getD k 0)
    (hgp : grGP P.start P.mem P.d P.M (Finset.range P.n) sel C) (hsl : sel.length ≤ C.card) :
    grPR P.K (grSel P.gs P.gm P.out P.s1 P.s2 P.s3 P.s4 P.vd) B
      (fun B' t => GrMain P B' ∧ P.Phi P.n B' + t + 300 ≤ P.Phi P.n B) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hc.nes
  obtain ⟨s, hs0, hs1, hsl', hs3⟩ := hc.hS x hx
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hone : B.v vONE = 1 := hc.fr_one co.fr
  have hone' : B.v 48 = 1 := hone
  have hUx : P.U C x = cur := by rw [← hcnt x hx, hcx]
  obtain ⟨g0, hg0M, hg0C, hxg0⟩ := gr_U_pos (P := P) C x (by omega)
  have hCM : C.card + 1 ≤ P.M := by
    have : insert g0 C ⊆ Finset.range P.M := by
      intro y hy; rcases Finset.mem_insert.1 hy with rfl | h
      · simpa using hg0M
      · exact co.csub h
    have := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem hg0C] at this; simpa using this
  have hdeg : 1 ≤ (P.Gl x).length := by
    rw [GrP.Gl, gr_Gl_len]
    have := gr_U_anti (P := P) ∅ C (Finset.empty_subset _) x
    unfold GrP.U at this hUx; omega
  unfold grSel

  refine grPR_seqs_cons (grPR_of_runs (IRuns.aset P.out 14 3 B (by
      rw [h14]; exact hc.win _ (by omega))) (fun B1 t1 e1 ht1 => ?_))
  subst e1
  set B1 := B.seta P.out (B.v 14).toNat (B.v 3) with hB1
  have co1 := gr_core_frame hc co B1 (fun z _ => rfl) (fun t ht => by simp [hB1, ht]) rfl
  have b1out : ∀ k < sel.length + 1, B1.a P.out k = (sel ++ [x]).getD k 0 := by
    intro k hk
    simp only [hB1, ISt.seta_a, true_and, h14, h3, Int.toNat_natCast]
    by_cases e : k = sel.length
    · subst e; simp
    · rw [if_neg e, hout k (by omega), List.getD_append _ _ _ _ (by omega)]

  refine grPR_seqs_cons (grPR_of_runs (IRuns.add 14 14 vONE B1 (by
      simp only [hB1, ISt.seta_v, h14, hone]; exact hc.abs _ (by omega) (by omega)))
    (fun B2 t2 e2 ht2 => ?_))
  subst e2
  set B2 := B1.setv 14 (B1.v 14 + B1.v vONE) with hB2
  have co2 := gr_core_setv hc co1 14 (by decide) (B1.v 14 + B1.v vONE)
  have b214 : B2.v 14 = ((sel.length + 1 : ℕ) : ℤ) := by
    simp only [hB2, ISt.setv_v, if_pos rfl, hB1, ISt.seta_v, h14, hone]; push_cast; ring
  have b23 : B2.v 3 = x := by simp [hB2, hB1, h3]

  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 4 P.s2 3 B2 (by
      rw [b23]; exact hc.win _ (by omega))) (fun B3 t3 e3 ht3 => ?_))
  subst e3
  set B3 := B2.setv 4 (B2.a P.s2 (B2.v 3).toNat) with hB3
  have co3 := gr_core_setv hc co2 4 (by decide) (B2.a P.s2 (B2.v 3).toNat)
  have b34 : B3.v 4 = ((s + 0 : ℕ) : ℤ) := by
    simp only [hB3, ISt.setv_v, if_pos rfl, b23, Int.toNat_natCast]
    rw [co2.s2, hs0]; simp
  have b33 : B3.v 3 = x := by simp [hB3, b23]

  refine grPR_seqs_cons (grPR_of_runs (IRuns.add 12 3 vONE B3 (by
      rw [b33, show B3.v vONE = 1 from hc.fr_one co3.fr]; exact hc.abs _ (by omega) (by omega)))
    (fun B4 t4 e4 ht4 => ?_))
  subst e4
  set B4 := B3.setv 12 (B3.v 3 + B3.v vONE) with hB4
  have co4 := gr_core_setv hc co3 12 (by decide) (B3.v 3 + B3.v vONE)
  have b412 : B4.v 12 = ((x + 1 : ℕ) : ℤ) := by
    simp only [hB4, ISt.setv_v, if_pos rfl, b33, show B3.v vONE = 1 from hc.fr_one co3.fr]; push_cast; ring

  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 5 P.s2 12 B4 (by
      rw [b412]; exact hc.win _ (by omega))) (fun B5 t5 e5 ht5 => ?_))
  subst e5
  set B5 := B4.setv 5 (B4.a P.s2 (B4.v 12).toNat) with hB5
  have co5 := gr_core_setv hc co4 5 (by decide) (B4.a P.s2 (B4.v 12).toNat)
  have b55 : B5.v 5 = ((s + (P.Gl x).length : ℕ) : ℤ) := by
    simp only [hB5, ISt.setv_v, if_pos rfl, b412, Int.toNat_natCast]
    rw [co4.s2, hs1]; push_cast; ring
  have b54 : B5.v 4 = ((s + 0 : ℕ) : ℤ) := by simp [hB5, hB4, b34]

  refine grPR_seqs_cons (grPR_of_runs (IRuns.sub 7 4 5 B5 (by
      rw [b54, b55]; exact hc.abs _ (by omega) (by omega))) (fun B6 t6 e6 ht6 => ?_))
  subst e6
  set B6 := B5.setv 7 (B5.v 4 - B5.v 5) with hB6
  have co6 := gr_core_setv hc co5 7 (by decide) (B5.v 4 - B5.v 5)
  have b67 : B6.v 7 = ((0 : ℕ) : ℤ) - (P.Gl x).length := by
    simp only [hB6, ISt.setv_v, if_pos rfl, b54, b55]; push_cast; ring
  have hInc0 : GrInc P x s cur C B6 B6 := ⟨0, C, cnt, top, L, co6, hcnt, Nat.zero_le _,
    by simp [hB6, b54], b67, by simp, htop, fun _ _ => rfl, rfl⟩
  have hPhi6 : P.Phi x B6 = P.Phi x B := by
    apply gr_Phi_frame
    · simp [hB6, hB5, hB4, hB3, hB2, hB1]
    · simp [hB6, hB5, hB4, hB3, hB2, hB1]
    · simp [hB6, hB5, hB4, hB3, hB2, hB1, n12.symm]
  have hb65 : B6.v 5 = ((s + (P.Gl x).length : ℕ) : ℤ) := by simp [hB6, b55]
  refine grPR_seqs_cons (grPR_mono (gr_loop_pot 7 _ (GrInc P x s cur C B6)
    (fun B' => P.Phi x B' + 200 * (-B'.v 7).toNat)
    (fun B' hB' hneg => gr_inc_step hc x s cur C B6 hx hs3 hsl' hb65 B' hB' hneg) B6 hInc0)
    (fun B7 t7 h7 => grPR_seqs_nil ?_))
  obtain ⟨hI7, hc7, hp7⟩ := h7
  obtain ⟨i, C', cnt', top', L', co', hcn', hi, h4', h7', hC', htop', hfr', hout'⟩ := hI7
  have hiE : i = (P.Gl x).length := by rw [h7'] at hc7; omega
  subst hiE
  rw [List.take_length] at hC'
  have hC'' : ∀ g < P.M, g ∈ C' ↔ g ∈ C ∨ x ∈ P.S g := by
    intro g hg; rw [hC' g, GrP.Gl, gr_mem_Gl]; simp only [hg, true_and]; rfl
  have hsub : C ⊆ C' := fun g hg => (hC' g).2 (Or.inl hg)
  have hcx' : cnt' x = 0 := by
    rw [hcn' x hx]
    apply gr_U_zero
    intro g hg hxg; exact (hC'' g hg).2 (Or.inr hxg)
  have hcard : C.card + 1 ≤ C'.card := by
    have : insert g0 C ⊆ C' := by
      intro y hy; rcases Finset.mem_insert.1 hy with rfl | h
      · exact (hC'' y hg0M).2 (Or.inr hxg0)
      · exact hsub h
    have := Finset.card_le_card this
    rwa [Finset.card_insert_of_notMem hg0C] at this
  have co7 : GrCore P B7 C' cnt' cur (fun _ => False) top' L' :=
    gr_core_ex co' (fun y _ hy hpos => by subst hy; omega)
  have b714 : B7.v 14 = ((sel ++ [x]).length : ℤ) := by
    rw [hfr' 14 (by decide)]; simp [hB6, hB5, hB4, hB3, b214]
  refine ⟨⟨C', cnt', cur, top', L', sel ++ [x], co7, hcn', htop', b714, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    rw [hout']
    simp only [List.length_append, List.length_singleton] at hk
    have : B6.a P.out = B1.a P.out := by simp [hB6, hB5, hB4, hB3, hB2]
    rw [this]; exact b1out k hk
  · refine gr_gp_step _ _ _ _ _ sel C C' x hgp hC'' (Finset.mem_range.2 hx) (by unfold GrP.U at hUx; omega)
      (fun u hu => ?_)
    have h1 := co.cle u (Finset.mem_range.1 hu)
    rw [hcnt u (Finset.mem_range.1 hu)] at h1
    unfold GrP.U at h1 hUx; omega
  · simp only [List.length_append, List.length_singleton]; omega
  ·
    have hsplitB : P.Phi P.n B = P.Phi x B + 600 * (P.Gl x).length := by
      unfold GrP.Phi
      rw [gr_Dx_split x hx B, if_pos (by rw [co.ct x hx, hcx]; omega)]
      ring
    have hsplit7 : P.Phi P.n B7 = P.Phi x B7 := by
      unfold GrP.Phi
      rw [gr_Dx_split x hx B7, if_neg (by rw [co7.ct x hx, hcx']; simp)]
      ring
    have h6T : (-B6.v 7).toNat = (P.Gl x).length := by rw [b67]; omega
    rw [hsplit7, hsplitB, ← hPhi6]
    rw [h6T] at hp7
    have ht7 : 0 ≤ (-B7.v 7).toNat := Nat.zero_le _
    omega

end

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section
variable {P : GrP}

theorem gr_core_setcur (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {ex : ℕ → Prop} {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur ex top L) (cur' : ℕ) (h1 : cur' ≤ P.M) (h2 : ∀ u < P.n, cnt u ≤ cur') :
    GrCore P (A.setv 0 (-(cur' : ℤ))) C cnt cur' ex top L :=
  { co with
    fr := gr_fr_setv co.fr 0 (by simp [scratchV, NV]) _
    md := by simp [co.md]
    oh := by simp [co.oh]
    mo := by simp [co.mo]
    ncur := by simp
    curM := h1
    cle := h2
    tp := by simp [co.tp]
    lv := by simp [co.lv] }

theorem gr_core_pop (hc : GrCtx P) {A : ISt} {C : Finset ℕ} {cnt : ℕ → ℕ} {cur : ℕ}
    {top : ℕ} {L : ℕ → List ℕ}
    (co : GrCore P A C cnt cur (fun _ => False) top L) (hcur : 1 ≤ cur) (l' : List ℕ) (x : ℕ)
    (hL : L cur = x :: l') (nxt : ℤ) (hchn : grChn (A.a P.s4) top nxt l') (B : ISt)
    (hv : ∀ z : Fin NV, z ≠ 12 → z ≠ 7 → z ≠ 13 → z ≠ 3 → z ≠ 11 → z ≠ 1 → B.v z = A.v z)
    (hv1 : B.v 1 = A.v 1 - 1) (ha : ∀ t, t ≠ P.s1 → B.a t = A.a t)
    (hs1 : ∀ i, B.a P.s1 i = if i = P.n + P.M + cur then nxt else A.a P.s1 i) (he : B.e = A.e) :
    GrCore P B C cnt cur (fun y => y = x) top (Function.update L cur l') := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21⟩ := hc.nes
  have hs4 : B.a P.s4 = A.a P.s4 := ha _ n18.symm
  have hcI : cur ∈ Finset.Icc 1 P.M := Finset.mem_Icc.2 ⟨hcur, co.curM⟩
  have hsum := gr_sum_upd (Finset.Icc 1 P.M) L cur hcI l'
  rw [hL, List.length_cons] at hsum
  refine ⟨⟨fun z hz => ?_, fun t ht => ?_, by rw [he]; exact co.fr.2.2⟩, ?_, ?_, ?_, ?_, ?_, co.csub,
    ?_, ?_, ?_, co.curM, co.cle, ?_, co.tpb, ?_, ?_, ?_, ?_, ?_⟩
  · have : z ∉ ([12, 7, 13, 3, 11, 1] : List (Fin NV)) := by
      intro hm; apply hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scratchV, NV]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    rw [hv z this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2]
    exact co.fr.1 z hz
  · simp only [GrP.fra, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rw [ha t ht.2.1]; exact co.fr.2.1 t (by simp [GrP.fra]; tauto)
  · rw [hv 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.md
  · rw [hv 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.oh
  · rw [hv 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.mo
  · rw [ha _ n16.symm]; exact co.s2
  · rw [ha _ n17.symm]; exact co.s3
  · intro g hg; rw [hs1, if_neg (by omega)]; exact co.cov g hg
  · intro u hu; rw [hs1, if_neg (by omega)]; exact co.ct u hu
  · rw [hv 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.ncur
  · rw [hv 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact co.tp
  · intro c hc1 hc2
    rw [hs4, hs1]
    by_cases e : c = cur
    · subst e; rw [if_pos rfl, Function.update_self]; exact hchn
    · rw [if_neg (by omega), Function.update_of_ne e]; exact co.chn c hc1 hc2
  · intro c y hy
    by_cases e : c = cur
    · subst e; rw [Function.update_self] at hy
      exact co.lt _ y (by rw [hL]; exact List.mem_cons_of_mem _ hy)
    · rw [Function.update_of_ne e] at hy; exact co.lt c y hy
  · intro u hu hpos
    rcases co.bkt u hu hpos with h | h
    · by_cases e : cnt u = cur
      · rw [e, hL] at h
        rcases List.mem_cons.1 h with h' | h'
        · right; exact h'
        · left; rw [e, Function.update_self]; exact h'
      · left; rw [Function.update_of_ne e]; exact h
    · exact h.elim
  · have e : (∑ i ∈ Finset.Icc 1 P.M, (Function.update L cur l' i).length) + 1 =
        ∑ i ∈ Finset.Icc 1 P.M, (L i).length := by omega
    rw [hv1, co.lv, ← e]; push_cast; ring
  · have := co.lvle; omega

theorem gr_main_step (hc : GrCtx P) (B : ISt) (hB : GrMain P B) (hneg : B.v 0 < 0) :
    grPR P.K (grMain P.gs P.gm P.out P.s1 P.s2 P.s3 P.s4 P.vd) B
      (fun B' t => GrMain P B' ∧ P.Phi P.n B' + t + 5 ≤ P.Phi P.n B) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20,
    n21⟩ := hc.nes
  obtain ⟨C, cnt, cur, top, L, sel, co, hcnt, htop, h14, hout, hgp, hsl⟩ := hB
  have hcur : 1 ≤ cur := by rw [co.ncur] at hneg; omega
  have hcM := co.curM
  have htpb := co.tpb
  have hMd := hc.MR
  have hR : P.R = P.n + P.M * P.d := rfl
  have hone : B.v vONE = 1 := hc.fr_one co.fr
  have hone' : B.v 48 = 1 := hone
  unfold grMain

  refine grPR_seqs_cons (grPR_of_runs (IRuns.sub 12 15 0 B (by
      rw [co.oh, co.ncur]; exact hc.abs _ (by omega) (by omega))) (fun B1 t1 e1 ht1 => ?_))
  subst e1
  set B1 := B.setv 12 (B.v 15 - B.v 0) with hB1
  have co1 := gr_core_setv hc co 12 (by decide) (B.v 15 - B.v 0)
  have b112 : B1.v 12 = ((P.n + P.M + cur : ℕ) : ℤ) := by
    simp only [hB1, ISt.setv_v, if_pos rfl, co.oh, co.ncur]; push_cast; ring

  refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 7 P.s1 12 B1 (by
      rw [b112]; exact hc.win _ (by omega))) (fun B2 t2 e2 ht2 => ?_))
  subst e2
  set hd := B.a P.s1 (P.n + P.M + cur) with hhd
  set B2 := B1.setv 7 (B1.a P.s1 (B1.v 12).toNat) with hB2
  have co2 := gr_core_setv hc co1 7 (by decide) (B1.a P.s1 (B1.v 12).toNat)
  have b27 : B2.v 7 = hd := by
    simp only [hB2, ISt.setv_v, if_pos rfl, b112, Int.toNat_natCast]; rfl
  have hch := co.chn cur hcur co.curM
  have hPhi2 : P.Phi P.n B2 = P.Phi P.n B := gr_Phi_frame _ _ _ (by simp [hB2, hB1])
    (by simp [hB2, hB1]) (by simp [hB2, hB1])
  refine grPR_seqs_cons (grPR_ite (fun h7 => ?_) (fun h7 => ?_))
  ·
    rw [b27] at h7
    have hLn : L cur = [] := grChn_nil_of hch h7
    refine grPR_of_runs (IRuns.add 0 0 vONE B2 (by
      rw [show B2.v 0 = -(cur : ℤ) from co2.ncur, show B2.v vONE = 1 from hc.fr_one co2.fr]
      exact hc.abs _ (by omega) (by omega))) (fun B3 t3 e3 ht3 => grPR_seqs_nil ?_)
    subst e3
    have hle : ∀ u < P.n, cnt u ≤ cur - 1 := by
      intro u hu
      have h1 := co.cle u hu
      by_contra hc'
      have e : cnt u = cur := by omega
      rcases co.bkt u hu (by omega) with h | h
      · rw [e, hLn] at h; simp at h
      · exact h
    have e3 : B2.v 0 + B2.v vONE = -((cur - 1 : ℕ) : ℤ) := by
      rw [show B2.v 0 = -(cur : ℤ) from co2.ncur, show B2.v vONE = 1 from hc.fr_one co2.fr]; omega
    rw [e3]
    have co3 := gr_core_setcur hc co2 (cur - 1) (by have := co.curM; omega) hle
    refine ⟨⟨C, cnt, cur - 1, top, L, sel, co3, hcnt, htop, by simp [hB2, hB1, h14], fun k hk => ?_,
      hgp, hsl⟩, ?_⟩
    · simp only [ISt.setv_a, hB2, hB1]; exact hout k hk
    · have hP3 : P.Phi P.n (B2.setv 0 (-((cur - 1 : ℕ) : ℤ))) + 200 = P.Phi P.n B2 := by
        unfold GrP.Phi
        have a1 : P.Cc (B2.setv 0 (-((cur - 1 : ℕ) : ℤ))) = P.Cc B2 := rfl
        have a2 : P.Dx P.n (B2.setv 0 (-((cur - 1 : ℕ) : ℤ))) = P.Dx P.n B2 := rfl
        rw [a1, a2]
        simp only [ISt.setv_v, ↓reduceIte, neg_neg, Int.toNat_natCast,
          show (1 : Fin NV) ≠ 0 by decide, if_false]
        rw [show B2.v 0 = -(cur : ℤ) from co2.ncur]; simp only [neg_neg, Int.toNat_natCast]
        generalize 1000 * P.d * (P.M - P.Cc B2) = Y
        omega
      have : t3 ≤ 1 := ht3
      omega
  ·
    rw [b27] at h7
    obtain ⟨l', hL, hetop, hx0, hchn'⟩ := grChn_cons_of hch (by omega)
    set e := hd.toNat with he
    set x := (B.a P.s4 (2 * e)).toNat with hxdef
    have hxn : x < P.n := co.lt cur x (by rw [hL]; exact List.mem_cons_self)
    have hBx : B.a P.s4 (2 * e) = x := by rw [hxdef]; omega
    have hhd : hd = (e : ℤ) := by rw [he]; omega
    have hlv := co.lvle
    have b2fr : ∀ z : Fin NV, z ≠ 12 → z ≠ 7 → B2.v z = B.v z := by
      intro z a b; simp [hB2, hB1, a, b]
    have b2s1 : B2.a = B.a := by simp [hB2, hB1]
    unfold grPop
    refine grPR_seqs_cons (grPR_of_runs (IRuns.add 13 7 7 B2 (by
        rw [b27, hhd]; exact hc.abs _ (by omega) (by omega))) (fun B3 t3 e3 ht3 => ?_))
    subst e3
    have b313 : (B2.setv 13 (B2.v 7 + B2.v 7)).v 13 = ((2 * e : ℕ) : ℤ) := by
      simp only [ISt.setv_v, ↓reduceIte, b27, hhd]; push_cast; ring
    refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 3 P.s4 13 _ (by
        rw [b313]; exact hc.win _ (by omega))) (fun B4 t4 e4 ht4 => ?_))
    subst e4
    set B4 := (B2.setv 13 (B2.v 7 + B2.v 7)).setv 3
      ((B2.setv 13 (B2.v 7 + B2.v 7)).a P.s4 ((B2.setv 13 (B2.v 7 + B2.v 7)).v 13).toNat) with hB4
    have b43 : B4.v 3 = x := by
      simp only [hB4, ISt.setv_v, ↓reduceIte, ISt.setv_a]
      have e2 : ((e : ℤ) + e).toNat = 2 * e := by omega
      rw [b27, hhd, e2, b2s1, hBx]
    have b413 : B4.v 13 = ((2 * e : ℕ) : ℤ) := by
      rw [hB4, ISt.setv_v, if_neg (by decide), b313]
    have hone4 : B4.v vONE = 1 := by
      simp only [hB4, hB2, hB1, ISt.setv_v, vONE, Fin.reduceEq, if_false]; exact hone'
    have hone4' : B4.v 48 = 1 := hone4
    refine grPR_seqs_cons (grPR_of_runs (IRuns.add 13 13 vONE B4 (by
        rw [b413, hone4]; exact hc.abs _ (by omega) (by omega))) (fun B5 t5 e5 ht5 => ?_))
    subst e5
    set B5 := B4.setv 13 (B4.v 13 + B4.v vONE) with hB5
    have b513 : B5.v 13 = ((2 * e + 1 : ℕ) : ℤ) := by
      simp only [hB5, ISt.setv_v, ↓reduceIte, b413, hone4]; push_cast; ring
    refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 11 P.s4 13 B5 (by
        rw [b513]; exact hc.win _ (by omega))) (fun B6 t6 e6 ht6 => ?_))
    subst e6
    set nxt := B.a P.s4 (2 * e + 1) with hnxt
    set B6 := B5.setv 11 (B5.a P.s4 (B5.v 13).toNat) with hB6
    have b611 : B6.v 11 = nxt := by
      rw [hB6, ISt.setv_v, if_pos rfl, b513, Int.toNat_natCast]; rfl
    have b612 : B6.v 12 = ((P.n + P.M + cur : ℕ) : ℤ) := by
      simp [hB6, hB5, hB4, hB2, b112]
    refine grPR_seqs_cons (grPR_of_runs (IRuns.aset P.s1 12 11 B6 (by
        rw [b612]; exact hc.win _ (by omega))) (fun B7 t7 e7 ht7 => ?_))
    subst e7
    set B7 := B6.seta P.s1 (B6.v 12).toNat (B6.v 11) with hB7
    have hone7 : B7.v vONE = 1 := by
      simp only [hB7, ISt.seta_v, hB6, hB5, ISt.setv_v, vONE, Fin.reduceEq, if_false]; exact hone4'
    have b71 : B7.v 1 = B.v 1 := by simp [hB7, hB6, hB5, hB4, hB2, hB1]
    refine grPR_seqs_cons (grPR_of_runs (IRuns.sub 1 1 vONE B7 (by
        rw [b71, hone7, co.lv]; exact hc.abs _ (by omega) (by omega))) (fun B8 t8 e8 ht8 => ?_))
    subst e8
    set B8 := B7.setv 1 (B7.v 1 - B7.v vONE) with hB8
    have co8 : GrCore P B8 C cnt cur (fun y => y = x) top (Function.update L cur l') := by
      refine gr_core_pop hc co hcur l' x hL nxt hchn' B8 (fun z a b c d f g => ?_) ?_ (fun t ht => ?_)
        (fun i => ?_) ?_
      · simp [hB8, hB7, hB6, hB5, hB4, hB2, hB1, a, b, c, d, f, g]
      · simp only [hB8, ISt.setv_v, ↓reduceIte, hone7, b71]
      · simp [hB8, hB7, hB6, hB5, hB4, hB2, hB1, ht]
      · simp only [hB8, ISt.setv_a, hB7, ISt.seta_a, true_and, b612, Int.toNat_natCast, b611]
        split_ifs <;> simp [hB6, hB5, hB4, hB2, hB1]
      · simp [hB8, hB7, hB6, hB5, hB4, hB2, hB1]
    have b83 : B8.v 3 = x := by simp [hB8, hB7, hB6, hB5, b43]
    have b814 : B8.v 14 = sel.length := by simp [hB8, hB7, hB6, hB5, hB4, hB2, hB1, h14]
    have b8out : B8.a P.out = B.a P.out := by simp [hB8, hB7, hB6, hB5, hB4, hB2, hB1, n12]
    have hPhi8 : P.Phi P.n B8 + 400 = P.Phi P.n B := by
      unfold GrP.Phi
      have a1 : P.Cc B8 = P.Cc B := by rw [gr_Cc_eq co8, gr_Cc_eq co]
      have a2 : P.Dx P.n B8 = P.Dx P.n B := by
        unfold GrP.Dx
        apply Finset.sum_congr rfl; intro u hu
        rw [co8.ct u (Finset.mem_range.1 hu), co.ct u (Finset.mem_range.1 hu)]
      rw [a1, a2, co8.ncur, co.ncur, co8.lv, co.lv]
      simp only [neg_neg, Int.toNat_natCast]
      have hsum := gr_sum_upd (Finset.Icc 1 P.M) L cur (Finset.mem_Icc.2 ⟨hcur, hcM⟩) l'
      rw [hL, List.length_cons] at hsum
      generalize 1000 * P.d * (P.M - P.Cc B) = Y
      omega

    have hone8 : B8.v vONE = 1 := hc.fr_one co8.fr
    refine grPR_seqs_cons (grPR_of_runs (IRuns.aget 11 P.s1 3 B8 (by
        rw [b83]; exact hc.win _ (by omega))) (fun B9 t9 e9 ht9 => ?_))
    subst e9
    have co9 := gr_core_setv hc co8 11 (by decide) (B8.a P.s1 (B8.v 3).toNat)
    have b911 : (B8.setv 11 (B8.a P.s1 (B8.v 3).toNat)).v 11 = cnt x := by
      simp only [ISt.setv_v, ↓reduceIte, b83, Int.toNat_natCast]; exact co8.ct x hxn
    have hcx := co.cle x hxn
    refine grPR_seqs_cons (grPR_of_runs (IRuns.add 11 11 0 _ (by
        rw [b911, show (B8.setv 11 (B8.a P.s1 (B8.v 3).toNat)).v 0 = -(cur : ℤ) from co9.ncur]
        exact hc.abs _ (by omega) (by omega))) (fun B10 t10 e10 ht10 => ?_))
    subst e10
    set B9 := B8.setv 11 (B8.a P.s1 (B8.v 3).toNat) with hB9
    set B10 := B9.setv 11 (B9.v 11 + B9.v 0) with hB10
    have co10 := gr_core_setv hc co9 11 (by decide) (B9.v 11 + B9.v 0)
    have b1011 : B10.v 11 = (cnt x : ℤ) - cur := by
      simp only [hB10, ISt.setv_v, ↓reduceIte, b911, co9.ncur]; ring
    have hPhi10 : P.Phi P.n B10 = P.Phi P.n B8 := gr_Phi_frame _ _ _ (by simp [hB10, hB9])
      (by simp [hB10, hB9]) (by simp [hB10, hB9])
    refine grPR_seqs_cons (grPR_ite (fun h11 => ?_) (fun h11 => ?_))
    ·
      rw [b1011] at h11
      refine grPR_skip (grPR_seqs_nil (grPR_seqs_nil ?_))
      have co' : GrCore P B10 C cnt cur (fun _ => False) top (Function.update L cur l') := by
        refine gr_core_ex co10 (fun y hy hyx hpos => ?_)
        subst hyx
        rcases co.bkt _ hy hpos with h | h
        · left; rw [Function.update_of_ne (by omega)]; exact h
        · exact h.elim
      have hout10 : ∀ k < sel.length, B10.a P.out k = sel.getD k 0 := by
        intro k hk; rw [show B10.a P.out = B8.a P.out from rfl, b8out]; exact hout k hk
      refine ⟨⟨C, cnt, cur, top, _, sel, co', hcnt, htop, by simp [hB10, hB9, b814],
        hout10, hgp, hsl⟩, ?_⟩
      rw [hPhi10]
      have := cA_le P.s1; have := cA_le P.s4
      omega
    ·
      rw [b1011] at h11
      have hcx' : cnt x = cur := by omega
      have hout10 : ∀ k < sel.length, B10.a P.out k = sel.getD k 0 := by
        intro k hk; rw [show B10.a P.out = B8.a P.out from rfl, b8out]; exact hout k hk
      refine grPR_mono (gr_sel hc x co10 hcnt hxn hcx' hcur (by simp [hB10, hB9, b83]) htop
        (by simp [hB10, hB9, b814]) hout10 hgp hsl) (fun B' t h => grPR_seqs_nil (grPR_seqs_nil ?_))
      obtain ⟨hM, hp⟩ := h
      refine ⟨hM, ?_⟩
      rw [hPhi10] at hp
      omega

end

end ChenCapacityTerminals.Exact.HV

end


