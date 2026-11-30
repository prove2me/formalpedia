-- Prove2me | Definitions.hex_8b.hex_67.Def_CB_39
-- name    : CB_39
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:12:41.020319+00:00
-- url     : https://prove2.me/theorems/8b67c20f-e69b-5ba0-b1a9-b77403a817a7
-- title:
--   Coordinating Boundaries library, part 39
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.COR.Bridge`, `Solutions.COR.B`, `Solutions.COR.Iter`, `Solutions.COR.States`, `Solutions.COR.Final`, `Solutions.COR.Final2`, `Stub:CoordBoundaries.Throughput.Struct.exists_line_opt`, `Stub:CoordBoundaries.Throughput.Struct.line_le_opt`, `Solutions.COR.Spec`, `Solutions.COR.Cor` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_17`, `Definitions.Def_CB_40`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_fe.hex_4f.Def_CB_40

section
open Classical
namespace CoordBoundaries.Throughput.StructCOR
open Struct
theorem d_le_T (I : Instance) (j : Fin I.n) : I.d j ≤ I.T :=
  Finset.le_sup (f := I.d) (Finset.mem_univ j)
theorem line_le_opt (I : Instance) (σ : LineSched I) (h : LineFeasible I σ) :
    (lineJobs σ).card ≤ OPT I := by
  let W : Fin I.n → ℕ → Prop := fun j s =>
    ∃ i, i < I.m ∧ i * I.T + I.r j ≤ s ∧ s + I.p j ≤ i * I.T + I.d j
  let σr : Sched I := fun j =>
    match σ j with
    | none => none
    | some s => if hw : W j s then some (⟨Nat.find hw, (Nat.find_spec hw).1⟩,
        ((s : ℝ) - (Nat.find hw * I.T : ℕ))) else none
  have hσr : ∀ j s, σ j = some s → ∃ hw : W j s, σr j = some (⟨Nat.find hw, (Nat.find_spec hw).1⟩,
      ((s : ℝ) - (Nat.find hw * I.T : ℕ))) := by
    intro j s hs
    have hw : W j s := by
      obtain ⟨i, hi, h1, h2⟩ := h.1 j s hs
      exact ⟨i, hi, h1, h2⟩
    refine ⟨hw, ?_⟩
    simp only [σr, hs, dif_pos hw]
  have hσn : ∀ j, σ j = none → σr j = none := by
    intro j hj; simp only [σr, hj]
  have hfeas : Feasible I σr := by
    constructor
    · intro j i S hS
      cases hj : σ j with
      | none => rw [hσn j hj] at hS; cases hS
      | some s =>
        obtain ⟨hw, he⟩ := hσr j s hj
        rw [he] at hS
        simp only [Option.some.injEq, Prod.mk.injEq] at hS
        obtain ⟨-, rfl⟩ := hS
        obtain ⟨-, h1, h2⟩ := Nat.find_spec hw
        constructor
        · have : ((Nat.find hw * I.T + I.r j : ℕ) : ℝ) ≤ s := by exact_mod_cast h1
          push_cast at this ⊢; linarith
        · have : ((s + I.p j : ℕ) : ℝ) ≤ ((Nat.find hw * I.T + I.d j : ℕ) : ℝ) := by
            exact_mod_cast h2
          push_cast at this ⊢; linarith
    · intro j k i S S' hjk hS hS'
      cases hj : σ j with
      | none => rw [hσn j hj] at hS; cases hS
      | some s =>
        cases hk : σ k with
        | none => rw [hσn k hk] at hS'; cases hS'
        | some s' =>
          obtain ⟨hw, he⟩ := hσr j s hj
          obtain ⟨hw', he'⟩ := hσr k s' hk
          rw [he] at hS; rw [he'] at hS'
          simp only [Option.some.injEq, Prod.mk.injEq] at hS hS'
          obtain ⟨hi, rfl⟩ := hS
          obtain ⟨hi', rfl⟩ := hS'
          have heq : Nat.find hw = Nat.find hw' := by
            have := congrArg Fin.val (hi.trans hi'.symm); simpa using this
          rw [heq]
          rcases h.2 j k s s' hjk hj hk with h1 | h1
          · left
            have : ((s + I.p j : ℕ) : ℝ) ≤ s' := by exact_mod_cast h1
            push_cast at this ⊢; linarith
          · right
            have : ((s' + I.p k : ℕ) : ℝ) ≤ s := by exact_mod_cast h1
            push_cast at this ⊢; linarith
  have hsch : scheduled σr = lineJobs σ := by
    ext j
    simp only [scheduled, lineJobs, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hj : σ j with
    | none => simp [hσn j hj]
    | some s => obtain ⟨hw, he⟩ := hσr j s hj; simp [he]
  unfold OPT
  rw [← hsch]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, σr, hfeas, rfl⟩)
theorem exists_line_opt (I : Instance) (_hI : I.Valid) :
    ∃ σ : LineSched I, LineFeasible I σ ∧ (lineJobs σ).card = OPT I := by
  have hne : ((Finset.univ : Finset (Finset (Fin I.n))).filter
      fun A => ∃ σ : Sched I, Feasible I σ ∧ scheduled σ = A).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => none, ⟨?_, ?_⟩, ?_⟩⟩
    · intro _ _ _ h; cases h
    · intro _ _ _ _ _ _ h; cases h
    · simp [scheduled]
  obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨-, σ, hf, hs⟩ := Finset.mem_filter.1 hA
  let σL : LineSched I := fun j => (σ j).map fun x => x.1.val * I.T + ⌊x.2⌋₊
  have hS0 : ∀ j i S, σ j = some (i, S) → (0 : ℝ) ≤ S := by
    intro j i S h
    exact le_trans (Nat.cast_nonneg _) (hf.1 j i S h).1
  refine ⟨σL, ⟨?_, ?_⟩, ?_⟩
  · intro j s hjs
    cases hj : σ j with
    | none => simp [σL, hj] at hjs
    | some x =>
      obtain ⟨i, S⟩ := x
      simp only [σL, hj, Option.map_some, Option.some.injEq] at hjs
      subst hjs
      obtain ⟨h1, h2⟩ := hf.1 j i S hj
      have hS := hS0 j i S hj
      refine ⟨i.val, i.isLt, ?_, ?_⟩
      · have := Nat.le_floor h1; omega
      · have hfl := Nat.floor_le hS
        have : ((⌊S⌋₊ + I.p j : ℕ) : ℝ) ≤ I.d j := by push_cast; linarith
        have := (Nat.cast_le (α := ℝ)).1 this
        omega
  · intro j k s s' hjk hjs hks
    cases hj : σ j with
    | none => simp [σL, hj] at hjs
    | some x =>
      cases hk : σ k with
      | none => simp [σL, hk] at hks
      | some y =>
        obtain ⟨i, S⟩ := x
        obtain ⟨i', S'⟩ := y
        simp only [σL, hj, hk, Option.map_some, Option.some.injEq] at hjs hks
        subst hjs hks
        have hS := hS0 j i S hj
        have hS' := hS0 k i' S' hk
        have hdj := d_le_T I j
        have hdk := d_le_T I k
        obtain ⟨-, hj2⟩ := hf.1 j i S hj
        obtain ⟨-, hk2⟩ := hf.1 k i' S' hk
        have fj : ⌊S⌋₊ + I.p j ≤ I.d j := by
          have : ((⌊S⌋₊ + I.p j : ℕ) : ℝ) ≤ I.d j := by
            push_cast; linarith [Nat.floor_le hS]
          exact_mod_cast this
        have fk : ⌊S'⌋₊ + I.p k ≤ I.d k := by
          have : ((⌊S'⌋₊ + I.p k : ℕ) : ℝ) ≤ I.d k := by
            push_cast; linarith [Nat.floor_le hS']
          exact_mod_cast this
        rcases lt_trichotomy i.val i'.val with hlt | heq | hgt
        · left
          have : (i.val + 1) * I.T ≤ i'.val * I.T := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this
          omega
        · have hi : i = i' := Fin.ext heq
          subst hi
          rcases hf.2 j k i S S' hjk hj hk with h | h
          · left
            have := Nat.floor_mono h
            rw [Nat.floor_add_natCast hS] at this
            omega
          · right
            have := Nat.floor_mono h
            rw [Nat.floor_add_natCast hS'] at this
            omega
        · right
          have : (i'.val + 1) * I.T ≤ i.val * I.T := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this
          omega
  · have : lineJobs σL = scheduled σ := by
      ext j
      simp only [lineJobs, scheduled, Finset.mem_filter, Finset.mem_univ, true_and, σL,
        Option.isSome_map]
    rw [this, hs]
    unfold OPT
    exact hsup.symm
end CoordBoundaries.Throughput.StructCOR
end
section
namespace CoordBoundaries.Throughput.StructCOR
instance (jd : List (ℕ × ℕ × ℕ)) (e Q : ℕ × ℕ) : Decidable (Ins jd e Q) :=
  inferInstanceAs (Decidable (_ ∧ _))
theorem len_filter_mono {α : Type} {L : List α} {p q : α → Bool}
    (h : ∀ x ∈ L, p x = true → q x = true) : (L.filter p).length ≤ (L.filter q).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left h
theorem len_filter_or {α : Type} {L : List α} {p q r : α → Bool}
    (h : ∀ x ∈ L, p x = true → q x = true ∨ r x = true) :
    (L.filter p).length ≤ (L.filter q).length + (L.filter r).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega
theorem len_filter_false {α : Type} {L : List α} {p : α → Bool} (h : ∀ x ∈ L, p x = false) :
    (L.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx; simp [h x hx]
theorem count_pts (jd : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) (P : List ℕ) (hnd : L.Nodup)
    (hdisj : L.Pairwise (Disj jd)) (hw : ∀ l ∈ L, ∃ c ∈ P, l.2 < c ∧ c ≤ finT jd l) :
    L.length ≤ P.length := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  refine le_trans ?_ (List.toFinset_card_le P)
  let φ : ℕ × ℕ → ℕ := fun l => if h : l ∈ L then Classical.choose (hw l h) else 0
  have hφ : ∀ l (h : l ∈ L), φ l ∈ P ∧ l.2 < φ l ∧ φ l ≤ finT jd l := by
    intro l h
    simp only [φ, dif_pos h]
    exact Classical.choose_spec (hw l h)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro l hl
    exact List.mem_toFinset.2 (hφ l (List.mem_toFinset.1 hl)).1
  · intro l1 hl1 l2 hl2 heq
    have hl1 : l1 ∈ L := List.mem_toFinset.1 hl1
    have hl2 : l2 ∈ L := List.mem_toFinset.1 hl2
    by_contra hne
    obtain ⟨-, a2, a3⟩ := hφ l1 hl1
    obtain ⟨-, b2, b3⟩ := hφ l2 hl2
    rw [heq] at a2 a3
    rcases pw_forall (disj_symm jd) hdisj l1 hl1 l2 hl2 hne with h | h <;> omega
def IsChain : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | a, [], b => a = b
  | a, Q :: C, b => Q.1 = a ∧ Q.1 < Q.2 ∧ IsChain Q.2 C b
theorem chain_le : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b → a ≤ b
  | _, _, [], h => le_of_eq h
  | _, _, _ :: _, ⟨h1, h2, h3⟩ => by have := chain_le h3; omega
theorem chain_mem : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b →
    ∀ Q ∈ C, a ≤ Q.1 ∧ Q.1 < Q.2 ∧ Q.2 ≤ b
  | _, _, [], _, Q, hQ => by simp at hQ
  | _, _, _ :: _, ⟨h1, h2, h3⟩, Q, hQ => by
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨h1.ge, h2, chain_le h3⟩
    · have := chain_mem h3 Q hQ; omega
theorem chain_pw : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b →
    C.Pairwise (fun x y => x.2 ≤ y.1)
  | _, _, [], _ => List.Pairwise.nil
  | _, _, _ :: _, ⟨_, _, h3⟩ =>
    List.pairwise_cons.2 ⟨fun y hy => (chain_mem h3 y hy).1, chain_pw h3⟩
theorem chain_append : ∀ {a c b : ℕ} {C D : List (ℕ × ℕ)}, IsChain a C c → IsChain c D b →
    IsChain a (C ++ D) b
  | _, _, _, [], _, h1, h2 => by rw [show (_ : ℕ) = _ from h1]; exact h2
  | _, _, _, _ :: _, _, ⟨h1, h2, h3⟩, hD => ⟨h1, h2, chain_append h3 hD⟩
theorem chain_disj {a b : ℕ} {C : List (ℕ × ℕ)} (h : IsChain a C b) {Q1 Q2 : ℕ × ℕ}
    (h1 : Q1 ∈ C) (h2 : Q2 ∈ C) (hne : Q1 ≠ Q2) : Q1.2 ≤ Q2.1 ∨ Q2.2 ≤ Q1.1 :=
  pw_forall (R := fun x y : ℕ × ℕ => x.2 ≤ y.1 ∨ y.2 ≤ x.1) (fun _ _ h => h.symm)
    ((chain_pw h).imp Or.inl) Q1 h1 Q2 h2 hne
theorem chain_nodup {a b : ℕ} {C : List (ℕ × ℕ)} (h : IsChain a C b) : C.Nodup := by
  refine (chain_pw h).imp_of_mem ?_
  intro x y hx _ hxy heq
  subst heq
  have := (chain_mem h x hx).2.1
  omega
theorem ins_unique (jd : List (ℕ × ℕ × ℕ)) {a b : ℕ} {C : List (ℕ × ℕ)} (h : IsChain a C b)
    {Q1 Q2 : ℕ × ℕ} (h1 : Q1 ∈ C) (h2 : Q2 ∈ C) {e : ℕ × ℕ} (hp : 0 < pj jd e.1)
    (i1 : Ins jd e Q1) (i2 : Ins jd e Q2) : Q1 = Q2 := by
  by_contra hne
  obtain ⟨a1, a2⟩ := i1
  obtain ⟨b1, b2⟩ := i2
  simp only [finT] at a2 b2
  rcases chain_disj h h1 h2 hne with h | h <;> omega
theorem ins_disj (jd : List (ℕ × ℕ × ℕ)) {a b : ℕ} {C : List (ℕ × ℕ)} (h : IsChain a C b)
    {Q1 Q2 : ℕ × ℕ} (h1 : Q1 ∈ C) (h2 : Q2 ∈ C) (hne : Q1 ≠ Q2) {e f : ℕ × ℕ}
    (i1 : Ins jd e Q1) (i2 : Ins jd f Q2) : Disj jd e f := by
  obtain ⟨a1, a2⟩ := i1
  obtain ⟨b1, b2⟩ := i2
  rcases chain_disj h h1 h2 hne with h | h
  · left; omega
  · right; omega
theorem chain_cover : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b → ∀ {s f : ℕ}, a ≤ s → s < f →
    f ≤ b → (∃ Q ∈ C, Q.1 ≤ s ∧ f ≤ Q.2) ∨ ∃ c ∈ (C.map Prod.snd).dropLast, s < c ∧ c < f
  | _, _, [], h, _, _, h1, h2, h3 => by simp only [IsChain] at h; omega
  | _, _, Q :: C, ⟨h1, h2, h3⟩, s, f, hs, hsf, hf => by
    by_cases hQ : f ≤ Q.2
    · exact Or.inl ⟨Q, List.mem_cons_self, by omega, hQ⟩
    · by_cases hs2 : s < Q.2
      · right
        have hC : C ≠ [] := by
          rintro rfl; simp only [IsChain] at h3; omega
        refine ⟨Q.2, ?_, hs2, by omega⟩
        rw [List.map_cons, List.dropLast_cons_of_ne_nil (by simpa using hC)]
        exact List.mem_cons_self
      · rcases chain_cover h3 (s := s) (f := f) (by omega) hsf hf with ⟨Q', hQ', h⟩ | ⟨c, hc, h⟩
        · exact Or.inl ⟨Q', List.mem_cons_of_mem _ hQ', h⟩
        · right
          refine ⟨c, ?_, h⟩
          have hne : C.map Prod.snd ≠ [] := by
            intro h0; rw [h0] at hc; simp at hc
          rw [List.map_cons, List.dropLast_cons_of_ne_nil hne]
          exact List.mem_cons_of_mem _ hc
theorem pts_pairwise : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b →
    (a :: C.map Prod.snd).Pairwise (· < ·)
  | _, _, [], _ => by simp
  | _, _, Q :: C, ⟨h1, h2, h3⟩ => by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, pts_pairwise h3⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hx
      have := chain_mem h3 Q' hQ'; omega
theorem pts_last : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b →
    (a :: C.map Prod.snd).getLast? = some b
  | _, _, [], h => by simp only [IsChain] at h; simp [h]
  | _, _, Q :: C, ⟨_, _, h3⟩ => by
    rw [List.map_cons, List.getLast?_cons_cons]; exact pts_last h3
theorem pts_valid {L : ℕ} {C : List (ℕ × ℕ)} (h : IsChain 0 C L) :
    Struct.ValidPts L (0 :: C.map Prod.snd) :=
  ⟨pts_pairwise h, rfl, pts_last h⟩
theorem pts_getD : ∀ {a b : ℕ} {C : List (ℕ × ℕ)}, IsChain a C b → ∀ i (hi : i < C.length),
    (a :: C.map Prod.snd).getD i 0 = C[i].1 ∧ (a :: C.map Prod.snd).getD (i + 1) 0 = C[i].2
  | _, _, [], _, i, hi => by simp at hi
  | _, _, Q :: C, ⟨h1, h2, h3⟩, i, hi => by
    cases i with
    | zero => simp [h1]
    | succ i =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      have := pts_getD h3 i (by simpa using hi)
      simpa using this
structure ChunkOK (jd : List (ℕ × ℕ × ℕ)) (c c' : ℕ) (out : List (ℕ × ℕ)) : Prop where
  srt : Srt jd out
  ne : out ≠ []
  bnd : ∀ e ∈ out, c ≤ e.2 ∧ finT jd e ≤ c' ∧ 0 < pj jd e.1
section chunk
variable (jd : List (ℕ × ℕ × ℕ)) (cs : ℕ)
theorem chunkF_succ (f c c' : ℕ) (out : List (ℕ × ℕ)) :
    chunkF jd cs (f + 1) c c' out = if cs < out.length ∧ 0 < cs then
      (c, finT jd (out.getD (cs - 1) (0, 0))) ::
        chunkF jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs)
    else [(c, c')] := rfl
theorem chunkOK_lt {c c' : ℕ} {out : List (ℕ × ℕ)} (h : ChunkOK jd c c' out) : c < c' := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h.ne
  obtain ⟨h1, h2, h3⟩ := h.bnd e he
  simp only [finT] at h2; omega
theorem chunk_cut {c c' : ℕ} {out : List (ℕ × ℕ)} (h : ChunkOK jd c c' out)
    (hlt : cs < out.length) (hcs : 0 < cs) :
    c < finT jd (out.getD (cs - 1) (0, 0)) ∧
    ChunkOK jd (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs) ∧
    (∀ e ∈ out.take cs, finT jd e ≤ finT jd (out.getD (cs - 1) (0, 0))) ∧
    (∀ e ∈ out.drop cs, finT jd (out.getD (cs - 1) (0, 0)) < finT jd e) := by
  have hi : cs - 1 < out.length := by omega
  rw [List.getD_eq_getElem _ _ hi]
  have hsrt := List.pairwise_iff_getElem.1 h.srt
  have hdrop : ∀ e ∈ out.drop cs, finT jd out[cs - 1] ≤ e.2 := by
    intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_drop]
    simp only [List.length_drop] at ht
    exact hsrt _ _ hi (by omega) (by omega)
  have hg := h.bnd _ (List.getElem_mem hi)
  refine ⟨?_, ⟨h.srt.sublist (List.drop_sublist _ _), ?_, ?_⟩, ?_, ?_⟩
  · simp only [finT] at hg ⊢; omega
  · intro h0; rw [List.drop_eq_nil_iff] at h0; omega
  · intro e he
    obtain ⟨-, h2, h3⟩ := h.bnd e (List.mem_of_mem_drop he)
    exact ⟨hdrop e he, h2, h3⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take]
    simp only [List.length_take] at ht
    rcases Nat.lt_or_ge t (cs - 1) with htc | htc
    · have h1 := hsrt t (cs - 1) (by omega) hi htc
      have h2 := (h.bnd _ (List.getElem_mem hi)).2.2
      simp only [finT] at h1 ⊢; omega
    · have : t = cs - 1 := by omega
      subst this; exact le_rfl
  · intro e he
    have h1 := hdrop e he
    have h2 := (h.bnd e (List.mem_of_mem_drop he)).2.2
    simp only [finT] at h1 ⊢; omega
theorem chunk_chain (hcs : 0 < cs) : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)), ChunkOK jd c c' out →
    IsChain c (chunkF jd cs f c c' out) c'
  | 0, c, c', out, h => ⟨rfl, chunkOK_lt jd h, rfl⟩
  | f + 1, c, c', out, h => by
    rw [chunkF_succ]
    split_ifs with hc
    · obtain ⟨h1, h2, -, -⟩ := chunk_cut jd cs h hc.1 hcs
      exact ⟨rfl, h1, chunk_chain hcs f _ c' _ h2⟩
    · exact ⟨rfl, chunkOK_lt jd h, rfl⟩
theorem chunk_ne : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)), chunkF jd cs f c c' out ≠ []
  | 0, _, _, _ => by simp [chunkF]
  | f + 1, c, c', out => by
    rw [chunkF_succ]; split_ifs <;> simp
theorem chunk_len (hcs : 0 < cs) : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)), ChunkOK jd c c' out →
    cs * ((chunkF jd cs f c c' out).length - 1) ≤ out.length
  | 0, c, c', out, h => by simp [chunkF]
  | f + 1, c, c', out, h => by
    rw [chunkF_succ]
    split_ifs with hc
    · obtain ⟨-, h2, -, -⟩ := chunk_cut jd cs h hc.1 hcs
      have ih := chunk_len hcs f _ c' _ h2
      have hne := chunk_ne jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs)
      have hpos : 0 < (chunkF jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs)).length :=
        List.length_pos_of_ne_nil hne
      simp only [List.length_cons, List.length_drop, Nat.add_sub_cancel] at ih ⊢
      have : cs * (chunkF jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (List.drop cs out)).length
          = cs * ((chunkF jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c'
            (List.drop cs out)).length - 1) + cs := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel]
        exact Nat.le_mul_of_pos_right _ hpos
      omega
    · simp
theorem chunk_cover : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)), ChunkOK jd c c' out → 0 < cs →
    ∀ e ∈ out, ∃ P ∈ chunkF jd cs f c c' out, Ins jd e P
  | 0, c, c', out, h, _, e, he => ⟨(c, c'), by simp [chunkF], (h.bnd e he).1, (h.bnd e he).2.1⟩
  | f + 1, c, c', out, h, hcs, e, he => by
    rw [chunkF_succ]
    split_ifs with hc
    · obtain ⟨-, h2, h3, -⟩ := chunk_cut jd cs h hc.1 hcs
      rw [← List.take_append_drop cs out, List.mem_append] at he
      rcases he with he | he
      · exact ⟨_, List.mem_cons_self, (h.bnd e (List.mem_of_mem_take he)).1, h3 e he⟩
      · obtain ⟨P, hP, hi⟩ := chunk_cover f _ c' _ h2 hcs e he
        exact ⟨P, List.mem_cons_of_mem _ hP, hi⟩
    · exact ⟨(c, c'), by simp, (h.bnd e he).1, (h.bnd e he).2.1⟩
theorem chunk_count (hcs : 0 < cs) : ∀ (f c c' : ℕ) (out : List (ℕ × ℕ)), ChunkOK jd c c' out →
    out.length ≤ f → ∀ P ∈ chunkF jd cs f c c' out,
      (out.filter fun g => decide (P.1 < finT jd g ∧ finT jd g ≤ P.2)).length ≤ cs
  | 0, c, c', out, h, hf, P, hP => by
    have : out = [] := List.length_eq_zero_iff.1 (by omega)
    exact absurd this h.ne
  | f + 1, c, c', out, h, hf, P, hP => by
    rw [chunkF_succ] at hP
    split_ifs at hP with hc
    · obtain ⟨-, h2, h3, h4⟩ := chunk_cut jd cs h hc.1 hcs
      rw [← List.take_append_drop cs out, List.filter_append, List.length_append]
      rcases List.mem_cons.1 hP with rfl | hP
      · have : ((out.drop cs).filter fun g => decide ((c, finT jd (out.getD (cs - 1) (0, 0))).1 <
            finT jd g ∧ finT jd g ≤ (c, finT jd (out.getD (cs - 1) (0, 0))).2)).length = 0 := by
          apply len_filter_false
          intro g hg
          have := h4 g hg
          simp only [decide_eq_false_iff_not, not_and, not_le]
          intro _; exact this
        rw [this, Nat.add_zero]
        exact le_trans (List.length_filter_le _ _) (by simp)
      · have hchain := chunk_chain jd cs hcs f _ c' _ h2
        have hP1 := (chain_mem hchain P hP).1
        have : ((out.take cs).filter fun g => decide (P.1 < finT jd g ∧ finT jd g ≤ P.2)).length
            = 0 := by
          apply len_filter_false
          intro g hg
          have := h3 g hg
          simp only [decide_eq_false_iff_not, not_and, not_le]
          intro h'; omega
        rw [this, Nat.zero_add]
        exact chunk_count hcs f _ c' _ h2 (by simp only [List.length_drop]; omega) P hP
    · simp only [List.mem_singleton] at hP
      subst hP
      refine le_trans (List.length_filter_le _ _) ?_
      by_contra hlt
      exact hc ⟨by omega, hcs⟩
end chunk
end CoordBoundaries.Throughput.StructCOR
end
section
namespace CoordBoundaries.Throughput.StructCOR
def VA (jd : List (ℕ × ℕ × ℕ)) (A : List ℕ) : Prop :=
  A.Nodup ∧ ∀ j ∈ A, j < jd.length ∧ 0 < pj jd j
def gOut (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (A : List ℕ) (Q : ℕ × ℕ) : List (ℕ × ℕ) :=
  greedyRun m T jd A.length A Q.1 Q.2
def remA (A : List ℕ) (out : List (ℕ × ℕ)) : List ℕ :=
  A.filter fun j => decide (j ∉ out.map Prod.fst)
theorem map_fst_tag (L : List (ℕ × ℕ)) (t : Bool) : (L.map fun B => (B, t)).map Prod.fst = L := by
  induction L <;> simp_all
section ib
variable (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (θ cs : ℕ)
theorem ib_nil (A : List ℕ) : iterBlocks m T jd θ cs [] A = ([], []) := rfl
theorem ib_cons (Q : ℕ × ℕ) (bs : List (ℕ × ℕ)) (A : List ℕ) :
    iterBlocks m T jd θ cs (Q :: bs) A =
      if θ < (gOut m T jd A Q).length then
        ((chunkF jd cs (gOut m T jd A Q).length Q.1 Q.2 (gOut m T jd A Q)).map (fun B => (B, true))
          ++ (iterBlocks m T jd θ cs bs (remA A (gOut m T jd A Q))).1,
         gOut m T jd A Q ++ (iterBlocks m T jd θ cs bs (remA A (gOut m T jd A Q))).2)
      else ((Q, false) :: (iterBlocks m T jd θ cs bs A).1, (iterBlocks m T jd θ cs bs A).2) := rfl
theorem gOut_mem {A : List ℕ} {Q : ℕ × ℕ} :
    ∀ e ∈ gOut m T jd A Q, e.1 ∈ A ∧ Q.1 ≤ e.2 ∧ finT jd e ≤ Q.2 ∧ Fits m T jd e :=
  greedy_mem m T jd _ A Q.1 Q.2
theorem gOut_ok {A : List ℕ} {Q : ℕ × ℕ} (hA : VA jd A) (hne : gOut m T jd A Q ≠ []) :
    ChunkOK jd Q.1 Q.2 (gOut m T jd A Q) := by
  refine ⟨greedy_srt m T jd _ A Q.1 Q.2, hne, fun e he => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := gOut_mem m T jd e he
  exact ⟨h2, h3, (hA.2 _ h1).2⟩
theorem remA_VA {A : List ℕ} (hA : VA jd A) (out : List (ℕ × ℕ)) : VA jd (remA A out) :=
  ⟨hA.1.sublist List.filter_sublist, fun j hj => hA.2 j (List.mem_of_mem_filter hj)⟩
theorem mem_remA {A : List ℕ} {out : List (ℕ × ℕ)} {j : ℕ} :
    j ∈ remA A out ↔ j ∈ A ∧ j ∉ out.map Prod.fst := by
  simp [remA]
theorem ne_of_lt_len {θ : ℕ} {L : List (ℕ × ℕ)} (h : θ < L.length) : L ≠ [] := by
  rintro rfl; simp at h
theorem blk_true (hcs : 0 < cs) {A : List ℕ} {Q : ℕ × ℕ} (hA : VA jd A)
    (hne : gOut m T jd A Q ≠ []) {opt : List (ℕ × ℕ)} (hopt : Feas m T jd opt) :
    ∀ P ∈ chunkF jd cs (gOut m T jd A Q).length Q.1 Q.2 (gOut m T jd A Q),
      (opt.filter fun l => decide (l.1 ∈ A ∧ l.1 ∉ (gOut m T jd A Q).map Prod.fst ∧ Ins jd l P)).length
        ≤ cs := by
  intro P hP
  have hok := gOut_ok m T jd hA hne
  have hch := chunk_chain jd cs hcs (gOut m T jd A Q).length _ _ _ hok
  have hPQ := chain_mem hch P hP
  have hcnt := chunk_count jd cs hcs _ _ _ _ hok le_rfl P hP
  refine le_trans (count_pts jd _ (((gOut m T jd A Q).filter fun g =>
    decide (P.1 < finT jd g ∧ finT jd g ≤ P.2)).map (finT jd)) ?_ ?_ ?_) (by simpa using hcnt)
  · exact (List.Nodup.of_map _ hopt.nodup).sublist List.filter_sublist
  · exact hopt.disj.sublist List.filter_sublist
  · intro l hl
    rw [List.mem_filter, decide_eq_true_eq] at hl
    obtain ⟨hlo, hlA, hln, hins⟩ := hl
    obtain ⟨i1, i2⟩ := hins
    simp only [finT] at i2
    obtain ⟨g, hg, hg1, hg2⟩ := greedy_charge m T jd _ A Q.1 Q.2 l.1 l.2 hlA le_rfl hln
      (hopt.ok l hlo).1 (by omega) (by omega)
    refine ⟨finT jd g, List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, ?_⟩, rfl⟩, hg1, hg2⟩
    simp only [decide_eq_true_eq]; omega
theorem blk_false {A : List ℕ} {Q : ℕ × ℕ} {opt : List (ℕ × ℕ)} (hopt : Feas m T jd opt) :
    (opt.filter fun l => decide (l.1 ∈ A ∧ Ins jd l Q)).length ≤ 2 * (gOut m T jd A Q).length := by
  have hsplit := len_filter_or (L := opt) (p := fun l => decide (l.1 ∈ A ∧ Ins jd l Q))
    (q := fun l => decide (l.1 ∈ A ∧ l.1 ∉ (gOut m T jd A Q).map Prod.fst ∧ Ins jd l Q))
    (r := fun l => decide (l.1 ∈ (gOut m T jd A Q).map Prod.fst)) (by
      intro l _ h
      simp only [decide_eq_true_eq] at h ⊢
      by_cases hl : l.1 ∈ (gOut m T jd A Q).map Prod.fst
      · exact Or.inr hl
      · exact Or.inl ⟨h.1, hl, h.2⟩)
  have h1 : (opt.filter fun l => decide (l.1 ∈ A ∧ l.1 ∉ (gOut m T jd A Q).map Prod.fst ∧
      Ins jd l Q)).length ≤ (gOut m T jd A Q).length := by
    refine le_trans (count_pts jd _ ((gOut m T jd A Q).map (finT jd)) ?_ ?_ ?_) (by simp)
    · exact (List.Nodup.of_map _ hopt.nodup).sublist List.filter_sublist
    · exact hopt.disj.sublist List.filter_sublist
    · intro l hl
      rw [List.mem_filter, decide_eq_true_eq] at hl
      obtain ⟨hlo, hlA, hln, hins⟩ := hl
      obtain ⟨i1, i2⟩ := hins
      simp only [finT] at i2
      obtain ⟨g, hg, hg1, hg2⟩ := greedy_charge m T jd _ A Q.1 Q.2 l.1 l.2 hlA le_rfl hln
        (hopt.ok l hlo).1 (by omega) (by omega)
      exact ⟨finT jd g, List.mem_map.2 ⟨g, hg, rfl⟩, hg1, hg2⟩
  have h2 : (opt.filter fun l => decide (l.1 ∈ (gOut m T jd A Q).map Prod.fst)).length ≤
      (gOut m T jd A Q).length := by
    refine le_trans (count_jobs opt hopt.nodup ((gOut m T jd A Q).map Prod.fst) _ ?_) (by simp)
    intro l _ h; simpa using h
  omega
theorem ib_chain (hcs : 0 < cs) : ∀ (bs : List (ℕ × ℕ)) (a b : ℕ) (A : List ℕ), VA jd A →
    IsChain a bs b → IsChain a ((iterBlocks m T jd θ cs bs A).1.map Prod.fst) b
  | [], a, b, A, _, h => by simpa [ib_nil] using h
  | Q :: bs, a, b, A, hA, ⟨h1, h2, h3⟩ => by
    subst h1
    rw [ib_cons]
    split_ifs with hθ
    · rw [List.map_append, map_fst_tag]
      have hc := chunk_chain jd cs hcs (gOut m T jd A Q).length _ _ _ (gOut_ok m T jd hA (ne_of_lt_len hθ))
      exact chain_append hc (ib_chain hcs bs Q.2 b _ (remA_VA jd hA _) h3)
    · exact ⟨rfl, h2, ib_chain hcs bs Q.2 b A hA h3⟩
theorem ib_refine (hcs : 0 < cs) : ∀ (bs : List (ℕ × ℕ)) (A : List ℕ), VA jd A →
    ∀ Q' ∈ (iterBlocks m T jd θ cs bs A).1, ∃ Q ∈ bs, Q.1 ≤ Q'.1.1 ∧ Q'.1.2 ≤ Q.2
  | [], A, _, Q', hQ' => by simp [ib_nil] at hQ'
  | Q :: bs, A, hA, Q', hQ' => by
    rw [ib_cons] at hQ'
    split_ifs at hQ' with hθ
    · rcases List.mem_append.1 hQ' with h | h
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
        have hc := chunk_chain jd cs hcs (gOut m T jd A Q).length _ _ _ (gOut_ok m T jd hA (ne_of_lt_len hθ))
        have := chain_mem hc P hP
        exact ⟨Q, List.mem_cons_self, this.1, this.2.2⟩
      · obtain ⟨Q0, hQ0, h'⟩ := ib_refine hcs bs _ (remA_VA jd hA _) Q' h
        exact ⟨Q0, List.mem_cons_of_mem _ hQ0, h'⟩
    · rcases List.mem_cons.1 hQ' with rfl | h
      · exact ⟨Q, List.mem_cons_self, le_rfl, le_rfl⟩
      · obtain ⟨Q0, hQ0, h'⟩ := ib_refine hcs bs A hA Q' h
        exact ⟨Q0, List.mem_cons_of_mem _ hQ0, h'⟩
theorem ib_S (hcs : 0 < cs) : ∀ (bs : List (ℕ × ℕ)) (a b : ℕ) (A : List ℕ), VA jd A →
    IsChain a bs b →
    Feas m T jd (iterBlocks m T jd θ cs bs A).2 ∧
    (∀ e ∈ (iterBlocks m T jd θ cs bs A).2, e.1 ∈ A) ∧
    (∀ e ∈ (iterBlocks m T jd θ cs bs A).2,
      ∃ Q' ∈ (iterBlocks m T jd θ cs bs A).1, Q'.2 = true ∧ Ins jd e Q'.1) ∧
    (∀ e ∈ (iterBlocks m T jd θ cs bs A).2, a ≤ e.2)
  | [], a, b, A, _, _ => by simp only [ib_nil]; exact ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, by simp⟩
  | Q :: bs, a, b, A, hA, ⟨h1, h2, h3⟩ => by
    rw [ib_cons]
    split_ifs with hθ
    · obtain ⟨F, Sm, Si, Sa⟩ := ib_S hcs bs Q.2 b _ (remA_VA jd hA _) h3
      have hok := gOut_ok m T jd hA (ne_of_lt_len hθ)
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨greedy_nodup m T jd _ A Q.1 Q.2 hA.1, F.nodup, ?_⟩
        intro x hx y hy hxy
        subst hxy
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact (mem_remA.1 (Sm e he)).2 hx
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨g1, -, -, g4⟩ := gOut_mem m T jd e he
          exact ⟨g4, hA.2 _ g1⟩
        · exact F.ok e he
      · rw [List.pairwise_append]
        refine ⟨(greedy_srt m T jd _ A Q.1 Q.2).imp Or.inl, F.disj, ?_⟩
        intro e he f hf
        left
        have := (gOut_mem m T jd e he).2.2.1
        have := Sa f hf
        omega
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact (gOut_mem m T jd e he).1
        · exact (mem_remA.1 (Sm e he)).1
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨P, hP, hi⟩ := chunk_cover jd cs (gOut m T jd A Q).length _ _ _ hok hcs e he
          exact ⟨(P, true), List.mem_append_left _ (List.mem_map.2 ⟨P, hP, rfl⟩), rfl, hi⟩
        · obtain ⟨Q', hQ', ht, hi⟩ := Si e he
          exact ⟨Q', List.mem_append_right _ hQ', ht, hi⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · have := (gOut_mem m T jd e he).2.1; omega
        · have := Sa e he; omega
    · obtain ⟨F, Sm, Si, Sa⟩ := ib_S hcs bs Q.2 b A hA h3
      refine ⟨F, Sm, ?_, ?_⟩
      · intro e he
        obtain ⟨Q', hQ', ht, hi⟩ := Si e he
        exact ⟨Q', List.mem_cons_of_mem _ hQ', ht, hi⟩
      · intro e he; have := Sa e he; omega
theorem ib_count (hcs : 0 < cs) : ∀ (bs : List (ℕ × ℕ)) (A : List ℕ), VA jd A →
    cs * (iterBlocks m T jd θ cs bs A).1.length ≤
      cs * bs.length + (iterBlocks m T jd θ cs bs A).2.length ∧
    bs.length ≤ (iterBlocks m T jd θ cs bs A).1.length
  | [], A, _ => by simp [ib_nil]
  | Q :: bs, A, hA => by
    rw [ib_cons]
    split_ifs with hθ
    · obtain ⟨i1, i2⟩ := ib_count hcs bs _ (remA_VA jd hA (gOut m T jd A Q))
      have hok := gOut_ok m T jd hA (ne_of_lt_len hθ)
      have hl := chunk_len jd cs hcs (gOut m T jd A Q).length _ _ _ hok
      have hpos := List.length_pos_of_ne_nil (chunk_ne jd cs (gOut m T jd A Q).length Q.1 Q.2
        (gOut m T jd A Q))
      simp only [List.length_append, List.length_map, List.length_cons]
      have : cs * (chunkF jd cs (gOut m T jd A Q).length Q.1 Q.2 (gOut m T jd A Q)).length =
          cs * ((chunkF jd cs (gOut m T jd A Q).length Q.1 Q.2 (gOut m T jd A Q)).length - 1) + cs := by
        rw [Nat.mul_sub_one, Nat.sub_add_cancel]; exact Nat.le_mul_of_pos_right _ hpos
      constructor
      · rw [Nat.mul_add, Nat.mul_add, this]; omega
      · omega
    · obtain ⟨i1, i2⟩ := ib_count hcs bs A hA
      simp only [List.length_cons]
      constructor
      · rw [Nat.mul_add, Nat.mul_add]; omega
      · omega
theorem ib_cap (hcs : 0 < cs) : ∀ (bs : List (ℕ × ℕ)) (a b : ℕ) (A : List ℕ), VA jd A →
    IsChain a bs b → ∀ Q' ∈ (iterBlocks m T jd θ cs bs A).1, Q'.2 = true →
      ((iterBlocks m T jd θ cs bs A).2.filter fun e => decide (Ins jd e Q'.1)).length ≤ cs
  | [], _, _, _, _, _, Q', hQ', _ => by simp [ib_nil] at hQ'
  | Q :: bs, a, b, A, hA, ⟨h1, h2, h3⟩, Q', hQ', ht => by
    rw [ib_cons] at hQ' ⊢
    split_ifs at hQ' ⊢ with hθ
    · have hok := gOut_ok m T jd hA (ne_of_lt_len hθ)
      have hrc := ib_chain m T jd θ cs hcs bs Q.2 b _ (remA_VA jd hA (gOut m T jd A Q)) h3
      obtain ⟨F, -, -, Sa⟩ := ib_S m T jd θ cs hcs bs Q.2 b _ (remA_VA jd hA (gOut m T jd A Q)) h3
      rw [List.filter_append, List.length_append]
      rcases List.mem_append.1 hQ' with h | h
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
        have hc := chunk_chain jd cs hcs (gOut m T jd A Q).length _ _ _ hok
        have hPQ := chain_mem hc P hP
        have hz : ((iterBlocks m T jd θ cs bs (remA A (gOut m T jd A Q))).2.filter
            fun e => decide (Ins jd e P)).length = 0 := by
          apply len_filter_false
          intro e he
          have := Sa e he
          have hp := (F.ok e he).2.2
          rw [decide_eq_false_iff_not]
          rintro ⟨i1, i2⟩
          simp only [finT] at i2
          omega
        rw [hz, Nat.add_zero]
        refine le_trans (len_filter_mono ?_) (chunk_count jd cs hcs _ _ _ _ hok le_rfl P hP)
        intro e he h
        rw [decide_eq_true_eq] at h ⊢
        dsimp only at h ⊢
        obtain ⟨i1, i2⟩ := h
        have := hok.bnd e he
        simp only [finT] at i2 this ⊢
        omega
      · obtain ⟨Q'', hQ''⟩ := Q'
        have hz : ((gOut m T jd A Q).filter fun e => decide (Ins jd e Q'')).length = 0 := by
          apply len_filter_false
          intro e he
          have hm := chain_mem hrc Q'' (List.mem_map.2 ⟨_, h, rfl⟩)
          have := hok.bnd e he
          rw [decide_eq_false_iff_not]
          rintro ⟨i1, i2⟩
          simp only [finT] at i2 this
          omega
        rw [hz, Nat.zero_add]
        exact ib_cap hcs bs Q.2 b _ (remA_VA jd hA _) h3 _ h ht
    · rcases List.mem_cons.1 hQ' with rfl | h
      · simp at ht
      · exact ib_cap hcs bs Q.2 b A hA h3 Q' h ht
theorem ib_charge (hcs : 0 < cs) (hθ : θ ≤ cs) {opt : List (ℕ × ℕ)} (hopt : Feas m T jd opt) :
    ∀ (bs : List (ℕ × ℕ)) (A : List ℕ), VA jd A → ∀ Q' ∈ (iterBlocks m T jd θ cs bs A).1,
      (opt.filter fun l => decide (l.1 ∈ A ∧ l.1 ∉ (iterBlocks m T jd θ cs bs A).2.map Prod.fst ∧
        Ins jd l Q'.1)).length ≤ 2 * cs
  | [], _, _, Q', hQ' => by simp [ib_nil] at hQ'
  | Q :: bs, A, hA, Q', hQ' => by
    rw [ib_cons] at hQ' ⊢
    split_ifs at hQ' ⊢ with hθ'
    · rcases List.mem_append.1 hQ' with h | h
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
        refine le_trans (len_filter_mono ?_) (le_trans (blk_true m T jd cs hcs hA
          (ne_of_lt_len hθ') hopt P hP) (by omega))
        intro l _ hl
        simp only [decide_eq_true_eq, List.map_append, List.mem_append, not_or] at hl ⊢
        exact ⟨hl.1, hl.2.1.1, hl.2.2⟩
      · refine le_trans (len_filter_mono ?_) (ib_charge hcs hθ hopt bs _ (remA_VA jd hA _) Q' h)
        intro l _ hl
        simp only [decide_eq_true_eq, List.map_append, List.mem_append, not_or] at hl ⊢
        exact ⟨mem_remA.2 ⟨hl.1, hl.2.1.1⟩, hl.2.1.2, hl.2.2⟩
    · rcases List.mem_cons.1 hQ' with rfl | h
      · refine le_trans (len_filter_mono ?_) (le_trans (blk_false m T jd (A := A) (Q := Q) hopt)
          (by omega))
        intro l _ hl
        simp only [decide_eq_true_eq] at hl ⊢
        exact ⟨hl.1, hl.2.2⟩
      · exact ib_charge hcs hθ hopt bs A hA Q' h
theorem ib_D (hcs : 0 < cs) (opt : List (ℕ × ℕ)) (Pb : ℕ × ℕ → Bool) (M : ℕ) :
    ∀ (bs : List (ℕ × ℕ)) (A : List ℕ), VA jd A →
    (∀ Q ∈ bs, (opt.filter fun l => Pb l && decide (Ins jd l Q)).length ≤ M) →
    (θ + 1) * (opt.filter fun l => Pb l && decide (∃ Q' ∈ (iterBlocks m T jd θ cs bs A).1,
      Q'.2 = true ∧ Ins jd l Q'.1)).length ≤ M * (iterBlocks m T jd θ cs bs A).2.length
  | [], _, _, _ => by simp [ib_nil]
  | Q :: bs, A, hA, hM => by
    rw [ib_cons]
    split_ifs with hθ'
    · have ih := ib_D hcs opt Pb M bs _ (remA_VA jd hA (gOut m T jd A Q))
        (fun Q0 hQ0 => hM Q0 (List.mem_cons_of_mem _ hQ0))
      have hok := gOut_ok m T jd hA (ne_of_lt_len hθ')
      have hc := chunk_chain jd cs hcs (gOut m T jd A Q).length _ _ _ hok
      have hsplit := len_filter_or (L := opt)
        (p := fun l => Pb l && decide (∃ Q' ∈ (List.map (fun B => (B, true))
          (chunkF jd cs (gOut m T jd A Q).length Q.1 Q.2 (gOut m T jd A Q)) ++
            (iterBlocks m T jd θ cs bs (remA A (gOut m T jd A Q))).1), Q'.2 = true ∧ Ins jd l Q'.1))
        (q := fun l => Pb l && decide (Ins jd l Q))
        (r := fun l => Pb l && decide (∃ Q' ∈ (iterBlocks m T jd θ cs bs
          (remA A (gOut m T jd A Q))).1, Q'.2 = true ∧ Ins jd l Q'.1)) (by
          intro l _ hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
          obtain ⟨hp, Q', hQ', ht, hi⟩ := hl
          rcases List.mem_append.1 hQ' with h | h
          · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
            have := chain_mem hc P hP
            left
            exact ⟨hp, by have := hi.1; dsimp only at this ⊢; omega,
              by have := hi.2; dsimp only at this ⊢; omega⟩
          · exact Or.inr ⟨hp, Q', h, ht, hi⟩)
      have hx := hM Q List.mem_cons_self
      have h1 : (θ + 1) * (opt.filter fun l => Pb l && decide (Ins jd l Q)).length ≤
          M * (gOut m T jd A Q).length := by
        rw [mul_comm M]; exact Nat.mul_le_mul hθ' hx
      have h2 := Nat.mul_le_mul_left (θ + 1) hsplit
      dsimp only
      rw [List.length_append, Nat.mul_add]
      rw [Nat.mul_add] at h2
      omega
    · refine le_trans (Nat.mul_le_mul_left _ (len_filter_mono ?_))
        (ib_D hcs opt Pb M bs A hA (fun Q0 hQ0 => hM Q0 (List.mem_cons_of_mem _ hQ0)))
      intro l _ hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at hl ⊢
      obtain ⟨hp, Q', hQ', ht, hi⟩ := hl
      rcases hQ' with rfl | h
      · simp at ht
      · exact ⟨hp, Q', h, ht, hi⟩
end ib
end CoordBoundaries.Throughput.StructCOR
end
section
namespace CoordBoundaries.Throughput.StructCOR
structure Hyp (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) (opt : List (ℕ × ℕ)) : Prop where
  hk : 2 ≤ k
  hmT : 0 < m * T
  hp : ∀ j < jd.length, 0 < pj jd j
  hd : ∀ j < jd.length, dj jd j ≤ T
  hopt : Feas m T jd opt
  hmax : ∀ L, Feas m T jd L → L.length ≤ opt.length
def Bd (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Bd k i + 2 * k ^ (i + 3)
theorem Bd_le {k : ℕ} (hk : 2 ≤ k) : ∀ i, Bd k i + 4 * k ^ 2 ≤ 4 * k ^ (i + 2)
  | 0 => by simp [Bd]
  | i + 1 => by
    have ih := Bd_le hk i
    simp only [Bd]
    have : 4 * k ^ (i + 2) ≤ 2 * k ^ (i + 3) := by
      rw [pow_succ k (i + 2)]
      have := Nat.mul_le_mul_left (k ^ (i + 2)) hk
      nlinarith
    rw [show i + 1 + 2 = i + 3 from rfl, pow_succ k (i + 2)] at *
    omega
theorem Bd_le' {k : ℕ} (hk : 2 ≤ k) (i : ℕ) : Bd k i ≤ 4 * k ^ (i + 2) := by
  have := Bd_le hk i; omega
structure Inv (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) (opt : List (ℕ × ℕ)) (i : ℕ) : Prop where
  chain : IsChain 0 (states m T jd k i).1 (m * T)
  va : VA jd ((states m T jd k i).2.map Prod.fst)
  nest : ∀ Q ∈ (states m T jd k i).1, (opt.filter fun l =>
    decide (l.1 ∉ (states m T jd k i).2.map Prod.fst ∧ Ins jd l Q)).length ≤ Bd k i
section st
variable {m T : ℕ} {jd : List (ℕ × ℕ × ℕ)} {k : ℕ} {opt : List (ℕ × ℕ)}
theorem st_succ (i : ℕ) : states m T jd k (i + 1) =
    ((iterBlocks m T jd (thr k (i + 1)) (csz k (i + 1)) (states m T jd k i).1
      ((states m T jd k i).2.map Prod.fst)).1.map Prod.fst,
     (iterBlocks m T jd (thr k (i + 1)) (csz k (i + 1)) (states m T jd k i).1
      ((states m T jd k i).2.map Prod.fst)).2) := rfl
theorem csz_pos (H : Hyp m T jd k opt) (i : ℕ) : 0 < csz k i := by
  have := H.hk; unfold csz; positivity
theorem thr_le (i : ℕ) : thr k i ≤ csz k i := by
  unfold thr csz; split_ifs <;> omega
theorem inv_zero (H : Hyp m T jd k opt) : Inv m T jd k opt 0 := by
  refine ⟨⟨rfl, H.hmT, rfl⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [states, List.map_map]
    have : (Prod.fst ∘ fun j : ℕ => (j, 0)) = id := rfl
    rw [this, List.map_id]; exact List.nodup_range
  · intro j hj
    simp only [states, List.map_map, List.mem_map, List.mem_range, Function.comp] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    exact ⟨ha, H.hp a ha⟩
  · intro Q _
    simp only [Bd, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff,
      decide_eq_true_eq, not_and]
    intro l hl h
    exfalso; apply h
    simp only [states, List.map_map, List.mem_map, List.mem_range, Function.comp]
    exact ⟨l.1, (H.hopt.ok l hl).2.1, rfl⟩
theorem step_props (H : Hyp m T jd k opt) (i : ℕ) (hI : Inv m T jd k opt i) :
    Feas m T jd (states m T jd k (i + 1)).2 ∧
    (∀ e ∈ (states m T jd k (i + 1)).2, e.1 ∈ (states m T jd k i).2.map Prod.fst) ∧
    csz k (i + 1) * (states m T jd k (i + 1)).1.length ≤
      csz k (i + 1) * (states m T jd k i).1.length + (states m T jd k (i + 1)).2.length ∧
    (states m T jd k i).1.length ≤ (states m T jd k (i + 1)).1.length := by
  rw [st_succ]
  obtain ⟨F, Sm, -, -⟩ := ib_S m T jd (thr k (i + 1)) (csz k (i + 1)) (csz_pos H _) _ 0 (m * T) _
    hI.va hI.chain
  obtain ⟨c1, c2⟩ := ib_count m T jd (thr k (i + 1)) (csz k (i + 1)) (csz_pos H _) _ _ hI.va
  simp only [List.length_map]
  exact ⟨F, Sm, c1, c2⟩
theorem inv_succ (H : Hyp m T jd k opt) (i : ℕ) (hI : Inv m T jd k opt i) :
    Inv m T jd k opt (i + 1) := by
  have hcs := csz_pos H (i + 1)
  obtain ⟨F, Sm, -, -⟩ := step_props H i hI
  refine ⟨?_, ⟨F.nodup, fun j hj => ?_⟩, ?_⟩
  · rw [st_succ]
    exact ib_chain m T jd _ _ hcs _ 0 (m * T) _ hI.va hI.chain
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
    exact ⟨(F.ok e he).2.1, (F.ok e he).2.2⟩
  · intro Q hQ
    have hQ0 := hQ
    rw [st_succ] at hQ0
    obtain ⟨Q'', hQ'', rfl⟩ := List.mem_map.1 hQ0
    obtain ⟨Q0, hQ0m, hle1, hle2⟩ := ib_refine m T jd _ _ hcs _ _ hI.va Q'' hQ''
    have hch := ib_charge m T jd _ _ hcs (thr_le (i + 1)) H.hopt _ _ hI.va Q'' hQ''
    have hn := hI.nest Q0 hQ0m
    refine le_trans (len_filter_or (q := fun l => decide (l.1 ∉ (states m T jd k i).2.map
      Prod.fst ∧ Ins jd l Q0)) (r := fun l => decide (l.1 ∈ (states m T jd k i).2.map Prod.fst ∧
      l.1 ∉ (iterBlocks m T jd (thr k (i + 1)) (csz k (i + 1)) (states m T jd k i).1
        ((states m T jd k i).2.map Prod.fst)).2.map Prod.fst ∧ Ins jd l Q''.1)) ?_) ?_
    · intro l _ hl
      rw [st_succ] at hl
      simp only [decide_eq_true_eq] at hl ⊢
      by_cases hm : l.1 ∈ (states m T jd k i).2.map Prod.fst
      · exact Or.inr ⟨hm, hl.1, hl.2⟩
      · left
        refine ⟨hm, ?_, ?_⟩
        · have := hl.2.1; omega
        · have := hl.2.2; omega
    · have hcz : csz k (i + 1) = k ^ (i + 3) := rfl
      simp only [Bd]
      omega
theorem inv_all (H : Hyp m T jd k opt) : ∀ i, Inv m T jd k opt i
  | 0 => inv_zero H
  | i + 1 => inv_succ H i (inv_all H i)
theorem S_le (H : Hyp m T jd k opt) (i : ℕ) :
    (states m T jd k (i + 1)).2.length ≤ opt.length :=
  H.hmax _ (step_props H i (inv_all H i)).1
theorem C_bound (H : Hyp m T jd k opt) : ∀ i, ((states m T jd k i).1.length : ℝ) +
    2 * opt.length / (k : ℝ) ^ (i + 3) ≤ 1 + 2 * opt.length / (k : ℝ) ^ 3
  | 0 => by simp [states]
  | i + 1 => by
    have ih := C_bound H i
    obtain ⟨-, -, hc, -⟩ := step_props H i (inv_all H i)
    have hS := S_le H i
    have hk : (2 : ℝ) ≤ k := by exact_mod_cast H.hk
    have hkpos : (0 : ℝ) < k := by linarith
    have hpow : (0 : ℝ) < (k : ℝ) ^ (i + 3) := by positivity
    simp only [csz, show i + 1 + 2 = i + 3 from rfl] at hc
    have hc' : ((k : ℝ) ^ (i + 3)) * ((states m T jd k (i + 1)).1.length : ℝ) ≤
        (k : ℝ) ^ (i + 3) * ((states m T jd k i).1.length : ℝ) + opt.length := by
      have : ((k ^ (i + 3) * (states m T jd k (i + 1)).1.length : ℕ) : ℝ) ≤
          ((k ^ (i + 3) * (states m T jd k i).1.length + opt.length : ℕ) : ℝ) := by
        exact_mod_cast le_trans hc (by omega)
      push_cast at this; exact this
    have h1 : ((states m T jd k (i + 1)).1.length : ℝ) ≤ (states m T jd k i).1.length +
        opt.length / (k : ℝ) ^ (i + 3) := by
      rw [div_eq_mul_inv]
      have := mul_le_mul_of_nonneg_left hc' (inv_nonneg.2 hpow.le)
      rw [← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hpow.ne', one_mul] at this
      linarith
    have hx : (0 : ℝ) ≤ opt.length / (k : ℝ) ^ (i + 4) := by positivity
    have h2 : (opt.length : ℝ) / (k : ℝ) ^ (i + 3) = k * (opt.length / (k : ℝ) ^ (i + 4)) := by
      rw [pow_succ (k : ℝ) (i + 3)]; field_simp
    rw [show i + 1 + 3 = i + 4 from rfl]
    have h3 : 2 * (opt.length : ℝ) / (k : ℝ) ^ (i + 3) = 2 * (k * (opt.length / (k : ℝ) ^ (i + 4)))
      := by rw [mul_div_assoc, h2]
    have h4 : 2 * (opt.length : ℝ) / (k : ℝ) ^ (i + 4) = 2 * (opt.length / (k : ℝ) ^ (i + 4)) :=
      mul_div_assoc _ _ _
    rw [h3] at ih
    rw [h2] at h1
    rw [h4]
    nlinarith
theorem C_bound' (H : Hyp m T jd k opt) (i : ℕ) :
    ((states m T jd k i).1.length : ℝ) ≤ 1 + 2 * opt.length / (k : ℝ) ^ 3 := by
  have := C_bound H i
  have : (0 : ℝ) ≤ 2 * opt.length / (k : ℝ) ^ (i + 3) := by positivity
  linarith
theorem cross_le (H : Hyp m T jd k opt) {C : List (ℕ × ℕ)} (hC : IsChain 0 C (m * T)) :
    (opt.filter fun l => decide (¬∃ Q ∈ C, Ins jd l Q)).length ≤ C.length - 1 := by
  rw [← List.length_map Prod.snd (as := C), ← List.length_dropLast]
  refine count_pts jd _ _ ((List.Nodup.of_map _ H.hopt.nodup).sublist List.filter_sublist)
    (H.hopt.disj.sublist List.filter_sublist) ?_
  intro l hl
  rw [List.mem_filter, decide_eq_true_eq] at hl
  obtain ⟨hlo, hn⟩ := hl
  obtain ⟨⟨w, hw, h1, h2⟩, hj, hp⟩ := H.hopt.ok l hlo
  have hd := H.hd l.1 hj
  have hwT : (w + 1) * T ≤ m * T := Nat.mul_le_mul_right _ hw
  simp only [finT] at h2 ⊢
  rcases chain_cover hC (s := l.2) (f := l.2 + pj jd l.1) (Nat.zero_le _) (by omega)
    (by rw [Nat.add_mul] at hwT; omega) with ⟨Q, hQ, h⟩ | ⟨c, hc, h⟩
  · exact absurd ⟨Q, hQ, h.1, h.2⟩ hn
  · exact ⟨c, hc, h.1, h.2.le⟩
end st
end CoordBoundaries.Throughput.StructCOR
end
section
namespace CoordBoundaries.Throughput.StructCOR
theorem loss_arith (k Ω f a b c : ℝ) (hk : 12 ≤ k) (hΩ0 : 0 ≤ Ω) (h : Ω ≤ f + a + b + (c - 1))
    (ha : k * a ≤ Ω) (hb : k * b ≤ 4 * Ω) (hc : c ≤ 1 + 2 * Ω / k ^ 3) : (1 - 6 / k) * Ω ≤ f := by
  have hk0 : 0 < k := by linarith
  have h1 : 2 * Ω / k ^ 3 ≤ Ω / k := by
    rw [div_le_div_iff₀ (by positivity) hk0]
    nlinarith [mul_nonneg hΩ0 (show (0 : ℝ) ≤ k ^ 2 - 2 by nlinarith)]
  have h2 : a ≤ Ω / k := by rw [le_div_iff₀ hk0]; linarith
  have h3 : b ≤ 4 * Ω / k := by rw [le_div_iff₀ hk0]; linarith
  have h4 : (1 - 6 / k) * Ω = Ω - Ω / k - 4 * Ω / k - Ω / k := by field_simp; ring
  rw [h4]; linarith
theorem blocks_arith (k Ω f c : ℝ) (hk : 12 ≤ k) (hΩ : k ^ 3 ≤ Ω) (hf : (1 - 6 / k) * Ω ≤ f)
    (hc : c ≤ 1 + 2 * Ω / k ^ 3) : k * c ≤ 4 * f := by
  have hk0 : 0 < k := by linarith
  set x := Ω / k ^ 3 with hx
  have hΩx : Ω = k ^ 3 * x := by rw [hx]; field_simp
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have hc' : c ≤ 1 + 2 * x := by rw [hx, ← mul_div_assoc]; exact hc
  have hf' : (k ^ 3 - 6 * k ^ 2) * x ≤ f := by
    have : (1 - 6 / k) * Ω = (k ^ 3 - 6 * k ^ 2) * x := by rw [hΩx]; field_simp
    linarith
  have h1 : k * c ≤ k + 2 * k * x := by nlinarith
  have hpoly : 3 * k ≤ 4 * (k ^ 3 - 6 * k ^ 2) := by nlinarith
  have h5 : 3 * k * x ≤ 4 * (k ^ 3 - 6 * k ^ 2) * x := mul_le_mul_of_nonneg_right hpoly (by linarith)
  nlinarith
theorem feas_sub {m T : ℕ} {jd : List (ℕ × ℕ × ℕ)} {L L' : List (ℕ × ℕ)} (h : Feas m T jd L)
    (hs : L'.Sublist L) : Feas m T jd L' :=
  ⟨h.nodup.sublist (hs.map _), fun e he => h.ok e (hs.subset he), h.disj.sublist hs⟩
theorem len_le_or {α : Type} {L : List α} {q r : α → Bool} (h : ∀ x ∈ L, q x = true ∨ r x = true) :
    L.length ≤ (L.filter q).length + (L.filter r).length := by
  have := len_filter_or (L := L) (p := fun _ => true) (q := q) (r := r) (fun x hx _ => h x hx)
  rwa [List.filter_true] at this
theorem len_filter_or4 {α : Type} {L : List α} {p q1 q2 q3 q4 : α → Bool}
    (h : ∀ x ∈ L, p x = true → q1 x = true ∨ q2 x = true ∨ q3 x = true ∨ q4 x = true) :
    (L.filter p).length ≤ (L.filter q1).length + (L.filter q2).length + (L.filter q3).length +
      (L.filter q4).length := by
  have h1 := len_filter_or (L := L) (p := p) (q := q1) (r := fun x => q2 x || q3 x || q4 x) (by
    intro x hx hp
    rcases h x hx hp with h | h | h | h <;> simp [h])
  have h2 := len_filter_or (L := L) (p := fun x => q2 x || q3 x || q4 x) (q := q2)
    (r := fun x => q3 x || q4 x) (by
    intro x _ hp
    simp only [Bool.or_eq_true] at hp ⊢
    tauto)
  have h3 := len_filter_or (L := L) (p := fun x => q3 x || q4 x) (q := q3) (r := q4) (by
    intro x _ hp
    simpa only [Bool.or_eq_true] using hp)
  omega
theorem ins_mono {jd : List (ℕ × ℕ × ℕ)} {e Q Q0 : ℕ × ℕ} (h : Ins jd e Q) (h1 : Q0.1 ≤ Q.1)
    (h2 : Q.2 ≤ Q0.2) : Ins jd e Q0 := ⟨le_trans h1 h.1, le_trans h.2 h2⟩
theorem chain_ne_nil {a b : ℕ} {C : List (ℕ × ℕ)} (h : IsChain a C b) (hab : a < b) : C ≠ [] := by
  rintro rfl; simp only [IsChain] at h; omega
theorem K0_ge {k : ℕ} (hk : 2 ≤ k) {e : ℕ} (he : e ≤ k ^ 2 + 3) : 4 * k ^ e ≤ K0 k := by
  unfold K0
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
def Concl (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) (opt C : List (ℕ × ℕ)) : Prop :=
  ∃ fin : List (ℕ × ℕ), Feas m T jd fin ∧ (1 - 6 / (k : ℝ)) * opt.length ≤ fin.length ∧
    (∀ e ∈ fin, ∃ Q ∈ C, Ins jd e Q) ∧
    (∀ Q ∈ C, (fin.filter fun e => decide (Ins jd e Q)).length ≤ K0 k) ∧
    k * C.length ≤ 4 * fin.length
section fin
variable {m T : ℕ} {jd : List (ℕ × ℕ × ℕ)} {k : ℕ} {opt : List (ℕ × ℕ)}
theorem stop_cases :
    (stopIdx m T jd k = k ^ 2 + 1 ∧ ∀ i, 2 ≤ i → i ≤ k ^ 2 + 1 →
      ¬ (k - 1) * (states m T jd k (i - 1)).2.length ≤ k * (states m T jd k i).2.length) ∨
    (2 ≤ stopIdx m T jd k ∧ stopIdx m T jd k ≤ k ^ 2 + 1 ∧
      (k - 1) * (states m T jd k (stopIdx m T jd k - 1)).2.length ≤
        k * (states m T jd k (stopIdx m T jd k)).2.length) := by
  unfold stopIdx
  cases h : (List.range' 2 (k ^ 2)).find? fun i =>
      decide ((k - 1) * (states m T jd k (i - 1)).2.length ≤ k * (states m T jd k i).2.length) with
  | none =>
    left
    refine ⟨rfl, fun i h1 h2 hc => ?_⟩
    have := List.find?_eq_none.1 h i (List.mem_range'_1.2 ⟨h1, by omega⟩)
    simp only [decide_eq_true_eq] at this
    exact this hc
  | some i =>
    right
    have hm := List.mem_range'_1.1 (List.mem_of_find?_eq_some h)
    have hc := List.find?_some h
    simp only [decide_eq_true_eq] at hc
    simp only [Option.getD_some]
    exact ⟨hm.1, by omega, hc⟩
theorem decay (H : Hyp m T jd k opt) (hno : ∀ i, 2 ≤ i → i ≤ k ^ 2 + 1 →
      ¬ (k - 1) * (states m T jd k (i - 1)).2.length ≤ k * (states m T jd k i).2.length) :
    ∀ t, t + 1 ≤ k ^ 2 + 1 → ((states m T jd k (t + 1)).2.length : ℝ) ≤
      (1 - 1 / (k : ℝ)) ^ t * opt.length
  | 0, _ => by simpa using (show ((states m T jd k 1).2.length : ℝ) ≤ opt.length by
      exact_mod_cast S_le H 0)
  | t + 1, ht => by
    have ih := decay H hno t (by omega)
    have hc := hno (t + 2) (by omega) ht
    simp only [show t + 2 - 1 = t + 1 from rfl, not_le] at hc
    have hk : (2 : ℝ) ≤ k := by exact_mod_cast H.hk
    have hc' : (k : ℝ) * (states m T jd k (t + 2)).2.length ≤
        ((k : ℝ) - 1) * (states m T jd k (t + 1)).2.length := by
      have h1 : ((k * (states m T jd k (t + 2)).2.length : ℕ) : ℝ) ≤
          (((k - 1) * (states m T jd k (t + 1)).2.length : ℕ) : ℝ) := by exact_mod_cast hc.le
      push_cast [Nat.cast_sub (show 1 ≤ k by have := H.hk; omega)] at h1
      exact h1
    have hq : (0 : ℝ) ≤ 1 - 1 / k := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have h2 : ((states m T jd k (t + 2)).2.length : ℝ) ≤
        (1 - 1 / (k : ℝ)) * (states m T jd k (t + 1)).2.length := by
      rw [one_sub_div (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    calc ((states m T jd k (t + 1 + 1)).2.length : ℝ)
        ≤ (1 - 1 / (k : ℝ)) * (states m T jd k (t + 1)).2.length := h2
      _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * opt.length) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = (1 - 1 / (k : ℝ)) ^ (t + 1) * opt.length := by ring
theorem decay_final (hk : (2 : ℝ) ≤ k) : (1 - 1 / (k : ℝ)) ^ (k ^ 2) ≤ 1 / k := by
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / k)) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ))); linarith
  have hq : (0 : ℝ) ≤ 1 - 1 / k := by
    rw [sub_nonneg, div_le_one hk0]; linarith
  have h2 := pow_le_pow_left₀ hq h1 (k ^ 2)
  rw [← Real.exp_nat_mul] at h2
  have h3 : ((k ^ 2 : ℕ) : ℝ) * -(1 / (k : ℝ)) = -(k : ℝ) := by
    push_cast; field_simp
  rw [h3, Real.exp_neg] at h2
  refine le_trans h2 ?_
  rw [one_div]
  apply inv_anti₀ hk0
  have := Real.add_one_le_exp (k : ℝ); linarith
theorem case1 (H : Hyp m T jd k opt) (hk12 : 12 ≤ k) (hΩ : k ^ 3 ≤ opt.length)
    (hno : ∀ i, 2 ≤ i → i ≤ k ^ 2 + 1 →
      ¬ (k - 1) * (states m T jd k (i - 1)).2.length ≤ k * (states m T jd k i).2.length) :
    Concl m T jd k opt (states m T jd k (k ^ 2 + 1)).1 := by
  have hI := inv_all H (k ^ 2 + 1)
  set C := (states m T jd k (k ^ 2 + 1)).1 with hCdef
  set SR := (states m T jd k (k ^ 2 + 1)).2 with hSR
  let fin := opt.filter fun l => decide (l.1 ∉ SR.map Prod.fst ∧ ∃ Q ∈ C, Ins jd l Q)
  have hfl : fin.length = (opt.filter fun l => decide (l.1 ∉ SR.map Prod.fst ∧ ∃ Q ∈ C,
    Ins jd l Q)).length := rfl
  have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hk12
  have hΩR : (k : ℝ) ^ 3 ≤ opt.length := by exact_mod_cast hΩ
  have hCb := C_bound' H (k ^ 2 + 1)
  have hCne := chain_ne_nil hI.chain H.hmT
  have hC1 : 1 ≤ C.length := List.length_pos_of_ne_nil hCne
  have hsplit : opt.length ≤ fin.length + (opt.filter fun l => decide (l.1 ∈ SR.map Prod.fst)).length
      + (opt.filter fun l => decide (¬∃ Q ∈ C, Ins jd l Q)).length := by
    have := len_le_or (L := opt) (q := fun l => decide (l.1 ∉ SR.map Prod.fst ∧ ∃ Q ∈ C, Ins jd l Q))
      (r := fun l => decide (l.1 ∈ SR.map Prod.fst ∨ ¬∃ Q ∈ C, Ins jd l Q)) (by
        intro l _
        simp only [decide_eq_true_eq]
        tauto)
    have h2 := len_filter_or (L := opt) (p := fun l => decide (l.1 ∈ SR.map Prod.fst ∨
      ¬∃ Q ∈ C, Ins jd l Q)) (q := fun l => decide (l.1 ∈ SR.map Prod.fst))
      (r := fun l => decide (¬∃ Q ∈ C, Ins jd l Q)) (by
        intro l _ h; simpa only [decide_eq_true_eq] using h)
    omega
  have hSRj : (opt.filter fun l => decide (l.1 ∈ SR.map Prod.fst)).length ≤ SR.length := by
    refine le_trans (count_jobs opt H.hopt.nodup (SR.map Prod.fst) _ ?_) (by simp)
    intro l _ h; simpa using h
  have hcross : (opt.filter fun l => decide (¬∃ Q ∈ C, Ins jd l Q)).length ≤ C.length - 1 :=
    cross_le H hI.chain
  have hSRb : (k : ℝ) * SR.length ≤ opt.length := by
    have h1 := decay H hno (k ^ 2) le_rfl
    have h2 := decay_final (k := k) (by linarith)
    have h3 : ((states m T jd k (k ^ 2 + 1)).2.length : ℝ) ≤ 1 / k * opt.length :=
      le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [← hSR] at h3
    have hk0 : (0 : ℝ) < k := by linarith
    calc (k : ℝ) * SR.length ≤ k * (1 / k * opt.length) := mul_le_mul_of_nonneg_left h3 hk0.le
      _ = opt.length := by field_simp
  have hloss : (1 - 6 / (k : ℝ)) * opt.length ≤ fin.length := by
    have h : (opt.length : ℝ) ≤ fin.length + SR.length + 0 + ((C.length : ℝ) - 1) := by
      have : opt.length ≤ fin.length + SR.length + (C.length - 1) := by omega
      have h' : ((opt.length : ℕ) : ℝ) ≤ ((fin.length + SR.length + (C.length - 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast [Nat.cast_sub hC1] at h'
      linarith
    exact loss_arith k opt.length fin.length SR.length 0 C.length hkR (by positivity) h hSRb
      (by simp) hCb
  refine ⟨fin, feas_sub H.hopt List.filter_sublist, hloss, ?_, ?_, ?_⟩
  · intro e he
    rw [List.mem_filter, decide_eq_true_eq] at he
    exact he.2.2
  · intro Q hQ
    rw [List.filter_filter]
    refine le_trans (len_filter_mono ?_) (le_trans (hI.nest Q hQ) (le_trans (Bd_le' H.hk _)
      (K0_ge H.hk (by omega))))
    intro l _ h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.2.1, h.1⟩
  · have := blocks_arith k opt.length fin.length C.length hkR hΩR hloss hCb
    exact_mod_cast this
end fin
end CoordBoundaries.Throughput.StructCOR
end
section
namespace CoordBoundaries.Throughput.StructCOR
section fin2
variable {m T : ℕ} {jd : List (ℕ × ℕ × ℕ)} {k : ℕ} {opt : List (ℕ × ℕ)}
theorem case2 (H : Hyp m T jd k opt) (hk12 : 12 ≤ k) (hΩ : k ^ 3 ≤ opt.length) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ k ^ 2)
    (hcond : (k - 1) * (states m T jd k j).2.length ≤ k * (states m T jd k (j + 1)).2.length) :
    Concl m T jd k opt (states m T jd k (j + 1)).1 := by
  have hIj := inv_all H j
  have hcs := csz_pos H (j + 1)
  have hSjle : (states m T jd k j).2.length ≤ opt.length := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact S_le H j'
  have hS'le := S_le H j
  have hCb := C_bound' H (j + 1)
  have hst := st_succ (m := m) (T := T) (jd := jd) (k := k) j
  have hθ : thr k (j + 1) = k ^ (j + 2) * k := by
    unfold thr; rw [if_neg (by omega), ← pow_succ]
  have hcz : csz k (j + 1) = k ^ (j + 2) * k := by unfold csz; rw [← pow_succ]
  have hS := ib_S m T jd (thr k (j + 1)) _ hcs _ 0 (m * T) _ hIj.va hIj.chain
  have hch := ib_chain m T jd (thr k (j + 1)) _ hcs _ 0 (m * T) _ hIj.va hIj.chain
  have hcap := ib_cap m T jd (thr k (j + 1)) _ hcs _ 0 (m * T) _ hIj.va hIj.chain
  have href := ib_refine m T jd (thr k (j + 1)) _ hcs (states m T jd k j).1 _ hIj.va
  have hD := ib_D m T jd (thr k (j + 1)) _ hcs opt
    (fun l => decide (l.1 ∉ (states m T jd k j).2.map Prod.fst)) (Bd k j) (states m T jd k j).1 _ hIj.va (by
      intro Q hQ
      refine le_trans (len_filter_mono ?_) (hIj.nest Q hQ)
      intro l _ h
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h)
  rw [hst] at hS'le hCb ⊢
  rw [hst] at hcond
  generalize hIB : iterBlocks m T jd (thr k (j + 1)) (csz k (j + 1)) (states m T jd k j).1
    ((states m T jd k j).2.map Prod.fst) = IB at hS hch hcap href hD hS'le hCb hcond ⊢
  dsimp only at hS'le hCb hcond ⊢
  obtain ⟨F', Sm', Si', -⟩ := hS
  set A := (states m T jd k j).2.map Prod.fst with hA
  set Sj := (states m T jd k j).2 with hSj
  set S' := IB.2 with hS'
  set TB := IB.1 with hTB
  have hnd := chain_nodup hch
  have tagd : ∀ Q1 ∈ TB, ∀ Q2 ∈ TB, Q1.2 = false → Q2.2 = true → Q1.1 ≠ Q2.1 := by
    intro Q1 h1 Q2 h2 t1 t2 he
    have := List.inj_on_of_nodup_map hnd h1 h2 he
    rw [this, t2] at t1; exact Bool.noConfusion t1
  let finF := opt.filter fun l => decide (l.1 ∉ A ∧ ∃ Q' ∈ TB, Q'.2 = false ∧ Ins jd l Q'.1)
  have hfl : finF.length = (opt.filter fun l => decide (l.1 ∉ A ∧ ∃ Q' ∈ TB, Q'.2 = false ∧
    Ins jd l Q'.1)).length := rfl
  have hmemF : ∀ l ∈ finF, l ∈ opt ∧ l.1 ∉ A ∧ ∃ Q' ∈ TB, Q'.2 = false ∧ Ins jd l Q'.1 := by
    intro l hl
    have := List.mem_filter.1 hl
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, this.2⟩
  have hkR : (12 : ℝ) ≤ k := by exact_mod_cast hk12
  have hΩR : (k : ℝ) ^ 3 ≤ opt.length := by exact_mod_cast hΩ
  have hCne := chain_ne_nil hch H.hmT
  have hC1 : 1 ≤ (TB.map Prod.fst).length := List.length_pos_of_ne_nil hCne
  have hfeas : Feas m T jd (S' ++ finF) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨F'.nodup, H.hopt.nodup.sublist (List.filter_sublist.map _), ?_⟩
      intro x hx y hy hxy
      subst hxy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l, hl, hle⟩ := List.mem_map.1 hy
      exact (hmemF l hl).2.1 (hle ▸ Sm' e he)
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact F'.ok e he
      · exact H.hopt.ok e (hmemF e he).1
    · rw [List.pairwise_append]
      refine ⟨F'.disj, H.hopt.disj.sublist List.filter_sublist, ?_⟩
      intro e he l hl
      obtain ⟨Q2, hQ2, t2, i2⟩ := Si' e he
      obtain ⟨-, -, Q1, hQ1, t1, i1⟩ := hmemF l hl
      exact ins_disj jd hch (List.mem_map.2 ⟨Q2, hQ2, rfl⟩) (List.mem_map.2 ⟨Q1, hQ1, rfl⟩)
        (fun h => tagd Q1 hQ1 Q2 hQ2 t1 t2 h.symm) i2 i1
  have hcover := len_le_or (L := opt) (q := fun l => decide (l.1 ∈ S'.map Prod.fst))
    (r := fun l => !decide (l.1 ∈ S'.map Prod.fst)) (by intro l _; cases decide (l.1 ∈ S'.map Prod.fst) <;> simp)
  have h4 := len_filter_or4 (L := opt) (p := fun l => !decide (l.1 ∈ S'.map Prod.fst))
    (q1 := fun l => decide (l.1 ∈ A ∧ l.1 ∉ S'.map Prod.fst))
    (q2 := fun l => decide (l.1 ∉ A ∧ ∃ Q' ∈ TB, Q'.2 = false ∧ Ins jd l Q'.1))
    (q3 := fun l => decide (l.1 ∉ A) && decide (∃ Q' ∈ TB, Q'.2 = true ∧ Ins jd l Q'.1))
    (q4 := fun l => decide (¬∃ Q ∈ TB.map Prod.fst, Ins jd l Q)) (by
      intro l _ hp
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
        decide_eq_true_eq] at hp ⊢
      by_cases hlA : l.1 ∈ A
      · exact Or.inl ⟨hlA, hp⟩
      · by_cases hin : ∃ Q ∈ TB.map Prod.fst, Ins jd l Q
        · obtain ⟨Q, hQ, hi⟩ := hin
          obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hQ
          cases ht : Q'.2
          · exact Or.inr (Or.inl ⟨hlA, Q', hQ', ht, hi⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hlA, Q', hQ', ht, hi⟩))
        · exact Or.inr (Or.inr (Or.inr hin)))
  have b1 : (opt.filter fun l => decide (l.1 ∈ S'.map Prod.fst)).length ≤ S'.length := by
    refine le_trans (count_jobs opt H.hopt.nodup (S'.map Prod.fst) _ ?_) (by simp)
    intro l _ h; simpa using h
  have b2 : (opt.filter fun l => decide (l.1 ∈ A ∧ l.1 ∉ S'.map Prod.fst)).length + S'.length ≤
      Sj.length := by
    have hJ := count_jobs opt H.hopt.nodup (A.filter fun x => decide (x ∉ S'.map Prod.fst))
      (fun l => decide (l.1 ∈ A ∧ l.1 ∉ S'.map Prod.fst)) (by
        intro l _ h
        simp only [decide_eq_true_eq] at h
        simp only [List.mem_filter, decide_eq_true_eq]
        exact h)
    have hsplit := List.length_eq_length_filter_add (l := A) (fun x => decide (x ∉ S'.map Prod.fst))
    have hsub : S'.length ≤ (A.filter fun x => !decide (x ∉ S'.map Prod.fst)).length := by
      rw [← List.length_map Prod.fst (as := S')]
      refine List.Nodup.length_le_of_subset F'.nodup ?_
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
      exact ⟨Sm' e he, hx⟩
    have : A.length = Sj.length := List.length_map _
    omega
  have b3 := cross_le H hch
  set D := (opt.filter fun l => decide (l.1 ∉ A) && decide (∃ Q' ∈ TB, Q'.2 = true ∧
    Ins jd l Q'.1)).length with hDdef
  have hBd := Bd_le' H.hk j
  have hkD : k * D ≤ 4 * opt.length := by
    have hpos : 0 < k ^ (j + 2) := by have := H.hk; positivity
    rw [hθ] at hD
    have h1 : k ^ (j + 2) * (k * D) ≤ (k ^ (j + 2) * k + 1) * D := by
      rw [← mul_assoc, Nat.add_mul, one_mul]; omega
    have h2 : Bd k j * S'.length ≤ k ^ (j + 2) * (4 * opt.length) :=
      calc Bd k j * S'.length ≤ 4 * k ^ (j + 2) * opt.length := Nat.mul_le_mul hBd hS'le
        _ = k ^ (j + 2) * (4 * opt.length) := by ring
    have h3 : k ^ (j + 2) * (k * D) ≤ k ^ (j + 2) * (4 * opt.length) := by
      omega
    exact Nat.le_of_mul_le_mul_left h3 hpos
  have hka : k * (Sj.length - S'.length) ≤ opt.length := by
    rcases le_total Sj.length S'.length with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.mul_sub]
      have : (k - 1) * Sj.length = k * Sj.length - Sj.length := by
        rw [Nat.sub_one_mul]
      have : Sj.length ≤ k * Sj.length := Nat.le_mul_of_pos_left _ (by have := H.hk; omega)
      omega
  have hlossN : opt.length ≤ (S' ++ finF).length + (Sj.length - S'.length) + D +
      ((TB.map Prod.fst).length - 1) := by
    rw [List.length_append]; omega
  have hloss : (1 - 6 / (k : ℝ)) * opt.length ≤ (S' ++ finF).length := by
    have h : (opt.length : ℝ) ≤ (S' ++ finF).length + ((Sj.length - S'.length : ℕ) : ℝ) + D +
        (((TB.map Prod.fst).length : ℝ) - 1) := by
      have h' : ((opt.length : ℕ) : ℝ) ≤ (((S' ++ finF).length + (Sj.length - S'.length) + D +
          ((TB.map Prod.fst).length - 1) : ℕ) : ℝ) := by exact_mod_cast hlossN
      push_cast [Nat.cast_sub hC1] at h'
      linarith
    refine loss_arith k opt.length _ _ D _ hkR (by positivity) h ?_ ?_ hCb
    · exact_mod_cast hka
    · exact_mod_cast hkD
  refine ⟨S' ++ finF, hfeas, hloss, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨Q2, hQ2, -, i2⟩ := Si' e he
      exact ⟨Q2.1, List.mem_map.2 ⟨Q2, hQ2, rfl⟩, i2⟩
    · obtain ⟨-, -, Q1, hQ1, -, i1⟩ := hmemF e he
      exact ⟨Q1.1, List.mem_map.2 ⟨Q1, hQ1, rfl⟩, i1⟩
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := List.mem_map.1 hQ
    rw [List.filter_append, List.length_append]
    cases ht : Q'.2
    · 
      have hz : (S'.filter fun e => decide (Ins jd e Q'.1)).length = 0 := by
        apply len_filter_false
        intro e he
        rw [decide_eq_false_iff_not]
        intro hi
        obtain ⟨Q2, hQ2, t2, i2⟩ := Si' e he
        have := ins_unique jd hch (List.mem_map.2 ⟨Q', hQ', rfl⟩) (List.mem_map.2 ⟨Q2, hQ2, rfl⟩)
          (F'.ok e he).2.2 hi i2
        exact tagd Q' hQ' Q2 hQ2 ht t2 this
      rw [hz, Nat.zero_add]
      obtain ⟨Q0, hQ0, hle1, hle2⟩ := href Q' hQ'
      refine le_trans ?_ (le_trans (hIj.nest Q0 hQ0) (le_trans hBd (K0_ge H.hk (by omega))))
      rw [List.filter_filter]
      refine len_filter_mono ?_
      intro l _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.2.1, ins_mono h.1 hle1 hle2⟩
    · 
      have hz : (finF.filter fun e => decide (Ins jd e Q'.1)).length = 0 := by
        apply len_filter_false
        intro l hl
        rw [decide_eq_false_iff_not]
        intro hi
        obtain ⟨hlo, -, Q1, hQ1, t1, i1⟩ := hmemF l hl
        have := ins_unique jd hch (List.mem_map.2 ⟨Q1, hQ1, rfl⟩) (List.mem_map.2 ⟨Q', hQ', rfl⟩)
          (H.hopt.ok l hlo).2.2 i1 hi
        exact tagd Q1 hQ1 Q' hQ' t1 ht this
      rw [hz, Nat.add_zero]
      refine le_trans (hcap Q' hQ' ht) ?_
      rw [hcz, ← pow_succ]
      exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (K0_ge H.hk (by omega))
  · have := blocks_arith k opt.length (S' ++ finF).length (TB.map Prod.fst).length hkR hΩR hloss hCb
    exact_mod_cast this
theorem main_abs (H : Hyp m T jd k opt) (hk12 : 12 ≤ k) (hΩ : k ^ 3 ≤ opt.length) :
    IsChain 0 (states m T jd k (stopIdx m T jd k)).1 (m * T) ∧
    Concl m T jd k opt (states m T jd k (stopIdx m T jd k)).1 := by
  refine ⟨(inv_all H _).chain, ?_⟩
  rcases stop_cases (m := m) (T := T) (jd := jd) (k := k) with ⟨he, hno⟩ | ⟨h1, h2, hc⟩
  · rw [he]; exact case1 H hk12 hΩ hno
  · obtain ⟨j, hj⟩ : ∃ j, stopIdx m T jd k = j + 1 := ⟨stopIdx m T jd k - 1, by omega⟩
    rw [hj] at hc h1 h2 ⊢
    exact case2 H hk12 hΩ j (by omega) (by omega) hc
end fin2
end CoordBoundaries.Throughput.StructCOR
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace Struct
theorem exists_line_opt (I : Instance) (hI : I.Valid) :
    ∃ σ : LineSched I, LineFeasible I σ ∧ (lineJobs σ).card = OPT I := by
  first
  | exact @CoordBoundaries.Throughput.StructCOR.exists_line_opt
  | exact CoordBoundaries.Throughput.StructCOR.exists_line_opt
  | (apply CoordBoundaries.Throughput.StructCOR.exists_line_opt <;> assumption)
end Struct
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace Struct
theorem line_le_opt (I : Instance) (σ : LineSched I) (h : LineFeasible I σ) :
    (lineJobs σ).card ≤ OPT I := by
  first
  | exact @CoordBoundaries.Throughput.StructCOR.line_le_opt
  | exact CoordBoundaries.Throughput.StructCOR.line_le_opt
  | (apply CoordBoundaries.Throughput.StructCOR.line_le_opt <;> assumption)
end Struct
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput.StructCOR
open Struct
theorem jdOf_length (I : Instance) : (jdOf I).length = I.n := List.length_ofFn
theorem jdOf_get (I : Instance) (j : Fin I.n) :
    (jdOf I).getD j.val (0, 0, 0) = (I.p j, I.r j, I.d j) := by
  rw [List.getD_eq_getElem _ _ (by simp [jdOf])]
  simp [jdOf]
theorem pj_jdOf (I : Instance) (j : Fin I.n) : pj (jdOf I) j.val = I.p j := by
  unfold pj; rw [jdOf_get]
theorem rj_jdOf (I : Instance) (j : Fin I.n) : rj (jdOf I) j.val = I.r j := by
  unfold rj; rw [jdOf_get]
theorem dj_jdOf (I : Instance) (j : Fin I.n) : dj (jdOf I) j.val = I.d j := by
  unfold dj; rw [jdOf_get]
theorem horizon_le (L : List (ℕ × ℕ × ℕ)) (B : ℕ) (h : ∀ x ∈ L, x.2.2 ≤ B) : horizon L ≤ B := by
  induction L with
  | nil => simp [horizon]
  | cons x L ih =>
    simp only [horizon, List.foldr_cons] at ih ⊢
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
theorem le_horizon (L : List (ℕ × ℕ × ℕ)) (x : ℕ × ℕ × ℕ) (hx : x ∈ L) : x.2.2 ≤ horizon L := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    simp only [horizon, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)
theorem horizon_jdOf (I : Instance) : horizon (jdOf I) = I.T := by
  apply le_antisymm
  · apply horizon_le
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact d_le_T I j
  · apply Finset.sup_le
    intro j _
    exact le_horizon (jdOf I) (I.p j, I.r j, I.d j) (List.mem_ofFn.2 ⟨j, rfl⟩)
noncomputable def toLS (I : Instance) (L : List (ℕ × ℕ)) : LineSched I :=
  fun j => (L.find? fun e => decide (e.1 = j.val)).map Prod.snd
theorem toLS_eq (I : Instance) {L : List (ℕ × ℕ)} (hnd : (L.map Prod.fst).Nodup) (j : Fin I.n)
    (s : ℕ) : toLS I L j = some s ↔ (j.val, s) ∈ L := by
  unfold toLS
  constructor
  · intro h
    cases hf : L.find? (fun e => decide (e.1 = j.val)) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp only [decide_eq_true_eq] at h2
      rw [← h, ← h2]; exact h1
  · intro h
    have hs : (L.find? fun e => decide (e.1 = j.val)).isSome :=
      List.find?_isSome.2 ⟨_, h, by simp⟩
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hs
    have h1 := List.mem_of_find?_eq_some he
    have h2 := List.find?_some he
    simp only [decide_eq_true_eq] at h2
    have : e = (j.val, s) := List.inj_on_of_nodup_map hnd h1 h h2
    rw [he, this]; rfl
theorem card_toLS (I : Instance) {L : List (ℕ × ℕ)} (hnd : (L.map Prod.fst).Nodup)
    (hlt : ∀ e ∈ L, e.1 < I.n) (Pj : Fin I.n → ℕ → Prop) (P : ℕ × ℕ → Prop)
    (hP : ∀ j s, Pj j s ↔ P (j.val, s)) :
    (Finset.univ.filter fun j : Fin I.n => ∃ s, toLS I L j = some s ∧ Pj j s).card =
      (L.filter fun e => decide (P e)).length := by
  have hnd' : ((L.filter fun e => decide (P e)).map Prod.fst).Nodup :=
    hnd.sublist (List.filter_sublist.map _)
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd',
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨s, hs, hp⟩, rfl⟩
    exact ⟨(j.val, s), ⟨(toLS_eq I hnd j s).1 hs, (hP j s).1 hp⟩, rfl⟩
  · rintro ⟨e, ⟨he, hp⟩, rfl⟩
    refine ⟨⟨e.1, hlt e he⟩, ⟨e.2, (toLS_eq I hnd _ _).2 he, (hP _ _).2 hp⟩, rfl⟩
theorem toLS_feas (I : Instance) {L : List (ℕ × ℕ)} (hF : Feas I.m I.T (jdOf I) L) :
    LineFeasible I (toLS I L) := by
  constructor
  · intro j s hs
    have he := (toLS_eq I hF.nodup j s).1 hs
    obtain ⟨⟨w, hw, h1, h2⟩, -, -⟩ := hF.ok _ he
    simp only [finT, rj_jdOf, pj_jdOf, dj_jdOf] at h1 h2
    exact ⟨w, hw, h1, h2⟩
  · intro j k s s' hjk hs hs'
    have he := (toLS_eq I hF.nodup j s).1 hs
    have he' := (toLS_eq I hF.nodup k s').1 hs'
    have hne : (j.val, s) ≠ (k.val, s') := by
      intro h; apply hjk; exact Fin.ext (congrArg Prod.fst h)
    have := pw_forall (disj_symm _) hF.disj _ he _ he' hne
    simpa only [Disj, finT, pj_jdOf] using this
theorem card_lineJobs_toLS (I : Instance) {L : List (ℕ × ℕ)} (hnd : (L.map Prod.fst).Nodup)
    (hlt : ∀ e ∈ L, e.1 < I.n) : (lineJobs (toLS I L)).card = L.length := by
  have := card_toLS I hnd hlt (fun _ _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simp only [decide_true, List.filter_true] at this
  rw [← this]
  congr 1
  ext j
  simp [lineJobs, Option.isSome_iff_exists]
noncomputable def ofLS (I : Instance) (σ : LineSched I) : List (ℕ × ℕ) :=
  (List.finRange I.n).filterMap fun j => (σ j).map fun s => (j.val, s)
theorem mem_ofLS (I : Instance) (σ : LineSched I) (e : ℕ × ℕ) :
    e ∈ ofLS I σ ↔ ∃ j : Fin I.n, σ j = some e.2 ∧ e.1 = j.val := by
  unfold ofLS
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, h⟩
    cases hj : σ j with
    | none => rw [hj] at h; cases h
    | some s =>
      rw [hj] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, he⟩
    refine ⟨j, List.mem_finRange _, ?_⟩
    rw [hj, Option.map_some]; exact congrArg some (Prod.ext he.symm rfl)
theorem ofLS_nodup (I : Instance) (σ : LineSched I) : ((ofLS I σ).map Prod.fst).Nodup := by
  unfold ofLS
  rw [List.map_filterMap]
  refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
  intro a a' b hb hb'
  simp only [Option.map_map, Function.comp_def, Option.mem_def, Option.map_eq_some_iff] at hb hb'
  obtain ⟨_, _, rfl⟩ := hb
  obtain ⟨_, _, h⟩ := hb'
  exact Fin.ext h.symm
theorem ofLS_len (I : Instance) (σ : LineSched I) : (ofLS I σ).length = (lineJobs σ).card := by
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup (ofLS_nodup I σ),
    ← Finset.card_map Fin.valEmbedding (s := lineJobs σ)]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, lineJobs, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.valEmbedding_apply, mem_ofLS]
  constructor
  · rintro ⟨e, ⟨j, hj, he⟩, rfl⟩
    exact ⟨j, by simp [hj], he.symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hj
    exact ⟨(j.val, s), ⟨j, hs, rfl⟩, rfl⟩
theorem ofLS_feas (I : Instance) (hI : I.Valid) (σ : LineSched I) (h : LineFeasible I σ) :
    Feas I.m I.T (jdOf I) (ofLS I σ) := by
  refine ⟨ofLS_nodup I σ, ?_, ?_⟩
  · intro e he
    obtain ⟨j, hj, he1⟩ := (mem_ofLS I σ e).1 he
    obtain ⟨w, hw, h1, h2⟩ := h.1 j e.2 hj
    refine ⟨⟨w, hw, ?_, ?_⟩, ?_, ?_⟩
    · rw [he1, rj_jdOf]; exact h1
    · simp only [finT]; rw [he1, pj_jdOf, dj_jdOf]; exact h2
    · rw [he1, jdOf_length]; exact j.isLt
    · rw [he1, pj_jdOf]; exact (hI j).1
  · refine List.Nodup.pairwise_of_forall_ne (List.Nodup.of_map _ (ofLS_nodup I σ)) ?_
    intro e he e' he' hne
    obtain ⟨j, hj, he1⟩ := (mem_ofLS I σ e).1 he
    obtain ⟨j', hj', he1'⟩ := (mem_ofLS I σ e').1 he'
    have hjj : j ≠ j' := by
      rintro rfl
      apply hne
      rw [hj] at hj'
      exact Prod.ext (by rw [he1, he1']) (Option.some.inj hj')
    have := h.2 j j' e.2 e'.2 hjj hj hj'
    simp only [Disj, finT]
    rw [he1, he1', pj_jdOf, pj_jdOf]
    exact this
theorem opt_le_n (I : Instance) : OPT I ≤ I.n := by
  unfold OPT
  apply Finset.sup_le
  intro A _
  simpa using Finset.card_le_univ A
theorem corSpec : CorSpec (fun k I => corPtsP (k, Alg.ofInst I)) (fun k => 4 * k ^ (k ^ 2 + 3)) := by
  intro k hk I hI hΩ
  obtain ⟨σ0, hσ0, hcard⟩ := exists_line_opt I hI
  have hoptF := ofLS_feas I hI σ0 hσ0
  have hoptlen : (ofLS I σ0).length = OPT I := by rw [ofLS_len, hcard]
  have hΩ' : k ^ 3 ≤ (ofLS I σ0).length := by rw [hoptlen]; exact hΩ
  have hk3 : 0 < (ofLS I σ0).length := lt_of_lt_of_le (by positivity) hΩ'
  have hd : ∀ j < (jdOf I).length, dj (jdOf I) j ≤ I.T := by
    intro j hj
    rw [jdOf_length] at hj
    rw [show j = (⟨j, hj⟩ : Fin I.n).val from rfl, dj_jdOf]; exact d_le_T I _
  have H : Hyp I.m I.T (jdOf I) k (ofLS I σ0) := by
    refine ⟨by omega, ?_, ?_, hd, hoptF, ?_⟩
    · obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hk3
      obtain ⟨⟨w, hw, h1, h2⟩, hj, hp⟩ := hoptF.ok e he
      have := hd e.1 hj
      simp only [finT] at h2
      have hT : 0 < I.T := by omega
      exact Nat.mul_pos (by omega) hT
    · intro j hj
      rw [jdOf_length] at hj
      rw [show j = (⟨j, hj⟩ : Fin I.n).val from rfl, pj_jdOf]; exact (hI _).1
    · intro L hL
      rw [hoptlen]
      have := line_le_opt I (toLS I L) (toLS_feas I hL)
      rwa [card_lineJobs_toLS I hL.nodup (fun e he => by
          have := (hL.ok e he).2.1; rwa [jdOf_length] at this)] at this
  obtain ⟨hch, fin, hF, hloss, hins, hblk, hnb⟩ := main_abs H hk hΩ'
  have hn : k ^ 3 ≤ (jdOf I).length := by
    rw [jdOf_length]; exact le_trans hΩ (opt_le_n I)
  have hpts : corPtsP (k, Alg.ofInst I) = 0 :: (states I.m I.T (jdOf I) k
      (stopIdx I.m I.T (jdOf I) k)).1.map Prod.snd := by
    show corPtsL k I.m (jdOf I) = _
    unfold corPtsL
    have hkn : min k (jdOf I).length = k := by
      apply min_eq_left
      calc k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
        _ ≤ _ := hn
    rw [if_pos hn, horizon_jdOf, hkn]
  beta_reduce
  rw [hpts]
  set C := (states I.m I.T (jdOf I) k (stopIdx I.m I.T (jdOf I) k)).1 with hC
  have hlt : ∀ e ∈ fin, e.1 < I.n := fun e he => by
    have := (hF.ok e he).2.1; rwa [jdOf_length] at this
  have hlen : (lineJobs (toLS I fin)).card = fin.length := card_lineJobs_toLS I hF.nodup hlt
  refine ⟨pts_valid hch, toLS I fin, toLS_feas I hF, ?_, ?_, ?_, ?_⟩
  · rw [hlen, ← hoptlen]; exact hloss
  · intro j s hs
    have he := (toLS_eq I hF.nodup j s).1 hs
    obtain ⟨Q, hQ, hi⟩ := hins _ he
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hQ
    obtain ⟨g1, g2⟩ := pts_getD hch a ha
    refine ⟨a, by simp; omega, ?_⟩
    rw [g1, g2]
    obtain ⟨i1, i2⟩ := hi
    simp only [finT, pj_jdOf] at i2
    exact ⟨i1, i2⟩
  · intro a ha
    have ha' : a < C.length := by simpa using ha
    obtain ⟨g1, g2⟩ := pts_getD hch a ha'
    rw [g1, g2]
    unfold jobsIn
    rw [card_toLS I hF.nodup hlt _ (fun e => Ins (jdOf I) e C[a]) (by
      intro j s
      simp only [InBlock, Ins, finT, pj_jdOf])]
    have h1 := hblk _ (List.getElem_mem ha')
    unfold K0 at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    exact List.filter_congr (fun e _ => by congr)
  · simpa [numBlocks, hlen] using hnb
end CoordBoundaries.Throughput.StructCOR
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.StructCOR
open Struct Alg
theorem corSpec_K0 :
    CorSpec (fun k I => corPtsP (k, ofInst I)) (fun k => 4 * k ^ (k ^ 2 + 3)) := corSpec
theorem exists_cor_of_poly
    (h : ComputableInPolyTime corPtsP (encPair encNat encL) (encList encNat)) :
    ∃ (corPtsL : ℕ × LInst → List ℕ),
      CorSpec (fun k I => corPtsL (k, ofInst I)) (fun k => 4 * k ^ (k ^ 2 + 3)) ∧
      ComputableInPolyTime corPtsL (encPair encNat encL) (encList encNat) :=
  ⟨corPtsP, corSpec_K0, h⟩
end CoordBoundaries.Throughput.StructCOR
end


