-- Prove2me | solution 1 for SymmetricDepthHierarchy.ConstantDepth.Supplement.lemma_C_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:45:02.455997+00:00
-- url     : https://prove2.me/submissions/54dc4993-0f47-473e-8ea8-424bf00f5801

import Definitions.hex_4e.hex_2c.Def_SymmetricDepthHierarchy_ConstantDepth_Supplement_Logic

set_option autoImplicit false
open scoped Classical
noncomputable section

open SymmetricDepthHierarchy.ConstantDepth.Supplement

namespace P2M_32860031
open SymmetricDepthHierarchy.ConstantDepth.Supplement CountingFormula LabelledHost

variable {τ : Vocabulary} {m : ℕ}

abbrev Voc (τ : Vocabulary) (m : ℕ) : Vocabulary := LabelledHost.vocabulary (IncColour τ m)

abbrev I (D : RelStructure τ) (m : ℕ) : RelStructure (Voc τ m) := (incidence D m).structureOf

example (D : RelStructure τ) : (I D m).U = (D.U ⊕ IncTuple D m) := rfl

def Lft {K : ℕ} (x : Fin K) : CountingFormula (Voc τ m) K :=
  .atom RelationSymbol.leftSide (fun _ => x)

def Edg {K : ℕ} (col : IncColour τ m) (x y : Fin K) : CountingFormula (Voc τ m) K :=
  .atom (RelationSymbol.edge col) (![x, y] : Fin 2 → Fin K)

theorem holds_Lft {K : ℕ} (D : RelStructure τ) (x : Fin K) (ρ : Fin K → Option (I D m).U) :
    (Lft (m := m) x).holds (I D m) ρ ↔ ∃ u, ρ x = some (Sum.inl u) := by
  simp only [Lft, holds]
  constructor
  · rintro ⟨a, ha, u, hu⟩
    exact ⟨u, (ha ⟨0, Nat.one_pos⟩).trans (congrArg some hu)⟩
  · rintro ⟨u, hu⟩
    exact ⟨fun _ => Sum.inl u, fun _ => hu, u, rfl⟩

theorem holds_Edg {K : ℕ} (D : RelStructure τ) (col : IncColour τ m) (x y : Fin K)
    (ρ : Fin K → Option (I D m).U) :
    (Edg col x y).holds (I D m) ρ ↔ ∃ u t, ρ x = some (Sum.inl u) ∧ ρ y = some (Sum.inr t) ∧
      (incidence D m).edge col u t := by
  simp only [Edg, holds]
  constructor
  · rintro ⟨a, ha, u, t, hu, ht, he⟩
    refine ⟨u, t, ?_, ?_, he⟩
    · exact (ha ⟨0, Nat.zero_lt_two⟩).trans (congrArg some hu)
    · exact (ha ⟨1, Nat.one_lt_two⟩).trans (congrArg some ht)
  · rintro ⟨u, t, hu, ht, he⟩
    refine ⟨![Sum.inl u, Sum.inr t], ?_, u, t, rfl, rfl, he⟩
    intro j
    match j with
    | ⟨0, _⟩ => exact hu
    | ⟨1, _⟩ => exact ht


/-! ### generic combinators -/

section comb
variable {σ : Vocabulary} {K : ℕ}

def ff : CountingFormula σ K := .neg .truth
def disj (φ ψ : CountingFormula σ K) : CountingFormula σ K := .neg (.conj (.neg φ) (.neg ψ))
def bigOr : List (CountingFormula σ K) → CountingFormula σ K
  | [] => ff
  | φ :: l => disj φ (bigOr l)
def bigAnd : List (CountingFormula σ K) → CountingFormula σ K
  | [] => .truth
  | φ :: l => .conj φ (bigAnd l)

theorem holds_ff (D : RelStructure σ) (e : Fin K → Option D.U) :
    ¬ (ff : CountingFormula σ K).holds D e := by
  simp [ff, holds]

theorem holds_disj (D : RelStructure σ) (φ ψ : CountingFormula σ K) (e : Fin K → Option D.U) :
    (disj φ ψ).holds D e ↔ φ.holds D e ∨ ψ.holds D e := by
  simp only [disj, holds]; tauto

theorem holds_bigOr (D : RelStructure σ) (e : Fin K → Option D.U) :
    ∀ l : List (CountingFormula σ K), (bigOr l).holds D e ↔ ∃ φ ∈ l, φ.holds D e
  | [] => by simp [bigOr, holds_ff]
  | φ :: l => by simp [bigOr, holds_disj, holds_bigOr D e l]

theorem holds_bigAnd (D : RelStructure σ) (e : Fin K → Option D.U) :
    ∀ l : List (CountingFormula σ K), (bigAnd l).holds D e ↔ ∀ φ ∈ l, φ.holds D e
  | [] => by simp [bigAnd, holds]
  | φ :: l => by simp [bigAnd, holds, holds_bigAnd D e l]

theorem rank_ff : (ff : CountingFormula σ K).rank = 0 := rfl

theorem holds_conj (D : RelStructure σ) (φ ψ : CountingFormula σ K) (e : Fin K → Option D.U) :
    (CountingFormula.conj φ ψ).holds D e ↔ φ.holds D e ∧ ψ.holds D e := Iff.rfl

theorem holds_count (D : RelStructure σ) (i : Fin K) (t : ℕ) (φ : CountingFormula σ K)
    (e : Fin K → Option D.U) :
    (CountingFormula.count i t φ).holds D e ↔
      t ≤ (Finset.univ.filter fun u => φ.holds D (Function.update e i (some u))).card := Iff.rfl

theorem holds_count_one (D : RelStructure σ) (i : Fin K) (φ : CountingFormula σ K)
    (e : Fin K → Option D.U) :
    (CountingFormula.count i 1 φ).holds D e ↔ ∃ u, φ.holds D (Function.update e i (some u)) := by
  rw [holds_count, Finset.one_le_card, Finset.filter_nonempty_iff]
  simp

theorem rank_bigOr (N : ℕ) :
    ∀ l : List (CountingFormula σ K), (∀ φ ∈ l, φ.rank ≤ N) → (bigOr l).rank ≤ N
  | [], _ => by simp [bigOr, ff, rank]
  | φ :: l, h => by
    simp only [bigOr, disj, rank]
    exact max_le (h φ (by simp)) (rank_bigOr N l (fun ψ hψ => h ψ (by simp [hψ])))

theorem rank_bigAnd (N : ℕ) :
    ∀ l : List (CountingFormula σ K), (∀ φ ∈ l, φ.rank ≤ N) → (bigAnd l).rank ≤ N
  | [], _ => by simp [bigAnd, rank]
  | φ :: l, h => by
    simp only [bigAnd, rank]
    exact max_le (h φ (by simp)) (rank_bigAnd N l (fun ψ hψ => h ψ (by simp [hψ])))

theorem fv_bigOr (S : Finset (Fin K)) :
    ∀ l : List (CountingFormula σ K), (∀ φ ∈ l, φ.freeVars ⊆ S) → (bigOr l).freeVars ⊆ S
  | [], _ => by simp [bigOr, ff, freeVars]
  | φ :: l, h => by
    simp only [bigOr, disj, freeVars]
    exact Finset.union_subset (h φ (by simp)) (fv_bigOr S l (fun ψ hψ => h ψ (by simp [hψ])))

theorem fv_bigAnd (S : Finset (Fin K)) :
    ∀ l : List (CountingFormula σ K), (∀ φ ∈ l, φ.freeVars ⊆ S) → (bigAnd l).freeVars ⊆ S
  | [], _ => by simp [bigAnd, freeVars]
  | φ :: l, h => by
    simp only [bigAnd, freeVars]
    exact Finset.union_subset (h φ (by simp)) (fv_bigAnd S l (fun ψ hψ => h ψ (by simp [hψ])))

end comb

/-! ### colours -/

theorem mem_filter_univ' {α : Type} [Fintype α] (p : α → Prop) (a : α) :
    a ∈ Finset.univ.filter p ↔ p a := by simp

def posCols (s : ℕ) (j : Fin s) : Finset (IncColour τ m) :=
  Finset.univ.filter (fun col => ∃ h : col.s.val = s, Fin.cast h.symm j ∈ col.positions)

def symCols (R : τ.R) : Finset (IncColour τ m) :=
  Finset.univ.filter (fun col => ∃ h : τ.arity R = col.s.val,
    (⟨R, h⟩ : {R' : τ.R // τ.arity R' = col.s.val}) ∈ col.symbols)

/-- the canonical colour of an element `u` occurring in the tuple `(S, f)` -/
def canon (D : RelStructure τ) (S : {s : Fin (m+1) // 0 < s.val}) (f : Fin S.val.val → D.U)
    (u : D.U) (hu : ∃ p, f p = u) : IncColour τ m where
  s := S.val
  positive := S.property
  positions := Finset.univ.filter (fun p => f p = u)
  nonempty := by obtain ⟨p, hp⟩ := hu; exact ⟨p, by simp [hp]⟩
  symbols := Finset.univ.filter (fun R => D.relation R.val (fun i => f (Fin.cast R.property i)))

theorem edge_canon (D : RelStructure τ) (S : {s : Fin (m+1) // 0 < s.val})
    (f : Fin S.val.val → D.U) (u : D.U) (hu : ∃ p, f p = u) :
    (incidence D m).edge (canon D S f u hu) u ⟨S, f⟩ := by
  refine ⟨rfl, fun p => ?_, fun R => ?_⟩
  · exact (mem_filter_univ' (fun p : Fin S.val.val => f p = u) p).trans Iff.rfl
  · exact (mem_filter_univ' (fun R : {R : τ.R // τ.arity R = S.val.val} =>
      D.relation R.val (fun i => f (Fin.cast R.property i))) R).trans Iff.rfl

theorem edge_pos (D : RelStructure τ) (s : ℕ) (j : Fin s) (u : D.U) (t : IncTuple D m) :
    (∃ col ∈ posCols (m := m) s j, (incidence D m).edge col u t) ↔
      ∃ h : t.1.val.val = s, t.2 (Fin.cast h.symm j) = u := by
  constructor
  · rintro ⟨col, hcol, h1, hpos, -⟩
    simp only [posCols, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
    obtain ⟨h2, hj⟩ := hcol
    refine ⟨h1.symm.trans h2, ?_⟩
    have := (hpos _).1 hj
    simpa [Fin.cast_cast] using this
  · rintro ⟨h, hu⟩
    obtain ⟨S, f⟩ := t
    refine ⟨canon D S f u ⟨_, hu⟩, ?_, edge_canon D S f u ⟨_, hu⟩⟩
    simp only [posCols, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, (mem_filter_univ' (fun p : Fin S.val.val => f p = u) _).mpr hu⟩

theorem edge_sym_mp (D : RelStructure τ) (R : τ.R) (u : D.U) (t : IncTuple D m)
    (h : ∃ col ∈ symCols (m := m) R, (incidence D m).edge col u t) :
    ∃ h : t.1.val.val = τ.arity R, D.relation R (fun j => t.2 (Fin.cast h.symm j)) := by
  obtain ⟨col, hcol, h1, -, hsym⟩ := h
  simp only [symCols, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
  obtain ⟨h2, hR⟩ := hcol
  refine ⟨h1.symm.trans h2.symm, ?_⟩
  exact (hsym ⟨R, h2⟩).1 hR

theorem edge_sym_mpr (D : RelStructure τ) (R : τ.R) (u : D.U) (t : IncTuple D m)
    (hu : ∃ p, t.2 p = u) (h : t.1.val.val = τ.arity R)
    (hrel : D.relation R (fun j => t.2 (Fin.cast h.symm j))) :
    ∃ col ∈ symCols (m := m) R, (incidence D m).edge col u t := by
  obtain ⟨S, f⟩ := t
  refine ⟨canon D S f u hu, ?_, edge_canon D S f u hu⟩
  simp only [symCols, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h.symm, (mem_filter_univ' (fun R' : {R' : τ.R // τ.arity R' = S.val.val} =>
    D.relation R'.val (fun i => f (Fin.cast R'.property i))) _).mpr hrel⟩

/-! ### Part 1 translation -/

theorem fv_Edg {K : ℕ} (col : IncColour τ m) (x y : Fin K) : (Edg col x y).freeVars ⊆ {x, y} := by
  intro z hz
  have : z ∈ Finset.univ.image (![x, y] : Fin 2 → Fin K) := hz
  rw [Finset.mem_image] at this
  obtain ⟨a, -, rfl⟩ := this
  fin_cases a <;> simp

def T1 (m : ℕ) {k : ℕ} : CountingFormula τ k → CountingFormula (Voc τ m) (k+1)
  | .truth => .truth
  | .equal i j => .equal i.castSucc j.castSucc
  | .atom R args => .count (Fin.last k) 1 (.conj
      (bigAnd ((List.finRange (τ.arity R)).map fun j =>
        bigOr ((posCols (m := m) (τ.arity R) j).toList.map fun col =>
          Edg col (args j).castSucc (Fin.last k))))
      (bigOr ((symCols (m := m) R).toList.map fun col =>
          Edg col (args ⟨0, τ.positive R⟩).castSucc (Fin.last k))))
  | .neg φ => .neg (T1 m φ)
  | .conj φ ψ => .conj (T1 m φ) (T1 m ψ)
  | .count i t φ => .count i.castSucc t (.conj (Lft i.castSucc) (T1 m φ))

theorem rank_T1 {k : ℕ} : ∀ φ : CountingFormula τ k, (T1 m φ).rank ≤ φ.rank + 1
  | .truth => by simp [T1, rank]
  | .equal _ _ => by simp [T1, rank]
  | .atom R args => by
    simp only [T1, rank]
    apply Nat.succ_le_succ
    apply max_le
    · apply rank_bigAnd
      intro φ hφ
      simp only [List.mem_map] at hφ
      obtain ⟨j, -, rfl⟩ := hφ
      apply rank_bigOr
      intro ψ hψ
      simp only [List.mem_map] at hψ
      obtain ⟨c, -, rfl⟩ := hψ
      simp [Edg, rank]
    · apply rank_bigOr
      intro ψ hψ
      simp only [List.mem_map] at hψ
      obtain ⟨c, -, rfl⟩ := hψ
      simp [Edg, rank]
  | .neg φ => by simp only [T1, rank]; exact rank_T1 φ
  | .conj φ ψ => by
    simp only [T1, rank]
    have := rank_T1 φ; have := rank_T1 ψ
    omega
  | .count i t φ => by
    simp only [T1, rank, Lft]
    have := rank_T1 φ
    omega

theorem fv_T1 {k : ℕ} : ∀ φ : CountingFormula τ k,
    (T1 m φ).freeVars ⊆ φ.freeVars.image Fin.castSucc
  | .truth => by simp [T1, freeVars]
  | .equal i j => by
    simp only [T1, freeVars]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  | .atom R args => by
    simp only [T1, freeVars]
    intro x hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hxl, hx⟩ := hx
    rw [Finset.mem_union] at hx
    have hE : ∀ (col : IncColour τ m) (j : Fin (τ.arity R)),
        (Edg (m := m) col (args j).castSucc (Fin.last k)).freeVars ⊆
          {(args j).castSucc, Fin.last k} := fun col j => fv_Edg col _ _
    have key : x ∈ Finset.univ.image (fun j => (args j).castSucc) ∪ {Fin.last k} := by
      rcases hx with hx | hx
      · refine fv_bigAnd _ _ ?_ hx
        intro φ hφ
        simp only [List.mem_map] at hφ
        obtain ⟨j, -, rfl⟩ := hφ
        apply fv_bigOr
        intro ψ hψ
        simp only [List.mem_map] at hψ
        obtain ⟨c, -, rfl⟩ := hψ
        refine (hE c j).trans ?_
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp
      · refine fv_bigOr _ _ ?_ hx
        intro ψ hψ
        simp only [List.mem_map] at hψ
        obtain ⟨c, -, rfl⟩ := hψ
        refine (hE c _).trans ?_
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at key
    rcases key with ⟨j, rfl⟩ | rfl
    · simp
    · exact absurd rfl hxl
  | .neg φ => by simp only [T1, freeVars]; exact fv_T1 φ
  | .conj φ ψ => by
    simp only [T1, freeVars]
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · have := fv_T1 φ hx
      simp only [Finset.mem_image, Finset.mem_union] at this ⊢
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, Or.inl ha, rfl⟩
    · have := fv_T1 ψ hx
      simp only [Finset.mem_image, Finset.mem_union] at this ⊢
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, Or.inr ha, rfl⟩
  | .count i t φ => by
    simp only [T1, freeVars, Lft]
    intro x hx
    rw [Finset.mem_erase, Finset.mem_union] at hx
    obtain ⟨hxi, hx⟩ := hx
    rcases hx with hx | hx
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨_, rfl⟩ := hx
      exact absurd rfl hxi
    · have := fv_T1 φ hx
      simp only [Finset.mem_image, Finset.mem_erase] at this ⊢
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, ⟨fun h => hxi (by rw [h]), ha⟩, rfl⟩


theorem holds_T1 (D : RelStructure τ) (hm : ∀ R, τ.arity R ≤ m) {k : ℕ} :
    ∀ (φ : CountingFormula τ k) (e : Fin k → Option D.U) (e' : Fin (k+1) → Option (I D m).U),
      (∀ i, e' i.castSucc = (e i).map Sum.inl) → (φ.holds D e ↔ (T1 m φ).holds (I D m) e') := by
  intro φ
  induction φ with
  | truth => intro e e' _; simp [T1, holds]
  | equal i j =>
    intro e e' he
    simp only [T1, holds, he]
    constructor
    · rintro ⟨u, hi, hj⟩
      exact ⟨Sum.inl u, by rw [hi]; rfl, by rw [hj]; rfl⟩
    · rintro ⟨w, hi, hj⟩
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨u', hu', hw⟩ := Option.map_eq_some_iff.1 hj
      exact ⟨u, hu, by rw [hu', Sum.inl_injective hw]⟩
  | atom R args =>
    intro e e' he
    show (∃ a : Fin (τ.arity R) → D.U, (∀ j, e (args j) = some (a j)) ∧ D.relation R a) ↔ _
    simp only [T1]
    rw [holds_count_one]
    simp only [holds_conj]
    constructor
    · rintro ⟨a, ha, hR⟩
      let t : IncTuple D m := ⟨⟨⟨τ.arity R, Nat.lt_succ_of_le (hm R)⟩, τ.positive R⟩, a⟩
      refine ⟨Sum.inr t, ?_, ?_⟩
      · rw [holds_bigAnd]
        intro φ hφ
        rw [List.mem_map] at hφ
        obtain ⟨j, -, rfl⟩ := hφ
        rw [holds_bigOr]
        obtain ⟨col, hcol, hedge⟩ := (edge_pos D (τ.arity R) j (a j) t).2 ⟨rfl, rfl⟩
        refine ⟨Edg col (args j).castSucc (Fin.last k),
          List.mem_map.2 ⟨col, Finset.mem_toList.2 hcol, rfl⟩, ?_⟩
        rw [holds_Edg]
        refine ⟨a j, t, ?_, ?_, hedge⟩
        · rw [Function.update_of_ne (Fin.castSucc_ne_last _), he, ha j] <;> rfl
        · rw [Function.update_self] <;> rfl
      · rw [holds_bigOr]
        let j0 : Fin (τ.arity R) := ⟨0, τ.positive R⟩
        obtain ⟨col, hcol, hedge⟩ := edge_sym_mpr D R (a j0) t ⟨j0, rfl⟩ rfl hR
        refine ⟨Edg col (args j0).castSucc (Fin.last k),
          List.mem_map.2 ⟨col, Finset.mem_toList.2 hcol, rfl⟩, ?_⟩
        rw [holds_Edg]
        refine ⟨a j0, t, ?_, ?_, hedge⟩
        · rw [Function.update_of_ne (Fin.castSucc_ne_last _), he, ha j0] <;> rfl
        · rw [Function.update_self] <;> rfl
    · rintro ⟨w, h1, h2⟩
      rw [holds_bigAnd] at h1
      rw [holds_bigOr] at h2
      obtain ⟨φ2, hφ2, h2⟩ := h2
      rw [List.mem_map] at hφ2
      obtain ⟨col, hcol, rfl⟩ := hφ2
      rw [holds_Edg] at h2
      obtain ⟨u0, t, -, ht, hedge0⟩ := h2
      rw [Function.update_self] at ht
      obtain ⟨hlen, hrel⟩ := edge_sym_mp D R u0 t ⟨col, Finset.mem_toList.1 hcol, hedge0⟩
      refine ⟨fun j => t.2 (Fin.cast hlen.symm j), ?_, hrel⟩
      intro j
      have := h1 _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
      rw [holds_bigOr] at this
      obtain ⟨φ1, hφ1, h1j⟩ := this
      rw [List.mem_map] at hφ1
      obtain ⟨col', hcol', rfl⟩ := hφ1
      rw [holds_Edg] at h1j
      obtain ⟨u, t', hu, ht', hedge⟩ := h1j
      rw [Function.update_self, ht] at ht'
      have htt : t' = t := by
        have := Option.some_injective _ ht'
        exact (Sum.inr_injective this).symm
      rw [htt] at hedge
      obtain ⟨hl', hval⟩ := (edge_pos D (τ.arity R) j u t).1 ⟨col', Finset.mem_toList.1 hcol', hedge⟩
      rw [Function.update_of_ne (Fin.castSucc_ne_last _), he] at hu
      obtain ⟨u', hu', hinj⟩ := Option.map_eq_some_iff.1 hu
      rw [hu', Sum.inl_injective hinj, ← hval]
  | neg φ ih =>
    intro e e' he
    simp only [T1, holds]
    rw [ih e e' he]
  | conj φ ψ ih1 ih2 =>
    intro e e' he
    simp only [T1, holds]
    rw [ih1 e e' he, ih2 e e' he]
  | count i t φ ih =>
    intro e e' he
    simp only [T1]
    rw [holds_count, holds_count]
    refine Iff.of_eq (congrArg (t ≤ ·) ?_)
    rw [← Finset.card_map (⟨Sum.inl, Sum.inl_injective⟩ : D.U ↪ (I D m).U)]
    congr 1
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, holds_conj, holds_Lft,
      Function.update_self, Function.Embedding.coeFn_mk]
    have hcomp : ∀ u : D.U, ∀ j, Function.update e' i.castSucc (some (Sum.inl u)) j.castSucc =
        (Function.update e i (some u) j).map Sum.inl := by
      intro u j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, Function.update_self] <;> rfl
      · rw [Function.update_of_ne hj,
          Function.update_of_ne (fun h => hj (Fin.castSucc_injective _ h)), he]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, rfl⟩, (ih _ _ (hcomp u)).1 hu⟩
    · rintro ⟨⟨u, hu⟩, h2⟩
      have hw : w = Sum.inl u := Option.some_injective _ hu
      subst hw
      exact ⟨u, (ih _ _ (hcomp u)).2 h2, rfl⟩

theorem part1 (hm : ∀ R, τ.arity R ≤ m) {k q : ℕ} (A B : RelStructure τ)
    (h : countingEquiv (I A m) (I B m) (k+1) (q+1)) : countingEquiv A B k q := by
  intro φ hfv hrank
  have hfv' : (T1 m φ).freeVars = ∅ := by
    have := fv_T1 (m := m) φ
    rw [hfv, Finset.image_empty] at this
    exact Finset.subset_empty.mp this
  have h1 := h (T1 m φ) hfv' (by have := rank_T1 (m := m) φ; omega)
  rw [holds_T1 A hm φ _ (fun _ => none) (fun _ => rfl),
    holds_T1 B hm φ _ (fun _ => none) (fun _ => rfl)]
  exact h1


/-! ### Part 2 generic machinery -/

section comb2
variable {σ : Vocabulary} {K : ℕ}

def sumGE {ι : Type} (F : ι → ℕ → CountingFormula σ K) : List ι → ℕ → CountingFormula σ K
  | [], t => if t = 0 then .truth else ff
  | c :: cs, t => bigOr ((List.range (t+1)).map fun a => .conj (F c a) (sumGE F cs (t - a)))

theorem holds_sumGE {ι : Type} (D : RelStructure σ) (e : Fin K → Option D.U)
    (F : ι → ℕ → CountingFormula σ K) (N : ι → ℕ) :
    ∀ (cs : List ι), (∀ c ∈ cs, ∀ a, (F c a).holds D e ↔ a ≤ N c) →
      ∀ t, ((sumGE F cs t).holds D e ↔ t ≤ (cs.map N).sum)
  | [], _, t => by
    simp only [sumGE, List.map_nil, List.sum_nil]
    split_ifs with ht
    · simp [holds, ht]
    · simp only [Nat.le_zero, ht, iff_false]; exact holds_ff D e
  | c :: cs, hF, t => by
    simp only [sumGE, List.map_cons, List.sum_cons, holds_bigOr, List.mem_map, List.mem_range]
    have ih := holds_sumGE D e F N cs (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
    have hc := hF c (by simp)
    constructor
    · rintro ⟨φ, ⟨a, ha, rfl⟩, hφ⟩
      rw [holds_conj, hc a, ih] at hφ
      omega
    · intro h
      refine ⟨_, ⟨min t (N c), by omega, rfl⟩, ?_⟩
      rw [holds_conj, hc _, ih]
      omega

theorem rank_sumGE {ι : Type} (F : ι → ℕ → CountingFormula σ K) (M : ℕ)
    (hF : ∀ c a, (F c a).rank ≤ M) : ∀ cs t, (sumGE F cs t).rank ≤ M
  | [], t => by simp only [sumGE]; split_ifs <;> simp [rank, ff]
  | c :: cs, t => by
    simp only [sumGE]
    apply rank_bigOr
    intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨a, -, rfl⟩ := hφ
    simp only [rank]
    exact max_le (hF c a) (rank_sumGE F M hF cs _)

theorem fv_sumGE {ι : Type} (F : ι → ℕ → CountingFormula σ K) (S : Finset (Fin K))
    (hF : ∀ c a, (F c a).freeVars ⊆ S) : ∀ cs t, (sumGE F cs t).freeVars ⊆ S
  | [], t => by simp only [sumGE]; split_ifs <;> simp [freeVars, ff]
  | c :: cs, t => by
    simp only [sumGE]
    apply fv_bigOr
    intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨a, -, rfl⟩ := hφ
    simp only [freeVars]
    exact Finset.union_subset (hF c a) (fv_sumGE F S hF cs _)

def NC : (s : ℕ) → (Fin s → Fin K) → ℕ → CountingFormula σ K → CountingFormula σ K
  | 0, _, t, ψ => if t = 0 then .truth else if t = 1 then ψ else ff
  | s+1, r, t, ψ =>
    sumGE (fun j a => .count (r 0) a (NC s (fun p => r p.succ) (j+1) ψ)) (List.range t) t

def updR {U : Type} : (s : ℕ) → (Fin K → Option U) → (Fin s → Fin K) → (Fin s → U) →
    (Fin K → Option U)
  | 0, ρ, _, _ => ρ
  | s+1, ρ, r, f =>
    updR s (Function.update ρ (r 0) (some (f 0))) (fun p => r p.succ) (fun p => f p.succ)

theorem updR_ne {U : Type} : ∀ (s : ℕ) (ρ : Fin K → Option U) (r : Fin s → Fin K) (f : Fin s → U)
    (x : Fin K), (∀ p, r p ≠ x) → updR s ρ r f x = ρ x
  | 0, ρ, r, f, x, _ => rfl
  | s+1, ρ, r, f, x, h => by
    simp only [updR]
    rw [updR_ne s _ _ _ x (fun p => h p.succ), Function.update_of_ne (fun h' => h 0 h'.symm)]

theorem updR_eq {U : Type} : ∀ (s : ℕ) (ρ : Fin K → Option U) (r : Fin s → Fin K) (f : Fin s → U),
    Function.Injective r → ∀ p, updR s ρ r f (r p) = some (f p)
  | 0, _, _, _, _, p => p.elim0
  | s+1, ρ, r, f, hr, p => by
    simp only [updR]
    refine Fin.cases ?_ (fun p' => ?_) p
    · rw [updR_ne s _ _ _ _ (fun q h => Fin.succ_ne_zero q (hr h)), Function.update_self]
    · exact updR_eq s _ (fun p => r p.succ) (fun p => f p.succ)
        (fun a b h => Fin.succ_injective _ (hr h)) p'

theorem list_range_sum (N : ℕ → ℕ) : ∀ t, ((List.range t).map N).sum = ∑ j ∈ Finset.range t, N j
  | 0 => by simp
  | t+1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_range_sum N t,
      Finset.sum_range_succ]
    simp

theorem comb_lemma {U : Type} [Fintype U] (M : U → ℕ) (t : ℕ) :
    t ≤ ((List.range t).map fun j => (Finset.univ.filter fun u => j + 1 ≤ M u).card).sum ↔
      t ≤ ∑ u, M u := by
  rw [list_range_sum]
  have key : ∑ j ∈ Finset.range t, (Finset.univ.filter fun u => j + 1 ≤ M u).card =
      ∑ u, min t (M u) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.card_filter]
    have : (Finset.range t).filter (fun j => j + 1 ≤ M u) = Finset.range (min t (M u)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [this, Finset.card_range]
  rw [key]
  constructor
  · intro h
    exact h.trans (Finset.sum_le_sum (fun u _ => min_le_right _ _))
  · intro h
    by_cases hex : ∃ u, t ≤ M u
    · obtain ⟨u, hu⟩ := hex
      have := Finset.single_le_sum (f := fun u => min t (M u)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ u)
      have h2 : min t (M u) = t := min_eq_left hu
      omega
    · push Not at hex
      have : ∑ u, min t (M u) = ∑ u, M u :=
        Finset.sum_congr rfl (fun u _ => min_eq_right (hex u).le)
      omega

theorem card_filter_succ {U : Type} [Fintype U] (s : ℕ) (Q : U → (Fin s → U) → Prop) :
    (Finset.univ.filter fun f : Fin (s+1) → U => Q (f 0) (fun p => f p.succ)).card =
      ∑ u, (Finset.univ.filter fun f' : Fin s → U => Q u f').card := by
  simp_rw [Finset.card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ => U)), Fintype.sum_prod_type]
  simp [Fin.consEquiv]

theorem holds_NC (D : RelStructure σ) : ∀ (s : ℕ) (r : Fin s → Fin K) (t : ℕ)
    (ψ : CountingFormula σ K) (ρ : Fin K → Option D.U),
    (NC s r t ψ).holds D ρ ↔
      t ≤ (Finset.univ.filter fun f : Fin s → D.U => ψ.holds D (updR s ρ r f)).card
  | 0, r, t, ψ, ρ => by
    have hcard : (Finset.univ.filter fun f : Fin 0 → D.U => ψ.holds D (updR 0 ρ r f)).card =
        if ψ.holds D ρ then 1 else 0 := by
      by_cases h : ψ.holds D ρ
      · rw [Finset.filter_true_of_mem (p := fun f : Fin 0 → D.U => ψ.holds D (updR 0 ρ r f))
          (fun f _ => h), if_pos h]
        simp
      · rw [Finset.filter_false_of_mem (p := fun f : Fin 0 → D.U => ψ.holds D (updR 0 ρ r f))
          (fun f _ => h), if_neg h]
        simp
    rw [hcard]
    simp only [NC]
    rcases Nat.lt_or_ge t 2 with ht | ht
    · interval_cases t
      · simp [holds]
      · by_cases hψ : ψ.holds D ρ <;> simp [hψ]
    · have h0 : t ≠ 0 := by omega
      have h1 : t ≠ 1 := by omega
      rw [if_neg h0, if_neg h1]
      constructor
      · intro h; exact absurd h (holds_ff D ρ)
      · intro h; split_ifs at h <;> omega
  | s+1, r, t, ψ, ρ => by
    have hsplit : (Finset.univ.filter fun f : Fin (s+1) → D.U =>
        ψ.holds D (updR (s+1) ρ r f)).card =
        ∑ u, (Finset.univ.filter fun f' : Fin s → D.U =>
          ψ.holds D (updR s (Function.update ρ (r 0) (some u)) (fun p => r p.succ) f')).card :=
      card_filter_succ s (fun u f' =>
        ψ.holds D (updR s (Function.update ρ (r 0) (some u)) (fun p => r p.succ) f'))
    rw [hsplit]
    simp only [NC]
    rw [holds_sumGE D ρ _ (fun j => (Finset.univ.filter fun u : D.U => j + 1 ≤
      (Finset.univ.filter fun f : Fin s → D.U =>
        ψ.holds D (updR s (Function.update ρ (r 0) (some u)) (fun p => r p.succ) f)).card).card)]
    · rw [comb_lemma]
    · intro j _ a
      rw [holds_count]
      refine Iff.of_eq (congrArg (a ≤ ·) ?_)
      congr 1
      apply Finset.filter_congr
      intro u _
      exact holds_NC D s _ _ ψ _

theorem rank_NC : ∀ (s : ℕ) (r : Fin s → Fin K) (t : ℕ) (ψ : CountingFormula σ K),
    (NC s r t ψ).rank ≤ ψ.rank + s
  | 0, r, t, ψ => by
    simp only [NC]
    split_ifs <;> simp [rank, ff]
  | s+1, r, t, ψ => by
    simp only [NC]
    apply rank_sumGE
    intro j a
    simp only [rank]
    have := rank_NC s (fun p => r p.succ) (j+1) ψ
    omega

theorem fv_NC : ∀ (s : ℕ) (r : Fin s → Fin K) (t : ℕ) (ψ : CountingFormula σ K) (x : Fin K),
    x ∈ (NC s r t ψ).freeVars → x ∈ ψ.freeVars ∧ ∀ p, r p ≠ x
  | 0, r, t, ψ, x, hx => by
    simp only [NC] at hx
    split_ifs at hx
    · simp [freeVars] at hx
    · exact ⟨hx, fun p => p.elim0⟩
    · simp [freeVars, ff] at hx
  | s+1, r, t, ψ, x, hx => by
    simp only [NC] at hx
    have hsub := fv_sumGE (fun j a => CountingFormula.count (r 0) a
        (NC s (fun p => r p.succ) (j+1) ψ))
      (Finset.univ.filter fun y => y ∈ ψ.freeVars ∧ ∀ p, r p ≠ y) (by
        intro j a y hy
        simp only [freeVars, Finset.mem_erase] at hy
        obtain ⟨hy0, hy⟩ := hy
        have := fv_NC s (fun p => r p.succ) (j+1) ψ y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨this.1, fun p => ?_⟩
        refine Fin.cases ?_ (fun p' => ?_) p
        · exact fun h => hy0 h.symm
        · exact this.2 p') (List.range t) t hx
    simpa using hsub

end comb2


/-! ### Part 2 translation -/

abbrev Sm (m : ℕ) := {s : Fin (m+1) // 0 < s.val}
abbrev VT (m : ℕ) := Option (Option (Sm m))

def reg {k : ℕ} (i : Fin k) (p : Fin m) : Fin (m*k) := finProdFinEquiv (p, i)

theorem reg_inj {k : ℕ} {i j : Fin k} {p p' : Fin m} (h : reg i p = reg j p') :
    i = j ∧ p = p' := by
  have := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at this
  exact ⟨this.2, this.1⟩

def clF (c : Fin (m+1)) : Fin c.val → Fin m := Fin.castLE (Nat.le_of_lt_succ c.isLt)

theorem clF_val (c : Fin (m+1)) (p : Fin c.val) : (clF c p).val = p.val := rfl

theorem clF_inj (c : Fin (m+1)) : Function.Injective (clF c) := Fin.castLE_injective _

def eqT (p0 : Fin m) {k : ℕ} (θ : Fin k → VT m) (i j : Fin k) : CountingFormula τ (m*k) :=
  match θ i, θ j with
  | some none, some none => .equal (reg i p0) (reg j p0)
  | some (some s), some (some s') =>
      if s = s' then bigAnd ((List.finRange s.val.val).map fun p =>
        .equal (reg i (clF s.val p)) (reg j (clF s.val p))) else ff
  | _, _ => ff

def edgeT (p0 : Fin m) {k : ℕ} (col : IncColour τ m) (x y : Fin k) : CountingFormula τ (m*k) :=
  .conj (bigAnd ((List.finRange col.s.val).map fun p =>
          if p ∈ col.positions then .equal (reg y (clF col.s p)) (reg x p0)
          else .neg (.equal (reg y (clF col.s p)) (reg x p0))))
        (bigAnd ((Finset.univ : Finset {R : τ.R // τ.arity R = col.s.val}).toList.map fun R =>
          if R ∈ col.symbols then .atom R.val (fun j => reg y (clF col.s (Fin.cast R.property j)))
          else .neg (.atom R.val (fun j => reg y (clF col.s (Fin.cast R.property j))))))

def atomT (p0 : Fin m) {k : ℕ} (θ : Fin k → VT m) :
    (r : LabelledHost.RelationSymbol (IncColour τ m)) → (Fin ((Voc τ m).arity r) → Fin k) →
      CountingFormula τ (m*k)
  | .leftSide, args => match θ (args ⟨0, Nat.one_pos⟩) with
      | some none => .truth
      | _ => ff
  | .rightSide, args => match θ (args ⟨0, Nat.one_pos⟩) with
      | some (some _) => .truth
      | _ => ff
  | .edge col, args => match θ (args ⟨0, Nat.zero_lt_two⟩), θ (args ⟨1, Nat.one_lt_two⟩) with
      | some none, some (some s) =>
        if col.s = s.val then edgeT p0 col (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩)
        else ff
      | _, _ => ff

def T2 (p0 : Fin m) {k : ℕ} :
    CountingFormula (Voc τ m) k → (Fin k → VT m) → CountingFormula τ (m*k)
  | .truth, _ => .truth
  | .equal i j, θ => eqT p0 θ i j
  | .atom r args, θ => atomT p0 θ r args
  | .neg φ, θ => .neg (T2 p0 φ θ)
  | .conj φ ψ, θ => .conj (T2 p0 φ θ) (T2 p0 ψ θ)
  | .count i t φ, θ => sumGE (fun (c : Option (Sm m)) (a : ℕ) => match c with
        | none => .count (reg i p0) a (T2 p0 φ (Function.update θ i (some none)))
        | some s => NC s.val.val (fun p => reg i (clF s.val p)) a
            (T2 p0 φ (Function.update θ i (some (some s))))) (Finset.univ.toList) t

theorem rank_eqT (p0 : Fin m) {k : ℕ} (θ : Fin k → VT m) (i j : Fin k) :
    (eqT (τ := τ) p0 θ i j).rank = 0 := by
  unfold eqT
  split
  · rfl
  · split_ifs
    · apply Nat.le_zero.mp
      apply rank_bigAnd
      intro φ hφ
      simp only [List.mem_map] at hφ
      obtain ⟨p, -, rfl⟩ := hφ
      simp [rank]
    · rfl
  · rfl

theorem rank_edgeT (p0 : Fin m) {k : ℕ} (col : IncColour τ m) (x y : Fin k) :
    (edgeT p0 col x y).rank = 0 := by
  unfold edgeT
  simp only [rank]
  rw [Nat.max_eq_zero_iff]
  constructor
  · apply Nat.le_zero.mp
    apply rank_bigAnd
    intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨p, -, rfl⟩ := hφ
    split_ifs <;> simp [rank]
  · apply Nat.le_zero.mp
    apply rank_bigAnd
    intro φ hφ
    simp only [List.mem_map] at hφ
    obtain ⟨p, -, rfl⟩ := hφ
    split_ifs <;> simp [rank]

theorem rank_atomT (p0 : Fin m) {k : ℕ} (θ : Fin k → VT m)
    (r : LabelledHost.RelationSymbol (IncColour τ m)) (args : Fin ((Voc τ m).arity r) → Fin k) :
    (atomT p0 θ r args).rank = 0 := by
  cases r with
  | leftSide => simp only [atomT]; split <;> rfl
  | rightSide => simp only [atomT]; split <;> rfl
  | edge col =>
    simp only [atomT]
    split
    · split_ifs
      · exact rank_edgeT p0 col _ _
      · rfl
    · rfl

theorem rank_T2 (p0 : Fin m) (hm1 : 1 ≤ m) {k : ℕ} :
    ∀ (φ : CountingFormula (Voc τ m) k) (θ : Fin k → VT m), (T2 p0 φ θ).rank ≤ m * φ.rank
  | .truth, θ => by simp [T2, rank]
  | .equal i j, θ => by simp only [T2, rank_eqT]; exact Nat.zero_le _
  | .atom r args, θ => (rank_atomT p0 θ r args).trans_le (Nat.zero_le _)
  | .neg φ, θ => by simp only [T2, rank]; exact rank_T2 p0 hm1 φ θ
  | .conj φ ψ, θ => by
    simp only [T2, rank]
    have h1 := rank_T2 p0 hm1 φ θ
    have h2 := rank_T2 p0 hm1 ψ θ
    rw [← Nat.mul_max_mul_left]
    exact max_le_max h1 h2
  | .count i t φ, θ => by
    simp only [T2, rank]
    apply rank_sumGE
    intro c a
    cases c with
    | none =>
      simp only [rank]
      have := rank_T2 p0 hm1 φ (Function.update θ i (some none))
      rw [Nat.mul_succ]
      generalize m * φ.rank = M at *
      omega
    | some s =>
      have h1 := rank_NC (σ := τ) s.val.val (fun p => reg i (clF s.val p)) a
        (T2 p0 φ (Function.update θ i (some (some s))))
      have h2 := rank_T2 p0 hm1 φ (Function.update θ i (some (some s)))
      have hs : s.val.val ≤ m := Nat.le_of_lt_succ s.val.isLt
      simp only
      rw [Nat.mul_succ]
      generalize m * φ.rank = M at *
      omega


section memfv
variable {σ : Vocabulary} {K : ℕ}

theorem mem_fv_bigAnd {x : Fin K} : ∀ l : List (CountingFormula σ K),
    x ∈ (bigAnd l).freeVars → ∃ φ ∈ l, x ∈ φ.freeVars
  | [], h => by simp [bigAnd, freeVars] at h
  | φ :: l, h => by
    simp only [bigAnd, freeVars, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨φ, by simp, h⟩
    · obtain ⟨ψ, hψ, hx⟩ := mem_fv_bigAnd l h
      exact ⟨ψ, by simp [hψ], hx⟩

theorem mem_fv_bigOr {x : Fin K} : ∀ l : List (CountingFormula σ K),
    x ∈ (bigOr l).freeVars → ∃ φ ∈ l, x ∈ φ.freeVars
  | [], h => by simp [bigOr, ff, freeVars] at h
  | φ :: l, h => by
    simp only [bigOr, disj, freeVars, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨φ, by simp, h⟩
    · obtain ⟨ψ, hψ, hx⟩ := mem_fv_bigOr l h
      exact ⟨ψ, by simp [hψ], hx⟩

theorem mem_fv_sumGE {ι : Type} {x : Fin K} (F : ι → ℕ → CountingFormula σ K) :
    ∀ (cs : List ι) (t : ℕ), x ∈ (sumGE F cs t).freeVars → ∃ c a, x ∈ (F c a).freeVars
  | [], t, h => by
    simp only [sumGE] at h
    split_ifs at h <;> simp [freeVars, ff] at h
  | c :: cs, t, h => by
    simp only [sumGE] at h
    obtain ⟨φ, hφ, hx⟩ := mem_fv_bigOr _ h
    simp only [List.mem_map] at hφ
    obtain ⟨a, -, rfl⟩ := hφ
    simp only [freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ⟨c, a, hx⟩
    · exact mem_fv_sumGE F cs _ hx

end memfv

def sz : VT m → ℕ
  | none => 0
  | some none => 1
  | some (some s) => s.val.val

theorem fv_T2 (p0 : Fin m) (hp0 : p0.val = 0) {k : ℕ} :
    ∀ (φ : CountingFormula (Voc τ m) k) (θ : Fin k → VT m) (x : Fin (m*k)),
      x ∈ (T2 p0 φ θ).freeVars → ∃ i ∈ φ.freeVars, ∃ p : Fin m, x = reg i p ∧ p.val < sz (θ i)
  | .truth, θ, x, hx => by simp [T2, freeVars] at hx
  | .equal i j, θ, x, hx => by
    simp only [T2, eqT] at hx
    split at hx
    · rename_i h1 h2
      simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨i, by simp [freeVars], p0, rfl, by rw [h1]; simp [sz, hp0]⟩
      · exact ⟨j, by simp [freeVars], p0, rfl, by rw [h2]; simp [sz, hp0]⟩
    · rename_i s s' h1 h2
      split_ifs at hx with hss
      · subst hss
        obtain ⟨φ, hφ, hx⟩ := mem_fv_bigAnd _ hx
        simp only [List.mem_map] at hφ
        obtain ⟨p, -, rfl⟩ := hφ
        simp only [freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨i, by simp [freeVars], _, rfl, by rw [h1]; exact p.isLt⟩
        · exact ⟨j, by simp [freeVars], _, rfl, by rw [h2]; exact p.isLt⟩
      · simp [ff, freeVars] at hx
    · simp [ff, freeVars] at hx
  | .atom r args, θ, x, hx => by
    cases r with
    | leftSide =>
      simp only [T2, atomT] at hx
      split at hx <;> simp [ff, freeVars] at hx
    | rightSide =>
      simp only [T2, atomT] at hx
      split at hx <;> simp [ff, freeVars] at hx
    | edge col =>
      simp only [T2, atomT] at hx
      split at hx
      · rename_i s h1 h2
        split_ifs at hx with hcs
        · have hx0 : args ⟨0, Nat.zero_lt_two⟩ ∈
              (CountingFormula.atom (LabelledHost.RelationSymbol.edge col) args :
                CountingFormula (Voc τ m) k).freeVars :=
            Finset.mem_image_of_mem args (Finset.mem_univ _)
          have hx1 : args ⟨1, Nat.one_lt_two⟩ ∈
              (CountingFormula.atom (LabelledHost.RelationSymbol.edge col) args :
                CountingFormula (Voc τ m) k).freeVars :=
            Finset.mem_image_of_mem args (Finset.mem_univ _)
          simp only [edgeT, freeVars, Finset.mem_union] at hx
          rcases hx with hx | hx
          · obtain ⟨φ, hφ, hx⟩ := mem_fv_bigAnd _ hx
            simp only [List.mem_map] at hφ
            obtain ⟨p, -, rfl⟩ := hφ
            have hx' : x ∈ ({reg (args ⟨1, Nat.one_lt_two⟩) (clF col.s p),
                reg (args ⟨0, Nat.zero_lt_two⟩) p0} : Finset (Fin (m*k))) := by
              split_ifs at hx <;> simpa [freeVars] using hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with rfl | rfl
            · refine ⟨_, hx1, _, rfl, ?_⟩
              rw [h2]
              simp only [sz]
              have h3 := p.isLt
              have h4 : col.s.val = s.val.val := congrArg Fin.val hcs
              rw [clF_val]
              omega
            · exact ⟨_, hx0, p0, rfl, by rw [h1]; simp [sz, hp0]⟩
          · obtain ⟨φ, hφ, hx⟩ := mem_fv_bigAnd _ hx
            simp only [List.mem_map] at hφ
            obtain ⟨R, -, rfl⟩ := hφ
            have hx' : x ∈ Finset.univ.image
                (fun j => reg (args ⟨1, Nat.one_lt_two⟩) (clF col.s (Fin.cast R.property j))) := by
              split_ifs at hx <;> simpa [freeVars] using hx
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx'
            obtain ⟨j, rfl⟩ := hx'
            refine ⟨_, hx1, _, rfl, ?_⟩
            rw [h2]
            simp only [sz]
            have h3 := (Fin.cast R.property j).isLt
            have h4 : col.s.val = s.val.val := congrArg Fin.val hcs
            rw [clF_val]
            omega
        · simp [ff, freeVars] at hx
      · simp [ff, freeVars] at hx
  | .neg φ, θ, x, hx => by
    simp only [T2, freeVars] at hx ⊢
    exact fv_T2 p0 hp0 φ θ x hx
  | .conj φ ψ, θ, x, hx => by
    simp only [T2, freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨i, hi, p, hxp, hp⟩ := fv_T2 p0 hp0 φ θ x hx
      exact ⟨i, by simp [freeVars, hi], p, hxp, hp⟩
    · obtain ⟨i, hi, p, hxp, hp⟩ := fv_T2 p0 hp0 ψ θ x hx
      exact ⟨i, by simp [freeVars, hi], p, hxp, hp⟩
  | .count i t φ, θ, x, hx => by
    simp only [T2] at hx
    obtain ⟨c, a, hx⟩ := mem_fv_sumGE _ _ _ hx
    cases c with
    | none =>
      simp only [freeVars, Finset.mem_erase] at hx
      obtain ⟨hxi, hx⟩ := hx
      obtain ⟨j, hj, p, rfl, hp⟩ := fv_T2 p0 hp0 φ _ _ hx
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hp
        simp only [sz] at hp
        exact absurd (congrArg (reg j) (Fin.ext (by omega))) hxi
      · rw [Function.update_of_ne hji] at hp
        exact ⟨j, by simp [freeVars, hj, hji], p, rfl, hp⟩
    | some s =>
      simp only at hx
      obtain ⟨hx, hxr⟩ := fv_NC _ _ _ _ _ hx
      obtain ⟨j, hj, p, rfl, hp⟩ := fv_T2 p0 hp0 φ _ _ hx
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hp
        simp only [sz] at hp
        exact absurd (congrArg (reg j) (Fin.ext rfl : clF s.val ⟨p.val, hp⟩ = p)) (hxr _)
      · rw [Function.update_of_ne hji] at hp
        exact ⟨j, by simp [freeVars, hj, hji], p, rfl, hp⟩


/-! ### Part 2 semantics -/

def vt (D : RelStructure τ) : Option (D.U ⊕ IncTuple D m) → VT m
  | none => none
  | some (Sum.inl _) => some none
  | some (Sum.inr t) => some (some t.1)

def EncV (p0 : Fin m) (D : RelStructure τ) :
    Option (D.U ⊕ IncTuple D m) → (Fin m → Option D.U) → Prop
  | none, _ => True
  | some (Sum.inl u), r => r p0 = some u
  | some (Sum.inr t), r => ∀ p : Fin t.1.val.val, r (clF t.1.val p) = some (t.2 p)

def cls (D : RelStructure τ) : D.U ⊕ IncTuple D m → Option (Sm m)
  | Sum.inl _ => none
  | Sum.inr t => some t.1

theorem vt_upd (D : RelStructure τ) {k : ℕ} (e : Fin k → Option (I D m).U) (i : Fin k)
    (w : (I D m).U) :
    (fun j => vt D (Function.update e i (some w) j)) =
      Function.update (fun j => vt D (e j)) i (vt D (some w)) := by
  funext j
  by_cases hj : j = i
  · subst hj; (simp only [Function.update_self]) <;> rfl
  · simp only [Function.update_of_ne hj]

theorem enc_upd_inl (D : RelStructure τ) (p0 : Fin m) {k : ℕ} (e : Fin k → Option (I D m).U)
    (ρ : Fin (m*k) → Option D.U) (hE : ∀ j, EncV p0 D (e j) (fun p => ρ (reg j p)))
    (i : Fin k) (u : D.U) :
    ∀ j, EncV p0 D (Function.update e i (some (Sum.inl u)) j)
      (fun p => Function.update ρ (reg i p0) (some u) (reg j p)) := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    show Function.update ρ (reg j p0) (some u) (reg j p0) = some u
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    have : (fun p => Function.update ρ (reg i p0) (some u) (reg j p)) = fun p => ρ (reg j p) := by
      funext p
      rw [Function.update_of_ne]
      intro h
      exact hj (reg_inj h).1
    rw [this]
    exact hE j

theorem enc_upd_inr (D : RelStructure τ) (p0 : Fin m) {k : ℕ} (e : Fin k → Option (I D m).U)
    (ρ : Fin (m*k) → Option D.U) (hE : ∀ j, EncV p0 D (e j) (fun p => ρ (reg j p)))
    (i : Fin k) (s : Sm m) (f : Fin s.val.val → D.U) :
    ∀ j, EncV p0 D (Function.update e i (some (Sum.inr ⟨s, f⟩)) j)
      (fun p => updR s.val.val ρ (fun q => reg i (clF s.val q)) f (reg j p)) := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    show ∀ p : Fin s.val.val,
      updR s.val.val ρ (fun q => reg j (clF s.val q)) f (reg j (clF s.val p)) = some (f p)
    intro p
    exact updR_eq _ _ _ _ (fun a b h => clF_inj _ (reg_inj h).2) p
  · rw [Function.update_of_ne hj]
    have : (fun p => updR s.val.val ρ (fun q => reg i (clF s.val q)) f (reg j p)) =
        fun p => ρ (reg j p) := by
      funext p
      apply updR_ne
      intro q h
      exact hj (reg_inj h).1.symm
    rw [this]
    exact hE j

theorem holds_atom_left (D : RelStructure τ) {k : ℕ}
    (args : Fin ((Voc τ m).arity LabelledHost.RelationSymbol.leftSide) → Fin k)
    (e : Fin k → Option (I D m).U) :
    (CountingFormula.atom LabelledHost.RelationSymbol.leftSide args :
      CountingFormula (Voc τ m) k).holds (I D m) e ↔
      ∃ u, e (args ⟨0, Nat.one_pos⟩) = some (Sum.inl u) := by
  simp only [holds]
  constructor
  · rintro ⟨a, ha, u, hu⟩
    exact ⟨u, (ha ⟨0, Nat.one_pos⟩).trans (congrArg some hu)⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun _ => Sum.inl u, fun j => ?_, u, rfl⟩
    have hj : j = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (by have h := j.isLt; change j.val < 1 at h; show j.val = 0; omega)
    rw [hj]; exact hu

theorem holds_atom_right (D : RelStructure τ) {k : ℕ}
    (args : Fin ((Voc τ m).arity LabelledHost.RelationSymbol.rightSide) → Fin k)
    (e : Fin k → Option (I D m).U) :
    (CountingFormula.atom LabelledHost.RelationSymbol.rightSide args :
      CountingFormula (Voc τ m) k).holds (I D m) e ↔
      ∃ t, e (args ⟨0, Nat.one_pos⟩) = some (Sum.inr t) := by
  simp only [holds]
  constructor
  · rintro ⟨a, ha, t, ht⟩
    exact ⟨t, (ha ⟨0, Nat.one_pos⟩).trans (congrArg some ht)⟩
  · rintro ⟨t, ht⟩
    refine ⟨fun _ => Sum.inr t, fun j => ?_, t, rfl⟩
    have hj : j = ⟨0, Nat.one_pos⟩ :=
      Fin.ext (by have h := j.isLt; change j.val < 1 at h; show j.val = 0; omega)
    rw [hj]; exact ht

theorem holds_atom_edge (D : RelStructure τ) {k : ℕ} (col : IncColour τ m)
    (args : Fin ((Voc τ m).arity (LabelledHost.RelationSymbol.edge col)) → Fin k)
    (e : Fin k → Option (I D m).U) :
    (CountingFormula.atom (LabelledHost.RelationSymbol.edge col) args :
      CountingFormula (Voc τ m) k).holds (I D m) e ↔
      ∃ u t, e (args ⟨0, Nat.zero_lt_two⟩) = some (Sum.inl u) ∧
        e (args ⟨1, Nat.one_lt_two⟩) = some (Sum.inr t) ∧ (incidence D m).edge col u t := by
  simp only [holds]
  constructor
  · rintro ⟨a, ha, u, t, hu, ht, he⟩
    exact ⟨u, t, (ha ⟨0, Nat.zero_lt_two⟩).trans (congrArg some hu),
      (ha ⟨1, Nat.one_lt_two⟩).trans (congrArg some ht), he⟩
  · rintro ⟨u, t, hu, ht, he⟩
    refine ⟨![Sum.inl u, Sum.inr t], fun j => ?_, u, t, rfl, rfl, he⟩
    match j with
    | ⟨0, _⟩ => exact hu
    | ⟨1, _⟩ => exact ht

theorem edge_iff (D : RelStructure τ) (col : IncColour τ m) (u : D.U) (t : IncTuple D m) :
    (incidence D m).edge col u t ↔ ∃ h : col.s.val = t.1.val.val,
      (∀ j : Fin col.s.val, j ∈ col.positions ↔ t.2 (Fin.cast h j) = u) ∧
      (∀ R : {R : τ.R // τ.arity R = col.s.val}, R ∈ col.symbols ↔
        D.relation R.val (fun j => t.2 (Fin.cast (R.property.trans h) j))) := Iff.rfl

section helpers
variable {σ : Vocabulary} {K : ℕ}

theorem holds_ite_neg (D : RelStructure σ) (c : Prop) [Decidable c] (φ : CountingFormula σ K)
    (e : Fin K → Option D.U) :
    (if c then φ else .neg φ).holds D e ↔ (c ↔ φ.holds D e) := by
  split_ifs with h <;> simp [holds, h]

theorem holds_equal_regs (D : RelStructure σ) (ρ : Fin K → Option D.U) (x y : Fin K) (a b : D.U)
    (hx : ρ x = some a) (hy : ρ y = some b) :
    (CountingFormula.equal x y : CountingFormula σ K).holds D ρ ↔ a = b := by
  simp only [holds, hx, hy]
  constructor
  · rintro ⟨v, h1, h2⟩
    exact (Option.some_injective _ h1).trans (Option.some_injective _ h2).symm
  · rintro rfl; exact ⟨a, rfl, rfl⟩

theorem holds_atom_regs (D : RelStructure σ) (ρ : Fin K → Option D.U) (R : σ.R)
    (args : Fin (σ.arity R) → Fin K) (a : Fin (σ.arity R) → D.U)
    (h : ∀ j, ρ (args j) = some (a j)) :
    (CountingFormula.atom R args).holds D ρ ↔ D.relation R a := by
  simp only [holds]
  constructor
  · rintro ⟨a', ha', hR⟩
    have : a' = a := funext fun j => Option.some_injective _ ((ha' j).symm.trans (h j))
    rw [← this]; exact hR
  · intro hR; exact ⟨a, h, hR⟩

end helpers


theorem edgeT_correct (D : RelStructure τ) (p0 : Fin m) {k : ℕ} (col : IncColour τ m) (x y : Fin k)
    (ρ : Fin (m*k) → Option D.U) (u : D.U) (S1 : Sm m) (f : Fin S1.val.val → D.U)
    (hx : ρ (reg x p0) = some u) (hy : ∀ p, ρ (reg y (clF S1.val p)) = some (f p)) :
    (incidence D m).edge col u ⟨S1, f⟩ ↔
      (if col.s = S1.val then edgeT p0 col x y else ff).holds D ρ := by
  rw [edge_iff]
  obtain ⟨cs, cpos, positions, cne, symbols⟩ := col
  by_cases hc : cs = S1.val
  · subst hc
    rw [if_pos rfl]
    simp only [edgeT, holds_conj, holds_bigAnd]
    constructor
    · rintro ⟨h, hpos, hsym⟩
      constructor
      · intro φ hφ
        rw [List.mem_map] at hφ
        obtain ⟨p, -, rfl⟩ := hφ
        rw [holds_ite_neg, holds_equal_regs D ρ _ _ (f p) u (hy p) hx]
        simpa using hpos p
      · intro φ hφ
        rw [List.mem_map] at hφ
        obtain ⟨R, -, rfl⟩ := hφ
        rw [holds_ite_neg, holds_atom_regs D ρ R.val _ (fun j => f (Fin.cast R.property j))
          (fun j => hy _)]
        exact hsym R
    · rintro ⟨h1, h2⟩
      refine ⟨trivial, fun p => ?_, fun R => ?_⟩
      · have := h1 _ (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩)
        rw [holds_ite_neg, holds_equal_regs D ρ _ _ (f p) u (hy p) hx] at this
        simpa using this
      · have := h2 _ (List.mem_map.2 ⟨R, Finset.mem_toList.2 (Finset.mem_univ R), rfl⟩)
        rw [holds_ite_neg, holds_atom_regs D ρ R.val _ (fun j => f (Fin.cast R.property j))
          (fun j => hy _)] at this
        exact this
  · rw [if_neg hc]
    constructor
    · rintro ⟨h, -, -⟩
      exact absurd (Fin.ext h) hc
    · intro h; exact absurd h (holds_ff D ρ)

theorem mem_filter_of' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h1 : a ∈ s) (h2 : p a) : a ∈ @Finset.filter α p inst s := Finset.mem_filter.2 ⟨h1, h2⟩

theorem of_mem_filter' {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst s) : a ∈ s ∧ p a := Finset.mem_filter.1 h

theorem holds_T2 (D : RelStructure τ) (p0 : Fin m) {k : ℕ} :
    ∀ (φ : CountingFormula (Voc τ m) k) (e : Fin k → Option (I D m).U)
      (ρ : Fin (m*k) → Option D.U),
      (∀ i, EncV p0 D (e i) (fun p => ρ (reg i p))) →
      (φ.holds (I D m) e ↔ (T2 p0 φ (fun i => vt D (e i))).holds D ρ) := by
  intro φ
  induction φ with
  | truth => intro e ρ _; simp [T2, holds]
  | equal i j =>
    intro e ρ hE
    have hEi := hE i
    have hEj := hE j
    show (∃ w, e i = some w ∧ e j = some w) ↔ _
    simp only [T2, eqT]
    rcases hei : e i with _ | (u | t) <;> rcases hej : e j with _ | (u' | t') <;>
      rw [hei] at hEi <;> rw [hej] at hEj <;> simp only [vt]
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · simp only [EncV] at hEi hEj
      rw [holds_equal_regs D ρ _ _ u u' hEi hEj]
      constructor
      · rintro ⟨w, h1, h2⟩
        cases h1; cases h2; rfl
      · rintro rfl; exact ⟨_, rfl, rfl⟩
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · exact ⟨fun ⟨_, h1, h2⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
    · obtain ⟨S1, f⟩ := t
      obtain ⟨S2, f'⟩ := t'
      simp only [EncV] at hEi hEj
      by_cases hS : S1 = S2
      · subst hS
        rw [if_pos rfl, holds_bigAnd]
        constructor
        · rintro ⟨w, h1, h2⟩
          have hff : f = f' := by
            cases h1; cases h2; rfl
          subst hff
          intro φ hφ
          rw [List.mem_map] at hφ
          obtain ⟨p, -, rfl⟩ := hφ
          exact (holds_equal_regs D ρ _ _ _ _ (hEi p) (hEj p)).2 rfl
        · intro h
          have hff : f = f' := by
            funext p
            exact (holds_equal_regs D ρ _ _ _ _ (hEi p) (hEj p)).1
              (h _ (List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩))
          subst hff
          exact ⟨_, rfl, rfl⟩
      · rw [if_neg hS]
        constructor
        · rintro ⟨w, h1, h2⟩
          cases h1; cases h2; exact absurd rfl hS
        · intro h; exact absurd h (holds_ff D ρ)
  | atom r args =>
    intro e ρ hE
    cases r with
    | leftSide =>
      rw [holds_atom_left]
      show _ ↔ (atomT p0 (fun i => vt D (e i)) LabelledHost.RelationSymbol.leftSide args).holds D ρ
      simp only [atomT]
      rcases hx : e (args ⟨0, Nat.one_pos⟩) with _ | (u | t)
      · exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun _ => trivial, fun _ => ⟨u, rfl⟩⟩
      · exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd h (holds_ff D ρ)⟩
    | rightSide =>
      rw [holds_atom_right]
      show _ ↔ (atomT p0 (fun i => vt D (e i)) LabelledHost.RelationSymbol.rightSide args).holds D ρ
      simp only [atomT]
      rcases hx : e (args ⟨0, Nat.one_pos⟩) with _ | (u | t)
      · exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun _ => trivial, fun _ => ⟨t, rfl⟩⟩
    | edge col =>
      rw [holds_atom_edge]
      show _ ↔ (atomT p0 (fun i => vt D (e i)) (LabelledHost.RelationSymbol.edge col) args).holds D ρ
      simp only [atomT]
      have hEx := hE (args ⟨0, Nat.zero_lt_two⟩)
      have hEy := hE (args ⟨1, Nat.one_lt_two⟩)
      rcases hx : e (args ⟨0, Nat.zero_lt_two⟩) with _ | (u | t) <;>
        rcases hy : e (args ⟨1, Nat.one_lt_two⟩) with _ | (u' | t') <;>
        rw [hx] at hEx <;> rw [hy] at hEy <;> simp only [vt]
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · obtain ⟨S1, f⟩ := t'
        simp only [EncV] at hEx hEy
        rw [← edgeT_correct D p0 col _ _ ρ u S1 f hEx hEy]
        constructor
        · rintro ⟨u0, t0, h1, h2, h3⟩
          cases h1; cases h2; exact h3
        · intro h; exact ⟨u, ⟨S1, f⟩, rfl, rfl, h⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
      · exact ⟨fun ⟨_, _, h1, h2, _⟩ => (by cases h1 <;> cases h2), fun h => absurd h (holds_ff D ρ)⟩
  | neg φ ih =>
    intro e ρ hE
    simp only [T2, holds]
    rw [ih e ρ hE]
  | conj φ ψ ih1 ih2 =>
    intro e ρ hE
    simp only [T2, holds]
    rw [ih1 e ρ hE, ih2 e ρ hE]
  | count i t φ ih =>
    intro e ρ hE
    rw [holds_count]
    simp only [T2]
    rw [holds_sumGE D ρ _ (fun c => ((Finset.univ.filter fun w : (I D m).U =>
        φ.holds (I D m) (Function.update e i (some w))).filter (fun w => cls D w = c)).card)]
    · rw [Finset.sum_map_toList]
      refine Iff.of_eq (congrArg (t ≤ ·) ?_)
      exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
    · intro c _ a
      cases c with
      | none =>
        dsimp only
        rw [holds_count]
        refine Iff.of_eq (congrArg (a ≤ ·) ?_)
        have h1 : (Finset.univ.filter fun u : D.U =>
            (T2 p0 φ (Function.update (fun j => vt D (e j)) i (some none))).holds D
              (Function.update ρ (reg i p0) (some u))) =
            Finset.univ.filter fun u : D.U =>
              φ.holds (I D m) (Function.update e i (some (Sum.inl u))) := by
          apply Finset.filter_congr
          intro u _
          rw [ih _ _ (enc_upd_inl D p0 e ρ hE i u)]
          exact Iff.of_eq (congrArg (fun θ => (T2 p0 φ θ).holds D
            (Function.update ρ (reg i p0) (some u))) (vt_upd D e i (Sum.inl u))).symm
        refine (congrArg Finset.card h1).trans ?_
        apply Finset.card_bij (fun u _ => (Sum.inl u : (I D m).U))
        · intro u hu
          exact mem_filter_of' (mem_filter_of' (Finset.mem_univ _) (of_mem_filter' hu).2) rfl
        · intro u1 _ u2 _ h
          cases h; rfl
        · intro w hw
          obtain ⟨hw1, hw2⟩ := of_mem_filter' hw
          rcases w with u | t
          · exact ⟨u, mem_filter_of' (Finset.mem_univ _) (of_mem_filter' hw1).2, rfl⟩
          · exact absurd hw2 (Option.some_ne_none _)
      | some s =>
        dsimp only
        rw [holds_NC]
        refine Iff.of_eq (congrArg (a ≤ ·) ?_)
        have h1 : (Finset.univ.filter fun f : Fin s.val.val → D.U =>
            (T2 p0 φ (Function.update (fun j => vt D (e j)) i (some (some s)))).holds D
              (updR s.val.val ρ (fun p => reg i (clF s.val p)) f)) =
            Finset.univ.filter fun f =>
              φ.holds (I D m) (Function.update e i (some (Sum.inr ⟨s, f⟩))) := by
          apply Finset.filter_congr
          intro f _
          rw [ih _ _ (enc_upd_inr D p0 e ρ hE i s f)]
          exact Iff.of_eq (congrArg (fun θ => (T2 p0 φ θ).holds D
            (updR s.val.val ρ (fun p => reg i (clF s.val p)) f))
            (vt_upd D e i (Sum.inr ⟨s, f⟩))).symm
        refine (congrArg Finset.card h1).trans ?_
        apply Finset.card_bij (fun f _ => (Sum.inr ⟨s, f⟩ : (I D m).U))
        · intro f hf
          exact mem_filter_of' (mem_filter_of' (Finset.mem_univ _) (of_mem_filter' hf).2) rfl
        · intro f1 _ f2 _ h
          cases h; rfl
        · intro w hw
          obtain ⟨hw1, hw2⟩ := of_mem_filter' hw
          rcases w with u | ⟨S1, f⟩
          · exact absurd hw2.symm (Option.some_ne_none _)
          · have hS : S1 = s := Option.some.inj hw2
            subst hS
            exact ⟨f, mem_filter_of' (Finset.mem_univ _) (of_mem_filter' hw1).2, rfl⟩

theorem part2 (hm1 : 1 ≤ m) {k q : ℕ} (A B : RelStructure τ)
    (h : countingEquiv A B (m*k) (m*q)) : countingEquiv (I A m) (I B m) k q := by
  intro φ hfv hrank
  let p0 : Fin m := ⟨0, hm1⟩
  have hfv' : (T2 p0 φ (fun _ => none)).freeVars = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i, hi, -⟩ := fv_T2 p0 rfl φ _ x hx
    rw [hfv] at hi
    exact Finset.notMem_empty _ hi
  have hrank' : (T2 p0 φ (fun _ => none)).rank ≤ m * q :=
    (rank_T2 p0 hm1 φ _).trans (Nat.mul_le_mul_left m hrank)
  have hA := holds_T2 A p0 φ (fun _ => none) (fun _ => none) (fun _ => trivial)
  have hB := holds_T2 B p0 φ (fun _ => none) (fun _ => none) (fun _ => trivial)
  rw [hA, hB]
  exact h _ hfv' hrank'

end P2M_32860031

theorem solution (τ : Vocabulary) (m k q : ℕ)
    (hm : ∀ R, τ.arity R ≤ m) (hk : 1 ≤ k) (hq : 1 ≤ q) (A B : RelStructure τ) :
    (countingEquiv (incidence A m).structureOf (incidence B m).structureOf (k+1) (q+1) →
      countingEquiv A B k q) ∧
    (1 ≤ m → countingEquiv A B (m*k) (m*q) →
      countingEquiv (incidence A m).structureOf (incidence B m).structureOf k q) :=
  ⟨P2M_32860031.part1 hm A B, fun hm1 h => P2M_32860031.part2 hm1 A B h⟩

