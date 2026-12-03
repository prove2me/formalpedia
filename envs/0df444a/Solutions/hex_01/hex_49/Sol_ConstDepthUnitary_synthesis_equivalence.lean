-- Prove2me | solution 1 for ConstDepthUnitary.synthesis_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T20:40:54.147778+00:00
-- url     : https://prove2.me/submissions/f2dc0947-030c-40e0-9024-f8386a08ac44

import Mathlib
import Definitions.hex_72.hex_f9.Def_ConstDepthUnitary_Synth

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

attribute [default_instance 150] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid


namespace ConstDepthUnitary.SynthEquivAux

open Matrix

/-! ### Relabelling wires -/

section Relabel

variable {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- The permutation matrix of a wire relabelling `σ : W ≃ W'`: `|x⟩ ↦ |x ∘ σ⁻¹⟩`. -/
noncomputable def P (σ : W ≃ W') : Matrix (W' → Bool) (W → Bool) ℂ :=
  Matrix.of fun x' y => if y = x' ∘ σ then 1 else 0

theorem P_mul_apply (σ : W ≃ W') {X : Type} [Fintype X] (M : Matrix (W → Bool) X ℂ)
    (x' : W' → Bool) (z : X) : (P σ * M) x' z = M (x' ∘ σ) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x' ∘ σ)]
  · simp [P]
  · intro b _ hb; simp [P, hb]
  · simp

theorem PH_mul_apply (σ : W ≃ W') {X : Type} [Fintype X] (M : Matrix (W' → Bool) X ℂ)
    (y : W → Bool) (z : X) : ((P σ)ᴴ * M) y z = M (y ∘ σ.symm) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ σ.symm)]
  · simp [P, Function.comp_assoc]
  · intro b _ hb
    have : ¬ y = b ∘ σ := by
      rintro rfl; apply hb; funext v; simp
    simp [P, this]
  · simp

theorem mul_PH_apply (σ : W ≃ W') {X : Type} [Fintype X] (M : Matrix X (W → Bool) ℂ)
    (z : X) (x' : W' → Bool) : (M * (P σ)ᴴ) z x' = M z (x' ∘ σ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x' ∘ σ)]
  · simp [P]
  · intro b _ hb; simp [P, hb]
  · simp

theorem P_mul_PH (σ : W ≃ W') : P σ * (P σ)ᴴ = 1 := by
  ext x' z'
  rw [P_mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  simp only [P, Matrix.of_apply]
  by_cases h : x' = z'
  · subst h; simp
  · have : ¬ x' ∘ σ = z' ∘ σ := fun h' => h (by
      funext v; have := congrFun h' (σ.symm v); simpa using this)
    simp [h, this]

theorem PH_mul_P (σ : W ≃ W') : (P σ)ᴴ * P σ = 1 := by
  ext y z
  rw [PH_mul_apply, Matrix.one_apply]
  simp only [P, Matrix.of_apply]
  by_cases h : y = z
  · subst h; simp [Function.comp_assoc]
  · have : ¬ z = (y ∘ σ.symm) ∘ σ := by
      intro h'; apply h; rw [h']; funext v; simp
    simp [h, this]

/-- Conjugation by `P σ`. -/
noncomputable def conjP (σ : W ≃ W') (M : Matrix (W → Bool) (W → Bool) ℂ) :
    Matrix (W' → Bool) (W' → Bool) ℂ := P σ * M * (P σ)ᴴ

theorem conjP_apply (σ : W ≃ W') (M : Matrix (W → Bool) (W → Bool) ℂ) (x' z' : W' → Bool) :
    conjP σ M x' z' = M (x' ∘ σ) (z' ∘ σ) := by
  rw [conjP, mul_PH_apply, P_mul_apply]

theorem conjP_mul (σ : W ≃ W') (A B : Matrix (W → Bool) (W → Bool) ℂ) :
    conjP σ (A * B) = conjP σ A * conjP σ B := by
  simp only [conjP, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P σ)ᴴ (P σ), PH_mul_P, Matrix.one_mul]

theorem conjP_one (σ : W ≃ W') : conjP σ (1 : Matrix (W → Bool) (W → Bool) ℂ) = 1 := by
  rw [conjP, Matrix.mul_one, P_mul_PH]

theorem conjP_prod (σ : W ≃ W') (L : List (Matrix (W → Bool) (W → Bool) ℂ)) :
    conjP σ L.prod = (L.map (conjP σ)).prod := by
  induction L with
  | nil => simp [conjP_one]
  | cons A L ih => simp [conjP_mul, ih]

theorem comp_eq_iff (σ : W ≃ W') (x y : W' → Bool) : x ∘ σ = y ∘ σ ↔ x = y := by
  constructor
  · intro h; funext v; have := congrFun h (σ.symm v); simpa using this
  · rintro rfl; rfl

/-- Relabel a gate. -/
def Gate.map (σ : W ≃ W') : Gate W → Gate W'
  | .one q u => .one (σ q) u
  | .two p q h u => .two (σ p) (σ q) (σ.injective.ne h) u
  | .fanout c T hc hT => .fanout (σ c) (T.map σ.toEmbedding) (by simpa using hc) (hT.map)

theorem Gate.support_map (σ : W ≃ W') (g : Gate W) :
    (Gate.map σ g).support = g.support.map σ.toEmbedding := by
  cases g <;> simp [Gate.map, Gate.support, Finset.map_insert]

theorem Gate.isStandard_map (σ : W ≃ W') (g : Gate W) :
    (Gate.map σ g).IsStandard ↔ g.IsStandard := by
  cases g <;> simp [Gate.map, Gate.IsStandard]

theorem Gate.matrix_map (σ : W ≃ W') (g : Gate W) :
    (Gate.map σ g).matrix = conjP σ g.matrix := by
  ext x' z'
  rw [conjP_apply]
  cases g with
  | one q u =>
    simp only [Gate.map, Gate.matrix, Matrix.of_apply, Function.comp_apply]
    congr 1
    apply propext
    constructor
    · intro h v hv; exact h (σ v) (fun h' => hv (σ.injective h'))
    · intro h v hv
      have := h (σ.symm v) (fun h' => hv (by rw [← h']; simp))
      simpa using this
  | two p q hpq u =>
    simp only [Gate.map, Gate.matrix, Matrix.of_apply, Function.comp_apply]
    congr 1
    apply propext
    constructor
    · intro h v hv1 hv2
      exact h (σ v) (fun h' => hv1 (σ.injective h')) (fun h' => hv2 (σ.injective h'))
    · intro h v hv1 hv2
      have := h (σ.symm v) (fun h' => hv1 (by rw [← h']; simp))
        (fun h' => hv2 (by rw [← h']; simp))
      simpa using this
  | fanout c T hc hT =>
    simp only [Gate.map, Gate.matrix, Matrix.of_apply]
    congr 1
    apply propext
    rw [← comp_eq_iff σ x']
    constructor
    · intro h; funext v
      have := congrFun h v
      simpa [Gate.fanoutMap] using this
    · intro h; funext v
      have := congrFun h v
      simpa [Gate.fanoutMap] using this

/-- Relabel a layer. -/
def Layer.map (σ : W ≃ W') (l : Layer W) : Layer W' where
  gates := l.gates.map (Gate.map σ)
  disjoint := by
    rw [List.pairwise_map]
    refine l.disjoint.imp fun {g h} hgh => ?_
    rw [Gate.support_map, Gate.support_map]
    exact (Finset.disjoint_map _).2 hgh

theorem Layer.matrix_map (σ : W ≃ W') (l : Layer W) :
    (Layer.map σ l).matrix = conjP σ l.matrix := by
  simp only [Layer.matrix, Layer.map, conjP_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact Gate.matrix_map σ g

/-- Relabel a circuit. -/
def Circuit.relabel (σ : W ≃ W') (C : Circuit W) : Circuit W' := C.map (Layer.map σ)

theorem Circuit.matrix_relabel (σ : W ≃ W') (C : Circuit W) :
    (Circuit.relabel σ C).matrix = conjP σ C.matrix := by
  induction C with
  | nil => simp [Circuit.relabel, Circuit.matrix, conjP_one]
  | cons l C ih =>
    simp only [Circuit.relabel, List.map_cons, Circuit.matrix] at ih ⊢
    rw [ih, Layer.matrix_map, conjP_mul]

theorem Circuit.size_relabel (σ : W ≃ W') (C : Circuit W) :
    (Circuit.relabel σ C).size = C.size := by
  simp [Circuit.relabel, Circuit.size, Layer.map, Function.comp_def]

theorem Circuit.depth_relabel (σ : W ≃ W') (C : Circuit W) :
    (Circuit.relabel σ C).depth = C.depth := by
  simp [Circuit.relabel, Circuit.depth]

theorem Circuit.isStandard_relabel (σ : W ≃ W') (C : Circuit W) (h : C.IsStandard) :
    (Circuit.relabel σ C).IsStandard := by
  intro l hl g hg
  simp only [Circuit.relabel, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  simp only [Layer.map, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact (Gate.isStandard_map σ g₀).2 (h l₀ hl₀ g₀ hg₀)

/-! Oracle circuits -/

variable {t : ℕ}

def OGate.map (σ : W ≃ W') : OGate W t → OGate W' t
  | .gate g => .gate (Gate.map σ g)
  | .query w => .query (w.trans σ.toEmbedding)

theorem OGate.support_map (σ : W ≃ W') (g : OGate W t) :
    (OGate.map σ g).support = g.support.map σ.toEmbedding := by
  cases g with
  | gate g => simp [OGate.map, OGate.support, Gate.support_map]
  | query w => simp [OGate.map, OGate.support, Finset.map_map]

theorem OGate.matrix_map (σ : W ≃ W') (O : Matrix (Fin t → Bool) (Fin t → Bool) ℂ)
    (g : OGate W t) : (OGate.map σ g).matrix O = conjP σ (g.matrix O) := by
  cases g with
  | gate g => simp [OGate.map, OGate.matrix, Gate.matrix_map]
  | query w =>
    ext x' z'
    rw [conjP_apply]
    simp only [OGate.map, OGate.matrix, Matrix.of_apply, Function.comp_apply]
    congr 1
    · apply propext
      constructor
      · intro h v hv
        exact h (σ v) (fun i h' => hv i (σ.injective (by simpa using h')))
      · intro h v hv
        have := h (σ.symm v) (fun i h' => hv i (by simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]; rw [h']; simp))
        simpa using this

theorem OGate.isStandard_map (σ : W ≃ W') (g : OGate W t) :
    (OGate.map σ g).IsStandard ↔ g.IsStandard := by
  cases g with
  | gate g => simp [OGate.map, OGate.IsStandard, Gate.isStandard_map]
  | query w => simp [OGate.map, OGate.IsStandard]

theorem OGate.queryCount_map (σ : W ≃ W') (g : OGate W t) :
    (OGate.map σ g).queryCount = g.queryCount := by
  cases g <;> rfl

def OLayer.map (σ : W ≃ W') (l : OLayer W t) : OLayer W' t where
  gates := l.gates.map (OGate.map σ)
  disjoint := by
    rw [List.pairwise_map]
    refine l.disjoint.imp fun {g h} hgh => ?_
    rw [OGate.support_map, OGate.support_map]
    exact (Finset.disjoint_map _).2 hgh

def OCircuit.relabel (σ : W ≃ W') (C : OCircuit W t) : OCircuit W' t := C.map (OLayer.map σ)

theorem OCircuit.matrix_relabel (σ : W ≃ W') (O : Matrix (Fin t → Bool) (Fin t → Bool) ℂ)
    (C : OCircuit W t) : (OCircuit.relabel σ C).matrix O = conjP σ (C.matrix O) := by
  induction C with
  | nil => simp [OCircuit.relabel, OCircuit.matrix, conjP_one]
  | cons l C ih =>
    simp only [OCircuit.relabel, List.map_cons, OCircuit.matrix] at ih ⊢
    rw [ih, conjP_mul, conjP_prod]
    congr 1
    simp only [OLayer.map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    exact OGate.matrix_map σ O g

theorem OCircuit.size_relabel (σ : W ≃ W') (C : OCircuit W t) :
    (OCircuit.relabel σ C).size = C.size := by
  simp [OCircuit.relabel, OCircuit.size, OLayer.map, Function.comp_def]

theorem OCircuit.depth_relabel (σ : W ≃ W') (C : OCircuit W t) :
    (OCircuit.relabel σ C).depth = C.depth := by
  simp [OCircuit.relabel, OCircuit.depth]

theorem OCircuit.queries_relabel (σ : W ≃ W') (C : OCircuit W t) :
    (OCircuit.relabel σ C).queries = C.queries := by
  simp [OCircuit.relabel, OCircuit.queries, OLayer.map, Function.comp_def, OGate.queryCount_map]

theorem OCircuit.isStandard_relabel (σ : W ≃ W') (C : OCircuit W t) (h : C.IsStandard) :
    (OCircuit.relabel σ C).IsStandard := by
  intro l hl g hg
  simp only [OCircuit.relabel, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  simp only [OLayer.map, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact (OGate.isStandard_map σ g₀).2 (h l₀ hl₀ g₀ hg₀)

end Relabel

end ConstDepthUnitary.SynthEquivAux





namespace ConstDepthUnitary.SynthEquivAux

open Matrix

/-! ### One-qubit gates as matrices -/

section OneQubit

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The matrix of a one-qubit gate `k` on wire `e` (the formula of `Gate.matrix`). -/
noncomputable def oneMat (e : W) (k : Matrix Bool Bool ℂ) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if ∀ v, v ≠ e → x v = y v then k (x e) (y e) else 0

theorem gate_one_matrix (e : W) (u : Matrix.unitaryGroup Bool ℂ) :
    (Gate.one e u).matrix = oneMat e (u : Matrix Bool Bool ℂ) := rfl

theorem sum_agree (e : W) (x : W → Bool) (F : (W → Bool) → ℂ) :
    ∑ y, (if ∀ v, v ≠ e → x v = y v then F y else 0) = ∑ b : Bool, F (Function.update x e b) := by
  rw [← Finset.sum_filter]
  have hs : Finset.univ.filter (fun y : W → Bool => ∀ v, v ≠ e → x v = y v) =
      Finset.univ.image (Function.update x e) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y e, ?_⟩
      funext v
      by_cases hv : v = e
      · subst hv; simp
      · simp [hv, h v hv]
    · rintro ⟨b, rfl⟩ v hv
      simp [hv]
  rw [hs, Finset.sum_image]
  intro a _ b _ hab
  have := congrFun hab e
  simpa using this

theorem agree_update_iff (e : W) (x z : W → Bool) (b : Bool) :
    (∀ v, v ≠ e → Function.update x e b v = z v) ↔ (∀ v, v ≠ e → x v = z v) := by
  constructor
  · intro h v hv; have := h v hv; simpa [hv] using this
  · intro h v hv; simpa [hv] using h v hv

theorem oneMat_mul (e : W) (a b : Matrix Bool Bool ℂ) :
    oneMat e a * oneMat e b = oneMat e (a * b) := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [oneMat, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree e x (fun y => a (x e) (y e) *
    (if ∀ v, v ≠ e → y v = z v then b (y e) (z e) else 0))]
  simp only [agree_update_iff, Function.update_self]
  split_ifs with h
  · rw [Matrix.mul_apply]
  · simp

theorem oneMat_one (e : W) : oneMat e (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x z
  simp only [oneMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; funext v
      by_cases hv : v = e
      · rw [hv]; exact h2
      · exact h1 v hv
    all_goals rfl

theorem oneMat_conjTranspose (e : W) (a : Matrix Bool Bool ℂ) :
    (oneMat e a)ᴴ = oneMat e aᴴ := by
  ext x z
  simp only [oneMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ v, v ≠ e → z v = x v) ↔ (∀ v, v ≠ e → x v = z v) :=
    ⟨fun h v hv => (h v hv).symm, fun h v hv => (h v hv).symm⟩
  by_cases h : ∀ v, v ≠ e → x v = z v
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, star_zero]

open scoped Matrix.Norms.L2Operator in
/-- Matrices with `Aᴴ A = 1` have operator norm at most `1`. -/
theorem norm_le_one_of_isometry {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix n n ℂ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul] at this
    nlinarith [norm_nonneg (1 : Matrix n n ℂ)]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h2
  nlinarith [norm_nonneg A]

end OneQubit

/-! ### The ancilla embedding -/

section Anc

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

theorem ancEmbed_eq (y : S ⊕ A → Bool) (x : S → Bool) :
    ancEmbed S A y x = if y = Sum.elim x (fun _ => false) then 1 else 0 := by
  simp only [ancEmbed, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨rfl, h⟩
    funext v
    cases v with
    | inl s => rfl
    | inr a => simp [h a]
  · rintro rfl
    simp

theorem mul_ancEmbed_apply {X : Type} [Fintype X] (M : Matrix X (S ⊕ A → Bool) ℂ) (a : X)
    (x : S → Bool) : (M * ancEmbed S A) a x = M a (Sum.elim x (fun _ => false)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.elim x (fun _ => false))]
  · simp [ancEmbed_eq]
  · intro b _ hb; simp [ancEmbed_eq, hb]
  · simp

theorem ancEmbed_mul_apply {X : Type} [Fintype X] (V : Matrix (S → Bool) X ℂ)
    (y : S ⊕ A → Bool) (x : X) :
    (ancEmbed S A * V) y x =
      if ∀ a, y (Sum.inr a) = false then V (fun s => y (Sum.inl s)) x else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun s => y (Sum.inl s))]
  · simp only [ancEmbed, Matrix.of_apply, true_and]
    split_ifs <;> simp
  · intro b _ hb
    simp only [ancEmbed, Matrix.of_apply]
    rw [if_neg (fun h => hb h.1.symm), zero_mul]
  · simp

end Anc

/-! ### The extra qubit -/

section Extra

variable {q m : ℕ}

def sigF : Fin (q + 1) ⊕ Fin m → Fin q ⊕ Fin (m + 1)
  | .inl i => Fin.cases (Sum.inr 0) (fun i' => Sum.inl i') i
  | .inr j => .inr j.succ

def sigB : Fin q ⊕ Fin (m + 1) → Fin (q + 1) ⊕ Fin m
  | .inl i => .inl i.succ
  | .inr j => Fin.cases (Sum.inl 0) (fun j' => Sum.inr j') j

/-- Moving qubit `0` of the target register to ancilla `0`. -/
def sig (q m : ℕ) : (Fin (q + 1) ⊕ Fin m) ≃ (Fin q ⊕ Fin (m + 1)) where
  toFun := sigF
  invFun := sigB
  left_inv := by
    intro x
    rcases x with i | j
    · refine Fin.cases ?_ (fun i' => ?_) i <;> simp [sigF, sigB]
    · simp [sigF, sigB]
  right_inv := by
    intro x
    rcases x with i | j
    · simp [sigF, sigB]
    · refine Fin.cases ?_ (fun j' => ?_) j <;> simp [sigF, sigB]

/-- The isometry `|x⟩ ↦ (k|0⟩) ⊗ |x⟩`, the extra qubit first. -/
noncomputable def Jk (k : Matrix Bool Bool ℂ) : Matrix (Fin (q + 1) → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun z x => if Fin.tail z = x then k (z 0) false else 0

theorem sum_cons (F : (Fin (q + 1) → Bool) → ℂ) :
    ∑ z, F z = ∑ b : Bool, ∑ t : Fin q → Bool, F (Fin.cons b t) := by
  rw [← (Fin.consEquiv fun _ : Fin (q + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem Jk_isometry (k : Matrix Bool Bool ℂ) (hk : star k * k = 1) :
    (Jk (q := q) k)ᴴ * Jk (q := q) k = (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  ext x x'
  rw [Matrix.mul_apply, sum_cons, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, Jk, Matrix.of_apply, Fin.tail_cons, Fin.cons_zero]
  have hk' := congrFun (congrFun hk false) false
  rw [Matrix.mul_apply, Fintype.sum_bool] at hk'
  simp only [Matrix.star_apply, Matrix.one_apply_eq] at hk'
  by_cases h : x = x'
  · subst h
    simp only [if_true, Fintype.sum_bool]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single x]
    · simpa [Complex.star_def] using hk'
    all_goals first
      | (intro b _ hb; simp [hb])
      | simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t = x
    · subst ht; simp [h]
    · simp [ht]

/-- The key identity `P_σᴴ (k on the new ancilla) E' = E J_k`. -/
theorem key_identity (k : Matrix Bool Bool ℂ) :
    (P (sig q m))ᴴ * (oneMat (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) k * ancEmbed (Fin q) (Fin (m + 1))) =
      ancEmbed (Fin (q + 1)) (Fin m) * Jk k := by
  refine Matrix.ext fun y x => ?_
  rw [PH_mul_apply, mul_ancEmbed_apply]
  erw [ancEmbed_mul_apply]
  simp only [oneMat, Jk, Matrix.of_apply, Function.comp_apply]
  have he : (sig q m).symm (Sum.inr 0) = Sum.inl 0 := rfl
  rw [he]
  have hiff : (∀ v, v ≠ (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) →
      y ((sig q m).symm v) = Sum.elim x (fun _ => false) v) ↔
      ((∀ a, y (Sum.inr a) = false) ∧ Fin.tail (fun s => y (Sum.inl s)) = x) := by
    constructor
    · intro h
      refine ⟨fun a => ?_, ?_⟩
      · have := h (Sum.inr a.succ) (by simp [Fin.succ_ne_zero])
        simpa [sig, sigB] using this
      · funext i
        have := h (Sum.inl i) (by simp)
        simpa [sig, sigB, Fin.tail] using this
    · rintro ⟨h1, h2⟩ v hv
      rcases v with i | j
      · rw [← h2]; simp [sig, sigB, Fin.tail]
      · revert hv
        refine Fin.cases (fun hv => absurd rfl hv) (fun j' _ => ?_) j
        simpa [sig, sigB] using h1 j'
  by_cases h : (∀ a, y (Sum.inr a) = false) ∧ Fin.tail (fun s => y (Sum.inl s)) = x
  · rw [if_pos (hiff.2 h), if_pos h.1, if_pos h.2]
    rfl
  · rw [if_neg (fun h' => h (hiff.1 h'))]
    by_cases h1 : ∀ a, y (Sum.inr a) = false
    · rw [if_pos h1, if_neg (fun h2 => h ⟨h1, h2⟩)]
    · rw [if_neg h1]

end Extra

end ConstDepthUnitary.SynthEquivAux




namespace ConstDepthUnitary.SynthEquivAux

open Matrix

section Wrap

variable {q m : ℕ}

local notation "Eo" => ancEmbed (Fin (q + 1)) (Fin m)
local notation "En" => ancEmbed (Fin q) (Fin (m + 1))
local notation "eW" => (Sum.inr 0 : Fin q ⊕ Fin (m + 1))

theorem gate_side (k : Matrix Bool Bool ℂ) :
    oneMat eW k * En = P (sig q m) * (Eo * Jk k) := by
  rw [← key_identity k, ← Matrix.mul_assoc, P_mul_PH, Matrix.one_mul]

/-- The error identity: wrapping a relabelled circuit `M` between `g` and `h` on the new ancilla. -/
theorem wrap_identity (M : Matrix (Fin (q + 1) ⊕ Fin m → Bool) (Fin (q + 1) ⊕ Fin m → Bool) ℂ)
    (V : Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℂ)
    (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (g h : Matrix Bool Bool ℂ)
    (hh : h * star h = 1) (hJ : Jk (star h) * U = V * Jk g) :
    (oneMat eW h * conjP (sig q m) M * oneMat eW g) * En - En * U =
      oneMat eW h * (P (sig q m) * ((M * Eo - Eo * V) * Jk g)) := by
  have k1 := gate_side (q := q) (m := m) g
  have k2 := gate_side (q := q) (m := m) (star h)
  have k3 : oneMat eW h * oneMat eW (star h) = 1 := by rw [oneMat_mul, hh, oneMat_one]
  have hEn : En = oneMat eW h * (P (sig q m) * (Eo * Jk (star h))) := by
    rw [← k2, ← Matrix.mul_assoc, k3, Matrix.one_mul]
  have hEU : En * U = oneMat eW h * (P (sig q m) * (Eo * (V * Jk g))) := by
    rw [hEn]; simp only [Matrix.mul_assoc]; rw [hJ]
  have hCE : (oneMat eW h * conjP (sig q m) M * oneMat eW g) * En =
      oneMat eW h * (P (sig q m) *
        (M * (Eo * Jk g) : Matrix (Fin (q + 1) ⊕ Fin m → Bool) (Fin q → Bool) ℂ)) := by
    simp only [conjP, Matrix.mul_assoc]
    rw [k1, ← Matrix.mul_assoc (P (sig q m))ᴴ (P (sig q m)), PH_mul_P, Matrix.one_mul]
  rw [hCE, hEU, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc M Eo,
    Matrix.mul_assoc Eo V]

open scoped Matrix.Norms.L2Operator in
theorem wrap_bound (M : Matrix (Fin (q + 1) ⊕ Fin m → Bool) (Fin (q + 1) ⊕ Fin m → Bool) ℂ)
    (V : Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℂ)
    (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (g h : Matrix Bool Bool ℂ)
    (hg : star g * g = 1) (hh : h * star h = 1) (hh' : star h * h = 1)
    (hJ : Jk (star h) * U = V * Jk g) (ε : ℝ) (hM : ‖M * Eo - Eo * V‖ ≤ ε) :
    ‖(oneMat eW h * conjP (sig q m) M * oneMat eW g) * En - En * U‖ ≤ ε := by
  rw [wrap_identity M V U g h hh hJ]
  have n1 : ‖oneMat eW h‖ ≤ 1 := norm_le_one_of_isometry _ (by
    rw [oneMat_conjTranspose, oneMat_mul]
    rw [show hᴴ * h = 1 from hh', oneMat_one])
  have n2 : ‖P (sig q m)‖ ≤ 1 := norm_le_one_of_isometry _ (PH_mul_P _)
  have n3 : ‖Jk (q := q) g‖ ≤ 1 := norm_le_one_of_isometry _ (Jk_isometry g hg)
  have n0 : 0 ≤ ‖M * Eo - Eo * V‖ := norm_nonneg _
  have e1 := Matrix.l2_opNorm_mul (oneMat eW h) (P (sig q m) * ((M * Eo - Eo * V) * Jk g))
  have e2 := Matrix.l2_opNorm_mul (P (sig q m)) ((M * Eo - Eo * V) * Jk g)
  have e3 := Matrix.l2_opNorm_mul (M * Eo - Eo * V) (Jk (q := q) g)
  have p1 := norm_nonneg (oneMat eW h)
  have p2 := norm_nonneg (P (sig q m))
  have p3 := norm_nonneg ((M * Eo - Eo * V) * Jk g)
  have p4 := norm_nonneg (P (sig q m) * ((M * Eo - Eo * V) * Jk g))
  have p5 := norm_nonneg (Jk (q := q) g)
  calc _ ≤ _ := e1
    _ ≤ 1 * ‖P (sig q m) * ((M * Eo - Eo * V) * Jk g)‖ := by gcongr
    _ ≤ 1 * (1 * ‖(M * Eo - Eo * V) * Jk g‖) := by
        gcongr; exact e2.trans (by gcongr)
    _ ≤ 1 * (1 * (‖M * Eo - Eo * V‖ * 1)) := by
        gcongr; exact e3.trans (by gcongr)
    _ ≤ ε := by simpa using hM

end Wrap

end ConstDepthUnitary.SynthEquivAux



namespace ConstDepthUnitary.SynthEquivAux

open Matrix

section WrapCircuit

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A layer holding a single one-qubit gate. -/
def oneLayer (e : W) (u : Matrix.unitaryGroup Bool ℂ) : Layer W :=
  ⟨[Gate.one e u], List.pairwise_singleton _ _⟩

theorem oneLayer_matrix (e : W) (u : Matrix.unitaryGroup Bool ℂ) :
    (oneLayer e u).matrix = oneMat e u := by
  simp [oneLayer, Layer.matrix, gate_one_matrix]

theorem Circuit.matrix_append (C : Circuit W) (l : Layer W) :
    Circuit.matrix (C ++ [l]) = l.matrix * C.matrix := by
  induction C with
  | nil => simp [Circuit.matrix]
  | cons l' C ih => simp only [List.cons_append, Circuit.matrix, ih, Matrix.mul_assoc]

/-- Apply `g` to the wire `e`, then `C`, then `h` to the wire `e`. -/
def wrap (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : Circuit W) : Circuit W :=
  oneLayer e g :: (C ++ [oneLayer e h])

theorem wrap_matrix (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : Circuit W) :
    (wrap e g h C).matrix = oneMat e h * C.matrix * oneMat e g := by
  simp only [wrap, Circuit.matrix, Circuit.matrix_append, oneLayer_matrix]

theorem wrap_size (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : Circuit W) :
    (wrap e g h C).size = C.size + 2 := by
  simp [wrap, Circuit.size, oneLayer]; omega

theorem wrap_depth (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : Circuit W) :
    (wrap e g h C).depth = C.depth + 2 := by
  simp [wrap, Circuit.depth]

theorem wrap_isStandard (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : Circuit W)
    (hC : C.IsStandard) : (wrap e g h C).IsStandard := by
  intro l hl x hx
  simp only [wrap, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | hl | rfl
  · simp [oneLayer] at hx; subst hx; trivial
  · exact hC l hl x hx
  · simp [oneLayer] at hx; subst hx; trivial

variable {t : ℕ}

def oLayer (e : W) (u : Matrix.unitaryGroup Bool ℂ) : OLayer W t :=
  ⟨[OGate.gate (Gate.one e u)], List.pairwise_singleton _ _⟩

theorem oLayer_matrix (O : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) (e : W)
    (u : Matrix.unitaryGroup Bool ℂ) :
    ((oLayer (t := t) e u).gates.map (OGate.matrix O)).prod = oneMat e u := by
  simp [oLayer, OGate.matrix, gate_one_matrix]

theorem OCircuit.matrix_append (O : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) (C : OCircuit W t)
    (l : OLayer W t) :
    OCircuit.matrix O (C ++ [l]) = (l.gates.map (OGate.matrix O)).prod * C.matrix O := by
  induction C with
  | nil => simp [OCircuit.matrix]
  | cons l' C ih => simp only [List.cons_append, OCircuit.matrix, ih, Matrix.mul_assoc]

def owrap (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : OCircuit W t) : OCircuit W t :=
  oLayer e g :: (C ++ [oLayer e h])

theorem owrap_matrix (O : Matrix (Fin t → Bool) (Fin t → Bool) ℂ) (e : W)
    (g h : Matrix.unitaryGroup Bool ℂ) (C : OCircuit W t) :
    (owrap e g h C).matrix O = oneMat e h * C.matrix O * oneMat e g := by
  simp only [owrap, OCircuit.matrix, OCircuit.matrix_append, oLayer_matrix]

theorem owrap_size (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : OCircuit W t) :
    (owrap e g h C).size = C.size + 2 := by
  simp [owrap, OCircuit.size, oLayer]; omega

theorem owrap_depth (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : OCircuit W t) :
    (owrap e g h C).depth = C.depth + 2 := by
  simp [owrap, OCircuit.depth]

theorem owrap_queries (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : OCircuit W t) :
    (owrap e g h C).queries = C.queries := by
  simp [owrap, OCircuit.queries, oLayer, OGate.queryCount]

theorem owrap_isStandard (e : W) (g h : Matrix.unitaryGroup Bool ℂ) (C : OCircuit W t)
    (hC : C.IsStandard) : (owrap e g h C).IsStandard := by
  intro l hl x hx
  simp only [owrap, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | hl | rfl
  · simp [oLayer] at hx; subst hx; trivial
  · exact hC l hl x hx
  · simp [oLayer] at hx; subst hx; trivial

end WrapCircuit

section Step

variable {q m : ℕ}

local notation "Eo" => ancEmbed (Fin (q + 1)) (Fin m)
local notation "En" => ancEmbed (Fin q) (Fin (m + 1))
local notation "eW" => (Sum.inr 0 : Fin q ⊕ Fin (m + 1))

theorem ug_star_mul (u : Matrix.unitaryGroup Bool ℂ) : star (u : Matrix Bool Bool ℂ) * u = 1 :=
  Matrix.UnitaryGroup.star_mul_self u

theorem ug_mul_star (u : Matrix.unitaryGroup Bool ℂ) : (u : Matrix Bool Bool ℂ) * star u = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp u.2)

open scoped Matrix.Norms.L2Operator in
theorem step_bound (M : Matrix (Fin (q + 1) ⊕ Fin m → Bool) (Fin (q + 1) ⊕ Fin m → Bool) ℂ)
    (V : Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℂ)
    (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (g h : Matrix.unitaryGroup Bool ℂ)
    (hJ : Jk (star (h : Matrix Bool Bool ℂ)) * U = V * Jk (g : Matrix Bool Bool ℂ)) (ε : ℝ)
    (hM : ‖M * Eo - Eo * V‖ ≤ ε) :
    ‖(oneMat eW h * conjP (sig q m) M * oneMat eW g) * En - En * U‖ ≤ ε :=
  wrap_bound M V U g h (ug_star_mul g) (ug_mul_star h) (ug_star_mul h) hJ ε hM

theorem step_circuit (C : Circuit (Fin (q + 1) ⊕ Fin m))
    (V : Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℂ)
    (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (g h : Matrix.unitaryGroup Bool ℂ)
    (hJ : Jk (star (h : Matrix Bool Bool ℂ)) * U = V * Jk (g : Matrix Bool Bool ℂ)) (ε : ℝ)
    (hC : ImplementsWithin C V ε) :
    ImplementsWithin (wrap eW g h (Circuit.relabel (sig q m) C)) U ε := by
  unfold ImplementsWithin at hC ⊢
  rw [wrap_matrix, Circuit.matrix_relabel]
  exact step_bound _ V U g h hJ ε hC

end Step

end ConstDepthUnitary.SynthEquivAux



namespace ConstDepthUnitary.SynthEquivAux

open Matrix

variable {q : ℕ}

theorem sum_cons' {M : Type} [AddCommMonoid M] (F : (Fin (q + 1) → Bool) → M) :
    ∑ z, F z = ∑ b : Bool, ∑ t : Fin q → Bool, F (Fin.cons b t) := by
  rw [← (Fin.consEquiv fun _ : Fin (q + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

theorem exists_cons (z : Fin (q + 1) → Bool) : ∃ b x, z = Fin.cons b x :=
  ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩

theorem cons_eq_cons_iff (b b' : Bool) (x x' : Fin q → Bool) :
    (Fin.cons b x : Fin (q + 1) → Bool) = Fin.cons b' x' ↔ b = b' ∧ x = x' :=
  Fin.cons_inj

/-! ### Item 3: `S = [[0, R], [Rᵀ, 0]]` -/

def blk3 (R : Matrix (Fin q → Bool) (Fin q → Bool) ℝ) : Bool → Bool → (Fin q → Bool) → (Fin q → Bool) → ℝ
  | false, true, x, y => R x y
  | true, false, x, y => R y x
  | _, _, _, _ => 0

def S3 (R : Matrix (Fin q → Bool) (Fin q → Bool) ℝ) :
    Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℝ :=
  Matrix.of fun z z' => blk3 R (z 0) (z' 0) (Fin.tail z) (Fin.tail z')

theorem S3_cons (R : Matrix (Fin q → Bool) (Fin q → Bool) ℝ) (b b' : Bool) (x x' : Fin q → Bool) :
    S3 R (Fin.cons b x) (Fin.cons b' x') = blk3 R b b' x x' := by
  simp [S3]

theorem S3_isTRS (R : Matrix (Fin q → Bool) (Fin q → Bool) ℝ) (hR : R * R.transpose = 1) :
    IsTRS (S3 R) := by
  have hR' : R.transpose * R = 1 := mul_eq_one_comm.mp hR
  refine ⟨?_, ?_, ?_⟩
  · ext z z'
    obtain ⟨b, x, rfl⟩ := exists_cons z
    obtain ⟨b', x', rfl⟩ := exists_cons z'
    rw [transpose_apply, S3_cons, S3_cons]
    cases b <;> cases b' <;> rfl
  · ext z z'
    obtain ⟨b, x, rfl⟩ := exists_cons z
    obtain ⟨b', x', rfl⟩ := exists_cons z'
    rw [mul_apply, sum_cons', one_apply]; simp only [cons_eq_cons_iff]
    simp only [S3_cons, Fintype.sum_bool]
    have e1 := congrFun (congrFun hR x) x'
    have e2 := congrFun (congrFun hR' x) x'
    simp only [mul_apply, transpose_apply, one_apply] at e1 e2
    cases b <;> cases b' <;> simp [blk3, e1, e2]
  · rw [trace, sum_cons']
    simp only [diag_apply, S3_cons, Fintype.sum_bool]
    simp [blk3]

def Xu : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun b b' => if b = b' then 0 else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext b b'
    cases b <;> cases b' <;> simp [mul_apply, Fintype.sum_bool]⟩

theorem S3_J (R : Matrix (Fin q → Bool) (Fin q → Bool) ℝ) :
    Jk (star ((1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) * R.map Complex.ofReal =
      (S3 R).map Complex.ofReal * Jk (Xu : Matrix Bool Bool ℂ) := by
  ext z x
  obtain ⟨b, y, rfl⟩ := exists_cons z
  rw [mul_apply, mul_apply, sum_cons']
  simp only [Jk, Matrix.of_apply, Fin.tail_cons, Fin.cons_zero, map_apply, S3_cons,
    Fintype.sum_bool, Xu]
  cases b <;> simp [blk3]

theorem S3_mem (R : Matrix (Fin q → Bool) (Fin q → Bool) ℝ) (hR : R * R.transpose = 1) :
    (S3 R).map Complex.ofReal ∈ tracelessClass (q + 1) :=
  ⟨S3 R, S3_isTRS R hR, rfl⟩

/-! ### Item 4: `O = [[A, -B], [B, A]]` for `U = A + iB` -/

def blk4 (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    Bool → Bool → (Fin q → Bool) → (Fin q → Bool) → ℝ
  | false, false, x, y => (U x y).re
  | false, true, x, y => -(U x y).im
  | true, false, x, y => (U x y).im
  | true, true, x, y => (U x y).re

def O4 (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℝ :=
  Matrix.of fun z z' => blk4 U (z 0) (z' 0) (Fin.tail z) (Fin.tail z')

theorem O4_cons (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (b b' : Bool) (x x' : Fin q → Bool) :
    O4 U (Fin.cons b x) (Fin.cons b' x') = blk4 U b b' x x' := by
  simp [O4]

theorem O4_orth (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (hU : U * star U = 1) :
    O4 U * (O4 U).transpose = 1 := by
  have hre : ∀ x x', ∑ t, ((U x t).re * (U x' t).re + (U x t).im * (U x' t).im) =
      if x = x' then 1 else 0 := by
    intro x x'
    have e := congrArg Complex.re (congrFun (congrFun hU x) x')
    rw [mul_apply, Complex.re_sum, one_apply] at e
    have e' : (if x = x' then (1 : ℂ) else 0).re = if x = x' then 1 else 0 := by
      split_ifs <;> simp
    rw [e'] at e
    rw [← e]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Complex.mul_re]
  have him : ∀ x x', ∑ t, ((U x t).im * (U x' t).re - (U x t).re * (U x' t).im) = 0 := by
    intro x x'
    have e := congrArg Complex.im (congrFun (congrFun hU x) x')
    rw [mul_apply, Complex.im_sum, one_apply] at e
    have e' : (if x = x' then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
    rw [e'] at e
    rw [← e]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Complex.mul_im]
    ring
  ext z z'
  obtain ⟨b, x, rfl⟩ := exists_cons z
  obtain ⟨b', x', rfl⟩ := exists_cons z'
  rw [mul_apply, sum_cons', one_apply]; simp only [cons_eq_cons_iff]
  simp only [transpose_apply, O4_cons, Fintype.sum_bool]
  cases b <;> cases b'
  · simp only [blk4, true_and]
    rw [← Finset.sum_add_distrib, ← hre]
    exact Finset.sum_congr rfl fun t _ => by ring
  · simp only [blk4, Bool.false_eq_true, false_and, if_false]
    rw [← Finset.sum_add_distrib, ← neg_eq_zero, ← him x x', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  · simp only [blk4, Bool.true_eq_false, false_and, if_false]
    rw [← Finset.sum_add_distrib, ← him x x']
    exact Finset.sum_congr rfl fun t _ => by ring
  · simp only [blk4, true_and]
    rw [← Finset.sum_add_distrib, ← hre]

theorem O4_mem (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (hU : U * star U = 1) :
    (O4 U).map Complex.ofReal ∈ orthogonalClass (q + 1) :=
  ⟨O4 U, O4_orth U hU, rfl⟩

noncomputable def cR : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem cR_mul : cR * cR = 1 / 2 := by
  unfold cR
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

theorem star_cR : (starRingEnd ℂ) cR = cR := by simp [cR]

noncomputable def Gu : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun b b' => if b = b' then cR else -Complex.I * cR, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext b b'
    cases b <;> cases b' <;>
      simp [mul_apply, star_cR] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf <;>
      linear_combination (2 : ℂ) * cR_mul⟩

theorem O4_J (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    Jk (star (star Gu : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) * U =
      (O4 U).map Complex.ofReal * Jk (Gu : Matrix Bool Bool ℂ) := by
  rw [Unitary.coe_star, star_star]
  ext z x
  obtain ⟨b, y, rfl⟩ := exists_cons z
  rw [mul_apply, mul_apply, sum_cons']
  simp only [Jk, Matrix.of_apply, Fin.tail_cons, Fin.cons_zero, map_apply, O4_cons,
    Fintype.sum_bool, Gu]
  cases b <;> simp [blk4] <;>
    · conv_lhs => rw [← Complex.re_add_im (U y x)]
      ring_nf
      try (simp only [Complex.I_sq]; ring)

end ConstDepthUnitary.SynthEquivAux



namespace ConstDepthUnitary.SynthEquivAux

open Matrix

theorem symInv_sub_unitary {q : ℕ} {U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU : U ∈ symInvolutionClass q) : U ∈ unitaryClass q := by
  obtain ⟨R, hs, hRR, rfl⟩ := hU
  show _ ∈ Matrix.unitaryGroup _ _
  rw [Matrix.mem_unitaryGroup_iff]
  have e : R.map Complex.ofReal * star (R.map Complex.ofReal) = (R * R.transpose).map Complex.ofReal := by
    ext i j
    simp [mul_apply, star_apply]
  rw [e, hs.eq, hRR]
  ext i j
  simp [one_apply]
  split_ifs <;> simp

theorem traceless_sub_symInv {q : ℕ} {U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU : U ∈ tracelessClass q) : U ∈ symInvolutionClass q := by
  obtain ⟨R, h, rfl⟩ := hU
  exact ⟨R, h.1, h.2.1, rfl⟩

open scoped Matrix.Norms.L2Operator in
theorem step_ocircuit {q m t : ℕ} (A : OCircuit (Fin (q + 1) ⊕ Fin m) t)
    (O : Matrix (Fin t → Bool) (Fin t → Bool) ℂ)
    (V : Matrix (Fin (q + 1) → Bool) (Fin (q + 1) → Bool) ℂ)
    (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (g h : Matrix.unitaryGroup Bool ℂ)
    (hJ : Jk (star (h : Matrix Bool Bool ℂ)) * U = V * Jk (g : Matrix Bool Bool ℂ)) (ε : ℝ)
    (hA : ‖A.matrix O * ancEmbed (Fin (q + 1)) (Fin m) - ancEmbed (Fin (q + 1)) (Fin m) * V‖ ≤ ε) :
    ‖(owrap (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) g h (OCircuit.relabel (sig q m) A)).matrix O *
        ancEmbed (Fin q) (Fin (m + 1)) - ancEmbed (Fin q) (Fin (m + 1)) * U‖ ≤ ε := by
  rw [owrap_matrix, OCircuit.matrix_relabel]
  exact step_bound _ V U g h hJ ε hA

end ConstDepthUnitary.SynthEquivAux

open ConstDepthUnitary ConstDepthUnitary.SynthEquivAux in
theorem solution :
    ∃ a : ℕ,
      (∀ (std : Bool) (q s d w : ℕ) (ε : ℝ),
        (Synth std (unitaryClass q) s d w ε → Synth std (symInvolutionClass q) s d w ε) ∧
        (Synth std (symInvolutionClass q) s d w ε → Synth std (tracelessClass q) s d w ε) ∧
        (Synth std (tracelessClass (q + 1)) s d w ε →
          Synth std (orthogonalClass q) (s + a) (d + a) (w + a) ε) ∧
        (Synth std (orthogonalClass (q + 1)) s d w ε →
          Synth std (unitaryClass q) (s + a) (d + a) (w + a) ε)) ∧
      (∀ (std : Bool) (t : ℕ) (Ω : Set (Matrix (Fin t → Bool) (Fin t → Bool) ℂ))
          (q qq s d w : ℕ) (ε : ℝ),
        (SynthOracle std (unitaryClass q) Ω qq s d w ε →
          SynthOracle std (symInvolutionClass q) Ω qq s d w ε) ∧
        (SynthOracle std (symInvolutionClass q) Ω qq s d w ε →
          SynthOracle std (tracelessClass q) Ω qq s d w ε) ∧
        (SynthOracle std (tracelessClass (q + 1)) Ω qq s d w ε →
          SynthOracle std (orthogonalClass q) Ω qq (s + a) (d + a) (w + a) ε) ∧
        (SynthOracle std (orthogonalClass (q + 1)) Ω qq s d w ε →
          SynthOracle std (unitaryClass q) Ω qq (s + a) (d + a) (w + a) ε)) := by
  refine ⟨2, fun std q s d w ε => ⟨?_, ?_, ?_, ?_⟩,
    fun std t Ω q qq s d w ε => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro H U hU; exact H U (symInv_sub_unitary hU)
  · intro H U hU; exact H U (traceless_sub_symInv hU)
  · intro H U hU
    obtain ⟨R, hR, rfl⟩ := hU
    obtain ⟨m, C, hstd, hs, hd, hw, hI⟩ := H _ (S3_mem R hR)
    refine ⟨m + 1, wrap (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) Xu 1 (Circuit.relabel (sig q m) C),
      fun h => wrap_isStandard _ _ _ _ (Circuit.isStandard_relabel _ _ (hstd h)), ?_, ?_, ?_,
      step_circuit C _ _ Xu 1 (S3_J R) ε hI⟩
    · rw [wrap_size, Circuit.size_relabel]; omega
    · rw [wrap_depth, Circuit.depth_relabel]; omega
    · omega
  · intro H U hU
    have hU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    obtain ⟨m, C, hstd, hs, hd, hw, hI⟩ := H _ (O4_mem U hU')
    refine ⟨m + 1, wrap (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) Gu (star Gu)
      (Circuit.relabel (sig q m) C),
      fun h => wrap_isStandard _ _ _ _ (Circuit.isStandard_relabel _ _ (hstd h)), ?_, ?_, ?_,
      step_circuit C _ _ Gu (star Gu) (O4_J U) ε hI⟩
    · rw [wrap_size, Circuit.size_relabel]; omega
    · rw [wrap_depth, Circuit.depth_relabel]; omega
    · omega
  · rintro ⟨m, A, hstd, hq, hs, hd, hw, hA⟩
    exact ⟨m, A, hstd, hq, hs, hd, hw, fun U hU => hA U (symInv_sub_unitary hU)⟩
  · rintro ⟨m, A, hstd, hq, hs, hd, hw, hA⟩
    exact ⟨m, A, hstd, hq, hs, hd, hw, fun U hU => hA U (traceless_sub_symInv hU)⟩
  · rintro ⟨m, A, hstd, hq, hs, hd, hw, hA⟩
    refine ⟨m + 1, owrap (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) Xu 1 (OCircuit.relabel (sig q m) A),
      fun h => owrap_isStandard _ _ _ _ (OCircuit.isStandard_relabel _ _ (hstd h)), ?_, ?_, ?_, ?_,
      fun U hU => ?_⟩
    · rw [owrap_queries, OCircuit.queries_relabel, hq]
    · rw [owrap_size, OCircuit.size_relabel]; omega
    · rw [owrap_depth, OCircuit.depth_relabel]; omega
    · omega
    · obtain ⟨R, hR, rfl⟩ := hU
      obtain ⟨O, hO, hb⟩ := hA _ (S3_mem R hR)
      exact ⟨O, hO, step_ocircuit A O _ _ Xu 1 (S3_J R) ε hb⟩
  · rintro ⟨m, A, hstd, hq, hs, hd, hw, hA⟩
    refine ⟨m + 1, owrap (Sum.inr 0 : Fin q ⊕ Fin (m + 1)) Gu (star Gu)
      (OCircuit.relabel (sig q m) A),
      fun h => owrap_isStandard _ _ _ _ (OCircuit.isStandard_relabel _ _ (hstd h)), ?_, ?_, ?_, ?_,
      fun U hU => ?_⟩
    · rw [owrap_queries, OCircuit.queries_relabel, hq]
    · rw [owrap_size, OCircuit.size_relabel]; omega
    · rw [owrap_depth, OCircuit.depth_relabel]; omega
    · omega
    · have hU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      obtain ⟨O, hO, hb⟩ := hA _ (O4_mem U hU')
      exact ⟨O, hO, step_ocircuit A O _ _ Gu (star Gu) (O4_J U) ε hb⟩
