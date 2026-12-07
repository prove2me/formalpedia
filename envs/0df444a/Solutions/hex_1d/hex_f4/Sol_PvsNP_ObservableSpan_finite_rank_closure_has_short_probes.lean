-- Prove2me | solution 1 for PvsNP.ObservableSpan.finite_rank_closure_has_short_probes
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T14:06:08.799824+00:00
-- url     : https://prove2.me/submissions/2d1cee2d-fc1a-4247-abe7-709a254b4283

import Mathlib

set_option autoImplicit false

namespace PvsNP.ObservableSpan

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Precomposition follows the order in which the physical labels act. -/
def applyWord (op : A → V →ₗ[K] V) (word : List A) (v : V) : V :=
  word.foldr (fun a z => op a z) v

def probesThrough (op : A → V →ₗ[K] V) (seed : Set V) (depth : ℕ) : Set V :=
  {v | ∃ w : List A, w.length ≤ depth ∧ ∃ z ∈ seed, applyWord op w z = v}

def probes (op : A → V →ₗ[K] V) (seed : Set V) : Set V :=
  {v | ∃ w : List A, ∃ z ∈ seed, applyWord op w z = v}

def layer (op : A → V →ₗ[K] V) (seed : Set V) (depth : ℕ) : Submodule K V :=
  Submodule.span K (probesThrough op seed depth)

def orbit (op : A → V →ₗ[K] V) (seed : Set V) : Submodule K V :=
  Submodule.span K (probes op seed)

theorem layer_mono (op : A → V →ₗ[K] V) (seed : Set V) :
    Monotone (layer op seed) := by
  intro m n bound
  apply Submodule.span_mono
  rintro _ ⟨word, length, start, belongs, eq⟩
  exact ⟨word, length.trans bound, start, belongs, eq⟩

theorem layer_le_orbit (op : A → V →ₗ[K] V) (seed : Set V) (depth : ℕ) :
    layer op seed depth ≤ orbit op seed := by
  apply Submodule.span_mono
  rintro _ ⟨word, _, start, belongs, eq⟩
  exact ⟨word, start, belongs, eq⟩

theorem seed_mem_layer (op : A → V →ₗ[K] V) {seed : Set V} {v : V}
    (member : v ∈ seed) (depth : ℕ) : v ∈ layer op seed depth :=
  Submodule.subset_span ⟨[], by simp, v, member, rfl⟩

theorem step_mem_next (op : A → V →ₗ[K] V) (seed : Set V) (depth : ℕ) (a : A)
    {v : V} (member : v ∈ layer op seed depth) : op a v ∈ layer op seed (depth+1) := by
  have closure : layer op seed depth ≤ (layer op seed (depth+1)).comap (op a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨word, length, start, belongs, rfl⟩
    exact Submodule.subset_span ⟨a :: word, by simpa using Nat.succ_le_succ length,
      start, belongs, rfl⟩
  exact closure member

theorem orbit_le_of_closed (op : A → V →ₗ[K] V) (seed : Set V)
    (space : Submodule K V) (base : seed ⊆ space)
    (closed : ∀ a v, v ∈ space → op a v ∈ space) :
    orbit op seed ≤ space := by
  apply Submodule.span_le.mpr
  rintro _ ⟨word, start, belongs, rfl⟩
  induction word with
  | nil => exact base belongs
  | cons a word ih => exact closed a _ ih

/-- Agreement of two successive layers proves that no longer probe
can add any new linear observation. -/
theorem stable_layer_eq_orbit (op : A → V →ₗ[K] V) (seed : Set V) (depth : ℕ)
    (stable : layer op seed depth = layer op seed (depth+1)) :
    layer op seed depth = orbit op seed := by
  apply le_antisymm (layer_le_orbit op seed depth)
  apply orbit_le_of_closed op seed
  · intro v member
    exact seed_mem_layer op member depth
  · intro a v member
    rw [stable]
    exact step_mem_next op seed depth a member

theorem orbit_at_rank (op : A → V →ₗ[K] V) (seed : Set V)
    [Module.Finite K (orbit op seed)] :
    layer op seed (Module.finrank K (orbit op seed)) = orbit op seed := by
  let rank := Module.finrank K (orbit op seed)
  change layer op seed rank = orbit op seed
  by_contra missing
  have grows (n : ℕ) (within : n ≤ rank) : layer op seed n < layer op seed (n+1) := by
    apply lt_of_le_of_ne (layer_mono op seed (Nat.le_succ n))
    intro stable
    have full := stable_layer_eq_orbit op seed n stable
    apply missing
    have below : layer op seed n ≤ layer op seed rank := layer_mono op seed within
    rw [full] at below
    exact le_antisymm (layer_le_orbit op seed rank) below
  have lower (n : ℕ) (within : n ≤ rank+1) : n ≤ Module.finrank K (layer op seed n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have : Module.Finite K (layer op seed (n+1)) :=
        Module.Finite.of_injective (Submodule.inclusion (layer_le_orbit op seed (n+1)))
          (Submodule.inclusion_injective _)
      have increased := Submodule.finrank_lt_finrank_of_lt (grows n (by omega))
      have previous := ih (by omega)
      omega
  have above := lower (rank+1) le_rfl
  have bound : Module.finrank K (layer op seed (rank+1)) ≤ rank :=
    Submodule.finrank_mono (layer_le_orbit op seed (rank+1))
  omega

section State

variable {S : Type}

/-- The physical maps themselves may be nonlinear. Composition on
scalar-valued observations is linear. -/
def pullback (f : S → S) : (S → K) →ₗ[K] (S → K) where
  toFun y := y ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def run (step : A → S → S) : List A → S → S
  | [], x => x
  | a :: rest, x => run step rest (step a x)

theorem applyWord_pullback (step : A → S → S) (word : List A) (read : S → K) (state : S) :
    applyWord (fun a => pullback (K := K) (step a)) word read state = read (run step word state) := by
  induction word generalizing state with
  | nil => rfl
  | cons a word ih => exact ih (step a state)

/-- Span stabilization supplies a sound set of exact future probes. -/
theorem short_probes_separate_all {field : Type} [Field field]
    (step : A → S → S) (read : S → field)
    (depth : ℕ) (x y : S)
    (stable : layer (fun a => pullback (K := field) (step a)) {read} depth =
      layer (fun a => pullback (K := field) (step a)) {read} (depth+1))
    (short : ∀ word : List A, word.length ≤ depth → read (run step word x) = read (run step word y))
    (word : List A) : read (run step word x) = read (run step word y) := by
  let op : A → (S → field) →ₗ[field] (S → field) := fun a => pullback (step a)
  let difference : (S → field) →ₗ[field] field :=
    LinearMap.proj (R := field) (φ := fun _ : S => field) x -
      LinearMap.proj (R := field) (φ := fun _ : S => field) y
  have contains : layer op {read} depth ≤ LinearMap.ker difference := by
    apply Submodule.span_le.mpr
    rintro _ ⟨probe, bound, z, member, rfl⟩
    have eq : z = read := member
    subst z
    change applyWord op probe read x - applyWord op probe read y = 0
    simp only [op, applyWord_pullback, sub_eq_zero]
    exact short probe bound
  rw [stable_layer_eq_orbit op {read} depth stable] at contains
  have member : applyWord op word read ∈ orbit op {read} :=
    Submodule.subset_span ⟨word, read, rfl, rfl⟩
  have equal := contains member
  change applyWord op word read x - applyWord op word read y = 0 at equal
  simpa only [op, applyWord_pullback, sub_eq_zero] using equal

end State

/-- The pullback through an actual deterministic selector is the sum
of branch pullbacks restricted to their enabled regions. -/
theorem adaptive_pullback_eq {Control State Branch F : Type}
    [Fintype Branch] [DecidableEq Branch] [Field F]
    (select : Control → State → Branch)
    (exit : Control → Branch → Control) (effect : Control → Branch → State → State)
    (observe : Control → State → F) (q : Control) (x : State) :
    observe (exit q (select q x)) (effect q (select q x) x) =
      ∑ branch, if branch = select q x then observe (exit q branch) (effect q branch x) else 0 := by
  simp

#print axioms stable_layer_eq_orbit
#print axioms orbit_at_rank
#print axioms short_probes_separate_all
#print axioms adaptive_pullback_eq

end PvsNP.ObservableSpan

theorem solution {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    (op : A → V →ₗ[K] V) (initial : Set V)
    [finite : Module.Finite K (Submodule.span K {v | ∃ word : List A, ∃ z ∈ initial,
      word.foldr (fun a p => op a p) z = v})] :
    Submodule.span K {v | ∃ word : List A,
      word.length ≤ Module.finrank K (Submodule.span K {u | ∃ w : List A, ∃ z ∈ initial,
        w.foldr (fun a p => op a p) z = u}) ∧
      ∃ z ∈ initial, word.foldr (fun a p => op a p) z = v} =
    Submodule.span K {v | ∃ word : List A, ∃ z ∈ initial,
      word.foldr (fun a p => op a p) z = v} := by
  exact @PvsNP.ObservableSpan.orbit_at_rank K V A _ _ _ op initial finite

#print axioms solution
