-- Prove2me | Definitions.hex_b3.hex_0d.Def_P06_AffineNormOptimalCombinedModel
-- name    : P06_AffineNormOptimalCombinedModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T18:41:29.37622+00:00
-- url     : https://prove2.me/theorems/b30d80a1-3bb8-5baf-9901-27f6bf8e0d2f
-- title:
--   Compact affine norm and optimal Boolean-slot certificate model
-- statement:
--   A Boolean-model-based shared-node F2 compiler model combined with the public exact-degree affine-norm certificate theorem. The normalized coordinate basis is selected noncomputably; certificate existence is not compactness or a construction bound.
-- source:
--   The compact coordinate compiler is rebuilt against the Boolean norm model. Its coefficient-descent premise is obtained from q in the public exact-degree theorem; injectivity identifies that q with the circuit polynomial. The certificate and lower bound are inherited from the public theorem.

import Definitions.hex_08.hex_8f.Def_P06ProjectiveCoordinates
import Definitions.hex_67.hex_68.Def_P06_AffineNormBooleanModel
import Definitions.hex_13.hex_d3.Def_P06BooleanLift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace P06TwoTreeCircuit
namespace OrderedProgram
theorem run_substitute_prefix {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    {r m : ℕ} (replacements : OrderedProgram τ C r) (outputs : σ → Fin r)
    (source : OrderedProgram σ C m) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin r,
      run (substituteProgram replacements outputs source) coeff ρ
        (Fin.castAdd m i) = run replacements coeff ρ i := by
  induction source with
  | nil => intro i; simp [substituteProgram]
  | @snoc k source op ih =>
      intro i
      have hidx : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
        apply Fin.ext
        rfl
      rw [hidx]
      simp [substituteProgram, run, Fin.lastCases_castSucc, ih]

theorem run_substitute {σ τ C R : Type} [CommSemiring C] [CommSemiring R]
    {r m : ℕ} (replacements : OrderedProgram τ C r) (outputs : σ → Fin r)
    (source : OrderedProgram σ C m) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin m,
      run (substituteProgram replacements outputs source) coeff ρ
        (Fin.natAdd r i) =
      run source coeff (fun s => run replacements coeff ρ (outputs s)) i := by
  induction source with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k source op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op with
        | input s =>
            simp [substituteProgram, substituteInstruction, run,
              run_substitute_prefix]
        | wire a =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
        | constant c =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last]
        | add a b =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
        | mul a b =>
            simp [substituteProgram, substituteInstruction, run, Fin.natAdd_last, ih]
      · intro j
        simp only [substituteProgram, substituteInstruction, run, Fin.natAdd_castSucc,
          Fin.lastCases_castSucc, ih]

theorem run_append {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (p : OrderedProgram σ C n) (q : OrderedProgram σ C m)
    (coeff : C →+* R) (ρ : σ → R) :
    ∀ i : Fin m,
      run (append p q) coeff ρ (Fin.natAdd n i) = run q coeff ρ i := by
  induction q with
  | nil => intro i; exact Fin.elim0 i
  | @snoc k q op ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · cases op <;>
          simp [append, run, Instruction.shift, Fin.natAdd_last, ih]
      · intro j
        cases op <;>
          simp only [append, run, Instruction.shift, Fin.natAdd_castSucc,
            Fin.lastCases_castSucc, ih]

theorem run_append_prefix {σ C R : Type} [CommSemiring C] [CommSemiring R]
    {n m : ℕ} (p : OrderedProgram σ C n) (q : OrderedProgram σ C m)
    (coeff : C →+* R) (ρ : σ → R) :
    ∀ i : Fin n,
      run (append p q) coeff ρ (Fin.castAdd m i) = run p coeff ρ i := by
  induction q with
  | nil => intro i; simp [append]
  | @snoc k q op ih =>
      intro i
      have hidx : Fin.castAdd (k + 1) i = (Fin.castAdd k i).castSucc := by
        apply Fin.ext
        rfl
      rw [hidx]
      simp [append, run, Fin.lastCases_castSucc, ih]
end OrderedProgram

theorem packFamily_size {τ C : Type} (k : ℕ) (family : Fin k → FiniteDAG τ C) :
    (packFamily k family).size = familyNodeCount k family := by
  induction k with
  | zero => rfl
  | succ k ih => simp [packFamily, familyNodeCount, ih]

theorem packFamily_eval {τ C R : Type} [CommSemiring C] [CommSemiring R]
    (k : ℕ) (family : Fin k → FiniteDAG τ C) (coeff : C →+* R) (ρ : τ → R) :
    ∀ i : Fin k,
      OrderedProgram.run (packFamily k family).nodes coeff ρ
        ((packFamily k family).output i) =
      FiniteDAG.eval (family i) coeff ρ := by
  induction k generalizing coeff ρ with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      intro i
      refine Fin.lastCases ?last ?cast i
      · simp only [packFamily, Fin.lastCases_last]
        exact OrderedProgram.run_append
          (packFamily k (fun i => family i.castSucc)).nodes
          (family (Fin.last k)).nodes coeff ρ (family (Fin.last k)).output
      · intro j
        simp only [packFamily, Fin.lastCases_castSucc]
        rw [OrderedProgram.run_append_prefix]
        exact ih (fun i => family i.castSucc) coeff ρ j

def substituteFamily {τ C : Type} {k : ℕ}
    (family : Fin k → FiniteDAG τ C) (source : FiniteDAG (Fin k) C) :
    FiniteDAG τ C :=
  let bank := packFamily k family
  ⟨bank.size + source.size,
    OrderedProgram.substituteProgram bank.nodes bank.output source.nodes,
    Fin.natAdd bank.size source.output⟩

theorem substituteFamily_eval {τ C R : Type} [CommSemiring C] [CommSemiring R]
    {k : ℕ} (family : Fin k → FiniteDAG τ C) (source : FiniteDAG (Fin k) C)
    (coeff : C →+* R) (ρ : τ → R) :
    (substituteFamily family source).eval coeff ρ =
      source.eval coeff (fun i => (family i).eval coeff ρ) := by
  let bank := packFamily k family
  change OrderedProgram.run
      (OrderedProgram.substituteProgram bank.nodes bank.output source.nodes) coeff ρ
        (Fin.natAdd bank.size source.output) =
      OrderedProgram.run source.nodes coeff
        (fun i => FiniteDAG.eval (family i) coeff ρ) source.output
  have hsub := OrderedProgram.run_substitute bank.nodes bank.output source.nodes coeff ρ
    source.output
  rw [hsub]
  congr 1
  funext i
  exact packFamily_eval k family coeff ρ i

theorem substituteFamily_size {τ C : Type} {k : ℕ}
    (family : Fin k → FiniteDAG τ C) (source : FiniteDAG (Fin k) C) :
    (substituteFamily family source).size = source.size + familyNodeCount k family := by
  simp [substituteFamily, packFamily_size, Nat.add_comm]

theorem substituteFamily_size_bound {τ C : Type} {k : ℕ}
    (family : Fin k → FiniteDAG τ C) (source : FiniteDAG (Fin k) C) :
    (substituteFamily family source).size ≤
      source.size + familyNodeCount k family + k := by
  rw [substituteFamily_size]
  exact Nat.le_add_right _ _
end P06TwoTreeCircuit






/-! Gatewise coordinate expansion of a finite extension-field DAG. -/

namespace P06CompactNormCircuit.Internal

open P06TwoTreeCircuit Module

/-- A finite basis together with its multiplication table in coordinates. -/
structure CoordinateSystem (K E : Type) [CommSemiring K] [CommSemiring E]
    [Algebra K E] (e : ℕ) where
  basis : Basis (Fin e) K E
  multiplication : Fin e → Fin e → Fin e → K
  multiplication_spec : ∀ i j k,
    basis.repr (basis i * basis j) k = multiplication i j k

namespace CoordinateSystem

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {e : ℕ} (D : CoordinateSystem K E e)

noncomputable def coord (x : E) (i : Fin e) : K := D.basis.repr x i

/-- Convert the product of two field elements into the finite coordinate
convolution specified by the multiplication table. -/
theorem coord_mul (x y : E) (k : Fin e) :
    D.coord (x * y) k =
      ∑ i : Fin e, ∑ j : Fin e,
        D.coord x i * D.coord y j * D.multiplication i j k := by
  let g : Fin e → K → E := fun i xi =>
    (D.basis.repr y).sum fun j yj =>
      xi • yj • LinearMap.mul K E (D.basis i) (D.basis j)
  have hbilin := LinearMap.sum_repr_mul_repr_mul
    (b₁' := D.basis) (b₂' := D.basis) (B := LinearMap.mul K E) x y
  have houter :
      (D.basis.repr x).sum g = ∑ i : Fin e, g i (D.basis.repr x i) :=
    Finsupp.sum_fintype _ _ (by intro i; simp [g])
  have hinner (i : Fin e) :
      g i (D.basis.repr x i) =
        ∑ j : Fin e, D.basis.repr x i • D.basis.repr y j •
          LinearMap.mul K E (D.basis i) (D.basis j) :=
    Finsupp.sum_fintype _ _ (by intro j; simp)
  have hbilinFinite :
      (∑ i : Fin e, ∑ j : Fin e,
        D.basis.repr x i • D.basis.repr y j •
          LinearMap.mul K E (D.basis i) (D.basis j)) = x * y := by
    calc
      _ = ∑ i : Fin e, g i (D.basis.repr x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hinner i).symm
      _ = (D.basis.repr x).sum g := houter.symm
      _ = x * y := by simpa [g, LinearMap.mul_apply'] using hbilin
  have hcoord := congrArg (D.basis.coord k) hbilinFinite
  simp only [map_sum, map_smul] at hcoord
  have htab (i j : Fin e) :
      D.basis.coord k (LinearMap.mul K E (D.basis i) (D.basis j)) =
        D.multiplication i j k := by
    change D.basis.repr (D.basis i * D.basis j) k = _
    exact D.multiplication_spec i j k
  simp_rw [htab, smul_eq_mul] at hcoord
  simpa [coord, Basis.coord, mul_assoc] using hcoord.symm

end CoordinateSystem

/-- A one-node constant DAG. -/
def constantDAG {σ K : Type} [CommSemiring K] (c : K) : FiniteDAG σ K :=
  ⟨1, .snoc .nil (.constant c), Fin.last 0⟩

/-- A one-node input DAG. -/
theorem constantDAG_eval {σ K : Type} [CommSemiring K]
    (c : K) (ρ : σ → K) :
    (constantDAG c).eval (RingHom.id K) ρ = c := by
  change OrderedProgram.run (constantDAG c).nodes (RingHom.id K) ρ
    (Fin.last 0) = c
  simp only [constantDAG, OrderedProgram.run, Fin.lastCases_last]
  simp

/-- A one-node input DAG. -/
def inputDAG {σ K : Type} [CommSemiring K] (x : σ) : FiniteDAG σ K :=
  ⟨1, .snoc .nil (.input x), Fin.last 0⟩

def addDAG {σ K : Type} [CommSemiring K]
    (p q : FiniteDAG σ K) : FiniteDAG σ K :=
  ⟨p.size + q.size + 1,
    .snoc (.append p.nodes q.nodes)
      (.add (Fin.castAdd q.size p.output) (Fin.natAdd p.size q.output)),
    Fin.last (p.size + q.size)⟩

theorem addDAG_size {σ K : Type} [CommSemiring K]
    (p q : FiniteDAG σ K) : (addDAG p q).size = p.size + q.size + 1 := rfl

theorem addDAG_eval {σ K R : Type} [CommSemiring K] [CommSemiring R]
    (p q : FiniteDAG σ K) (coeff : K →+* R) (ρ : σ → R) :
    (addDAG p q).eval coeff ρ = p.eval coeff ρ + q.eval coeff ρ := by
  simp [addDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
    OrderedProgram.run_append_prefix, OrderedProgram.run_append]

def coordinatePairFinset (e : ℕ) : Finset (Fin e × Fin e) :=
  Finset.univ ×ˢ Finset.univ

noncomputable def coordinatePairList (e : ℕ) : List (Fin e × Fin e) :=
  (coordinatePairFinset e).toList

theorem coordinatePairList_length (e : ℕ) :
    (coordinatePairList e).length = e * e := by
  simp [coordinatePairList, coordinatePairFinset]

theorem list_map_sum_toList {α K : Type} [DecidableEq α] [AddCommMonoid K]
    (s : Finset α) (f : α → K) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hp : (insert a s).toList.Perm (a :: s.toList) :=
        Finset.toList_insert ha
      calc
        ((insert a s).toList.map f).sum = ((a :: s.toList).map f).sum :=
          (hp.map f).sum_eq
        _ = f a + ∑ x ∈ s, f x := by simp [ih]
        _ = ∑ x ∈ insert a s, f x := by simp [ha]

theorem coordinatePairList_sum {K : Type} [AddCommMonoid K] (e : ℕ)
    (f : Fin e × Fin e → K) :
    ((coordinatePairList e).map f).sum =
      ∑ p ∈ coordinatePairFinset e, f p := by
  classical
  exact list_map_sum_toList (coordinatePairFinset e) f

/-- A local multiplication-table term circuit. Its five nodes read two
coordinates, multiply them, load a table coefficient, and scale the product. -/
def multiplicationTermDAG {K : Type} [CommSemiring K] {e : ℕ}
    (a b : Fin e) (c : K) : FiniteDAG (Fin e ⊕ Fin e) K :=
  ⟨5,
    .snoc
      (.snoc
        (.snoc
          (.snoc
            (.snoc .nil (.input (.inl a)))
            (.input (.inr b)))
          (.mul (Fin.castSucc (Fin.last 0)) (Fin.last 1)))
        (.constant c))
      (.mul (Fin.castSucc (Fin.last 2)) (Fin.last 3)),
    Fin.last 4⟩

theorem multiplicationTermDAG_size {K : Type} [CommSemiring K] {e : ℕ}
    (a b : Fin e) (c : K) :
    (multiplicationTermDAG a b c).size = 5 := rfl

theorem multiplicationTermDAG_eval {K : Type} [CommSemiring K] {e : ℕ}
    (a b : Fin e) (c : K) (ρ : Fin e ⊕ Fin e → K) :
    (multiplicationTermDAG a b c).eval (RingHom.id K) ρ =
      ρ (.inl a) * ρ (.inr b) * c := by
  change OrderedProgram.run (multiplicationTermDAG a b c).nodes
    (RingHom.id K) ρ (Fin.last 4) = _
  simp only [multiplicationTermDAG, OrderedProgram.run,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  simp

theorem coordinatePairList_sum_eq_nested {K : Type} [AddCommMonoid K] (e : ℕ)
    (f : Fin e → Fin e → K) :
    ((coordinatePairList e).map fun p => f p.1 p.2).sum =
      ∑ i : Fin e, ∑ j : Fin e, f i j := by
  rw [coordinatePairList_sum e (fun p => f p.1 p.2)]
  simpa [coordinatePairFinset] using
    (Finset.sum_product (Finset.univ : Finset (Fin e))
      (Finset.univ : Finset (Fin e))
      (fun p : Fin e × Fin e => f p.1 p.2))

def multiplicationCoordinateDAG {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (c : Fin e) :
    List (Fin e × Fin e) → FiniteDAG (Fin e ⊕ Fin e) K
  | [] => constantDAG 0
  | (a, b) :: ps =>
      addDAG (multiplicationTermDAG a b (D.multiplication a b c))
        (multiplicationCoordinateDAG D c ps)

def multiplicationCoordinateValueList {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (c : Fin e)
    (ρ : Fin e ⊕ Fin e → K) (ps : List (Fin e × Fin e)) : K :=
  (ps.map fun p => ρ (.inl p.1) * ρ (.inr p.2) * D.multiplication p.1 p.2 c).sum

theorem multiplicationCoordinateDAG_eval {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (c : Fin e)
    (ρ : Fin e ⊕ Fin e → K) (ps : List (Fin e × Fin e)) :
    (multiplicationCoordinateDAG D c ps).eval (RingHom.id K) ρ =
      multiplicationCoordinateValueList D c ρ ps := by
  induction ps with
  | nil =>
      change (constantDAG 0).eval (RingHom.id K) ρ = 0
      exact constantDAG_eval 0 ρ
  | cons p ps ih =>
      rcases p with ⟨a, b⟩
      simp [multiplicationCoordinateDAG, multiplicationCoordinateValueList,
        addDAG_eval, multiplicationTermDAG_eval, ih]

theorem multiplicationCoordinateDAG_size {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (c : Fin e)
    (ps : List (Fin e × Fin e)) :
    (multiplicationCoordinateDAG D c ps).size = 1 + 6 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp [multiplicationCoordinateDAG, addDAG_size, multiplicationTermDAG_size,
        ih, Nat.add_assoc]
      omega

noncomputable def multiplicationCoordinateFamily {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) :
    Fin e → FiniteDAG (Fin e ⊕ Fin e) K :=
  fun c => multiplicationCoordinateDAG D c (coordinatePairList e)

noncomputable def multiplicationCoordinateBank {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) :
    PackedFamily (Fin e ⊕ Fin e) K e :=
  packFamily e (multiplicationCoordinateFamily D)

theorem familyNodeCount_constant {σ K : Type} [CommSemiring K] (e n : ℕ)
    (family : Fin e → FiniteDAG σ K)
    (h : ∀ i, (family i).size = n) :
    familyNodeCount e family = e * n := by
  induction e with
  | zero => simp [familyNodeCount]
  | succ e ih =>
      have hprev := ih (fun i => family i.castSucc)
        (by intro i; exact h i.castSucc)
      simp only [familyNodeCount]
      rw [hprev, h (Fin.last e)]
      simp [Nat.succ_mul]

theorem multiplicationCoordinateBank_size {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) :
    (multiplicationCoordinateBank D).size = e * (1 + 6 * (e * e)) := by
  rw [multiplicationCoordinateBank, packFamily_size]
  have hfamily : ∀ c : Fin e,
      (multiplicationCoordinateFamily D c).size = 1 + 6 * (e * e) := by
    intro c
    simp [multiplicationCoordinateFamily, multiplicationCoordinateDAG_size,
      coordinatePairList_length]
  rw [familyNodeCount_constant e (1 + 6 * (e * e))
    (multiplicationCoordinateFamily D) hfamily]

theorem multiplicationCoordinateBank_eval {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e)
    (x y : E) (c : Fin e) :
    OrderedProgram.run (multiplicationCoordinateBank D).nodes
      (RingHom.id K)
      (fun s => match s with
        | .inl i => D.coord x i
        | .inr j => D.coord y j)
      (    (multiplicationCoordinateBank D).output c) = D.coord (x * y) c := by
  calc
    _ = (multiplicationCoordinateFamily D c).eval (RingHom.id K)
        (fun s => match s with
          | .inl i => D.coord x i
          | .inr j => D.coord y j) :=
      packFamily_eval e (multiplicationCoordinateFamily D) (RingHom.id K)
        (fun s => match s with
          | .inl i => D.coord x i
          | .inr j => D.coord y j) c
    _ = D.coord (x * y) c := by
      simp only [multiplicationCoordinateFamily]
      rw [multiplicationCoordinateDAG_eval]
      simp only [multiplicationCoordinateValueList]
      rw [coordinatePairList_sum_eq_nested e
        (fun i j => D.coord x i * D.coord y j * D.multiplication i j c)]
      simpa using (D.coord_mul x y c).symm

theorem CoordinateSystem.coord_add {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x y : E) (i : Fin e) :
    D.coord (x + y) i = D.coord x i + D.coord y i := by
  simp [coord]

theorem inputDAG_eval {σ K : Type} [CommSemiring K] (x : σ) (ρ : σ → K) :
    (inputDAG x).eval (RingHom.id K) ρ = ρ x := by
  change OrderedProgram.run (inputDAG x).nodes (RingHom.id K) ρ (Fin.last 0) = _
  simp only [inputDAG, OrderedProgram.run, Fin.lastCases_last]


def addCoordinateDAG {K : Type} [CommSemiring K] {e : ℕ} (i : Fin e) :
    FiniteDAG (Fin e ⊕ Fin e) K :=
  ⟨3,
    .snoc
      (.snoc
        (.snoc .nil (.input (.inl i)))
        (.input (.inr i)))
      (.add (Fin.castSucc (Fin.last 0)) (Fin.last 1)),
    Fin.last 2⟩

theorem addCoordinateDAG_size {K : Type} [CommSemiring K] {e : ℕ} (i : Fin e) :
    (addCoordinateDAG (K := K) i).size = 3 := rfl

theorem addCoordinateDAG_eval {K : Type} [CommSemiring K] {e : ℕ}
    (i : Fin e) (ρ : Fin e ⊕ Fin e → K) :
    (addCoordinateDAG i).eval (RingHom.id K) ρ =
      ρ (.inl i) + ρ (.inr i) := by
  change OrderedProgram.run (addCoordinateDAG i).nodes
    (RingHom.id K) ρ (Fin.last 2) = _
  simp only [addCoordinateDAG, OrderedProgram.run,
    Fin.lastCases_last, Fin.lastCases_castSucc]

noncomputable def constantCoordinateFamily {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) :
    Fin e → FiniteDAG τ K :=
  fun i => constantDAG (D.coord x i)

noncomputable def constantCoordinateBank {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) :
    PackedFamily τ K e :=
  packFamily e (constantCoordinateFamily D x)

def wireCoordinateFamily {K : Type} [CommSemiring K] {e : ℕ} :
    Fin e → FiniteDAG (Fin e ⊕ Fin e) K :=
  fun i => inputDAG (.inl i)

def wireCoordinateBank {K : Type} [CommSemiring K] {e : ℕ} :
    PackedFamily (Fin e ⊕ Fin e) K e :=
  packFamily e wireCoordinateFamily

def addCoordinateFamily {K : Type} [CommSemiring K] {e : ℕ} :
    Fin e → FiniteDAG (Fin e ⊕ Fin e) K :=
  fun i => addCoordinateDAG i

def addCoordinateBank {K : Type} [CommSemiring K] {e : ℕ} :
    PackedFamily (Fin e ⊕ Fin e) K e :=
  packFamily e addCoordinateFamily

theorem constantCoordinateBank_size {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) :
    (constantCoordinateBank (τ := τ) D x).size = e := by
  rw [constantCoordinateBank, packFamily_size]
  rw [familyNodeCount_constant e 1 (constantCoordinateFamily D x)]
  · simp
  · intro i
    simp [constantCoordinateFamily, constantDAG]

theorem wireCoordinateBank_size {K : Type} [CommSemiring K] {e : ℕ} :
    (wireCoordinateBank (K := K) (e := e)).size = e := by
  rw [wireCoordinateBank, packFamily_size]
  rw [familyNodeCount_constant e 1 wireCoordinateFamily]
  · simp
  · intro i
    rfl

theorem addCoordinateBank_size {K : Type} [CommSemiring K] {e : ℕ} :
    (addCoordinateBank (K := K) (e := e)).size = 3 * e := by
  rw [addCoordinateBank, packFamily_size]
  rw [familyNodeCount_constant e 3 addCoordinateFamily]
  · simp [Nat.mul_comm]
  · intro i
    rfl

theorem wireCoordinateBank_eval {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) (c : Fin e) :
    OrderedProgram.run (wireCoordinateBank (K := K) (e := e)).nodes
      (RingHom.id K)
      (fun s : Fin e ⊕ Fin e => match s with
        | Sum.inl i => D.coord x i
        | Sum.inr _ => 0)
      ((wireCoordinateBank (K := K) (e := e)).output c) = D.coord x c := by
  calc
    _ = (wireCoordinateFamily c).eval (RingHom.id K)
        (fun s : Fin e ⊕ Fin e => match s with
          | Sum.inl i => D.coord x i
          | Sum.inr _ => 0) :=
      packFamily_eval e wireCoordinateFamily (RingHom.id K)
        (fun s : Fin e ⊕ Fin e => match s with
          | Sum.inl i => D.coord x i
          | Sum.inr _ => 0) c
    _ = D.coord x c := by
      rw [wireCoordinateFamily]
      exact inputDAG_eval (σ := Fin e ⊕ Fin e) (K := K) (Sum.inl c) _

theorem addCoordinateBank_eval {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x y : E) (c : Fin e) :
    OrderedProgram.run (addCoordinateBank (K := K) (e := e)).nodes
      (RingHom.id K)
      (fun s : Fin e ⊕ Fin e => match s with
        | Sum.inl i => D.coord x i
        | Sum.inr i => D.coord y i)
      ((addCoordinateBank (K := K) (e := e)).output c) = D.coord (x + y) c := by
  calc
    _ = (addCoordinateFamily c).eval (RingHom.id K)
        (fun s : Fin e ⊕ Fin e => match s with
          | Sum.inl i => D.coord x i
          | Sum.inr i => D.coord y i) :=
      packFamily_eval e addCoordinateFamily (RingHom.id K)
        (fun s : Fin e ⊕ Fin e => match s with
          | Sum.inl i => D.coord x i
          | Sum.inr i => D.coord y i) c
    _ = D.coord (x + y) c := by
      rw [addCoordinateFamily, addCoordinateDAG_eval]
      exact D.coord_add x y c |>.symm
structure CoordinateInputData {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (τ σ : Type) where
  value : (τ → K) → σ → E
  circuits : σ → Fin e → FiniteDAG τ K
  correct : ∀ ρ x i,
    (circuits x i).eval (RingHom.id K) ρ = D.coord (value ρ x) i

def inputCoordinateBank {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} {D : CoordinateSystem K E e}
    (I : CoordinateInputData D τ σ) (x : σ) : PackedFamily τ K e :=
  packFamily e (I.circuits x)

theorem inputCoordinateBank_size {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} {D : CoordinateSystem K E e}
    (I : CoordinateInputData D τ σ) (x : σ) :
    (inputCoordinateBank I x).size = familyNodeCount e (I.circuits x) := by
  rw [inputCoordinateBank, packFamily_size]

theorem inputCoordinateBank_eval {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} {D : CoordinateSystem K E e}
    (I : CoordinateInputData D τ σ) (ρ : τ → K) (x : σ) (i : Fin e) :
    OrderedProgram.run (inputCoordinateBank I x).nodes (RingHom.id K) ρ
      ((inputCoordinateBank I x).output i) = D.coord (I.value ρ x) i := by
  calc
    _ = (I.circuits x i).eval (RingHom.id K) ρ :=
      packFamily_eval e (I.circuits x) (RingHom.id K) ρ i
    _ = D.coord (I.value ρ x) i := I.correct ρ x i

theorem constantCoordinateBank_eval {K E τ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (x : E) (i : Fin e)
    (ρ : τ → K) :
    OrderedProgram.run (constantCoordinateBank (τ := τ) D x).nodes
      (RingHom.id K) ρ
      ((constantCoordinateBank (τ := τ) D x).output i) = D.coord x i := by
  calc
    _ = (constantCoordinateFamily D x i).eval (RingHom.id K) ρ :=
      packFamily_eval e (constantCoordinateFamily D x) (RingHom.id K) ρ i
    _ = D.coord x i := by
      simp [constantCoordinateFamily, constantDAG_eval]

/-- A recursively translated shared coordinate bank for a source program. -/
structure CoordinateProgram (τ K : Type) (e m : ℕ) where
  size : ℕ
  program : OrderedProgram τ K size
  output : Fin m → Fin e → Fin size

def appendCoordinateBlock {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k) (bank : PackedFamily τ K e) :
    CoordinateProgram τ K e (k + 1) where
  size := previous.size + bank.size
  program := OrderedProgram.append previous.program bank.nodes
  output := fun g c =>
    Fin.lastCases
      (Fin.natAdd previous.size (bank.output c))
      (fun j => Fin.castAdd bank.size (previous.output j c)) g

def substituteCoordinateBlock {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k)
    (bank : PackedFamily (Fin e ⊕ Fin e) K e)
    (replacement : (Fin e ⊕ Fin e) → Fin previous.size) :
    CoordinateProgram τ K e (k + 1) where
  size := previous.size + bank.size
  program := OrderedProgram.substituteProgram previous.program replacement bank.nodes
  output := fun g c =>
    Fin.lastCases
      (Fin.natAdd previous.size (bank.output c))
      (fun j => Fin.castAdd bank.size (previous.output j c)) g

theorem appendCoordinateBlock_old {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k) (bank : PackedFamily τ K e)
    (ρ : τ → K) (j : Fin k) (i : Fin e) :
    OrderedProgram.run (appendCoordinateBlock previous bank).program (RingHom.id K) ρ
      ((appendCoordinateBlock previous bank).output (Fin.castSucc j) i) =
    OrderedProgram.run previous.program (RingHom.id K) ρ (previous.output j i) := by
  simp [appendCoordinateBlock, OrderedProgram.run_append_prefix]

theorem appendCoordinateBlock_last {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k) (bank : PackedFamily τ K e)
    (ρ : τ → K) (i : Fin e) :
    OrderedProgram.run (appendCoordinateBlock previous bank).program (RingHom.id K) ρ
      ((appendCoordinateBlock previous bank).output (Fin.last k) i) =
    OrderedProgram.run bank.nodes (RingHom.id K) ρ (bank.output i) := by
  simp [appendCoordinateBlock, OrderedProgram.run_append]

theorem substituteCoordinateBlock_old {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k)
    (bank : PackedFamily (Fin e ⊕ Fin e) K e)
    (replacement : (Fin e ⊕ Fin e) → Fin previous.size)
    (ρ : τ → K) (j : Fin k) (i : Fin e) :
    OrderedProgram.run (substituteCoordinateBlock previous bank replacement).program
      (RingHom.id K) ρ
      ((substituteCoordinateBlock previous bank replacement).output (Fin.castSucc j) i) =
    OrderedProgram.run previous.program (RingHom.id K) ρ (previous.output j i) := by
  simp [substituteCoordinateBlock, OrderedProgram.run_substitute_prefix]

theorem substituteCoordinateBlock_last {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k)
    (bank : PackedFamily (Fin e ⊕ Fin e) K e)
    (replacement : (Fin e ⊕ Fin e) → Fin previous.size)
    (ρ : τ → K) (i : Fin e) :
    OrderedProgram.run (substituteCoordinateBlock previous bank replacement).program
      (RingHom.id K) ρ
      ((substituteCoordinateBlock previous bank replacement).output (Fin.last k) i) =
    OrderedProgram.run bank.nodes (RingHom.id K)
      (fun s => OrderedProgram.run previous.program (RingHom.id K) ρ (replacement s))
      (bank.output i) := by
  simpa [substituteCoordinateBlock] using
    (OrderedProgram.run_substitute previous.program replacement bank.nodes
      (RingHom.id K) ρ (bank.output i))

noncomputable def translateCoordinateProgram {K E τ σ : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e)
    (I : CoordinateInputData D τ σ) :
    {m : ℕ} → OrderedProgram σ E m → CoordinateProgram τ K e m
  | 0, .nil => ⟨0, .nil, fun i => Fin.elim0 i⟩
  | _, .snoc source instruction =>
      let previous := translateCoordinateProgram D I source
      match instruction with
      | .input s => appendCoordinateBlock previous (inputCoordinateBank I s)
      | .constant c => appendCoordinateBlock previous (constantCoordinateBank D c)
      | .wire a =>
          substituteCoordinateBlock previous wireCoordinateBank
            (fun q => match q with
              | .inl i => previous.output a i
              | .inr i => previous.output a i)
      | .add a b =>
          substituteCoordinateBlock previous addCoordinateBank
            (fun q => match q with
              | .inl i => previous.output a i
              | .inr i => previous.output b i)
      | .mul a b =>
          substituteCoordinateBlock previous (multiplicationCoordinateBank D)
            (fun q => match q with
              | .inl i => previous.output a i
              | .inr i => previous.output b i)

end P06CompactNormCircuit.Internal

namespace P06CompactNormCircuit.Internal
open P06TwoTreeCircuit Module MvPolynomial

variable {K E σ : Type} [Field K] [Field E] [Algebra K E] {e m t r : ℕ}

/-- Normalize a finite basis by its first vector. This is existence, not a
    uniform algorithm for finding a finite-field presentation. -/
noncomputable def normalizedSystem (K E : Type) [Field K] [Field E] [Algebra K E]
    [Finite E] : {D : CoordinateSystem K E (finrank K E) //
      D.basis ⟨0, Module.finrank_pos⟩ = 1} := by
  let b := Module.finBasis K E
  let i : Fin (finrank K E) := ⟨0, Module.finrank_pos⟩
  let u := LinearEquiv.smulOfNeZero E E (b i)⁻¹ (inv_ne_zero (b.ne_zero i))
  let c := b.map (u.restrictScalars K)
  refine ⟨⟨c, fun a b j => c.repr (c a * c b) j, fun _ _ _ => rfl⟩, ?_⟩
  change c i = 1
  rw [show c = b.map (u.restrictScalars K) from rfl, Basis.map_apply]
  change (b i)⁻¹ * b i = 1
  exact inv_mul_cancel₀ (b.ne_zero i)

end P06CompactNormCircuit.Internal


namespace P06CompactNormCircuit.Internal

open P06TwoTreeCircuit

variable {K E τ σ : Type} [Field K] [Field E] [Algebra K E] {e m : ℕ}
    (D : CoordinateSystem K E e) (I : CoordinateInputData D τ σ)

private def bankValue (b : CoordinateProgram τ K e m) (ρ : τ → K)
    (j : Fin m) (i : Fin e) : K :=
  b.program.run (RingHom.id K) ρ (b.output j i)

/-- The translated bank retains every source node, not just the final output. -/
theorem translateCoordinateProgram_eval (source : OrderedProgram σ E m)
    (ρ : τ → K) (j : Fin m) (i : Fin e) :
    (translateCoordinateProgram D I source).program.run (RingHom.id K) ρ
      ((translateCoordinateProgram D I source).output j i) =
    D.coord (source.run (RingHom.id E) (I.value ρ) j) i := by
  induction source generalizing i with
  | nil => exact Fin.elim0 j
  | @snoc n p op ih =>
    let prev := translateCoordinateProgram D I p
    let v := p.run (RingHom.id E) (I.value ρ)
    have inputs (a b : Fin n) :
        (fun s : Fin e ⊕ Fin e => prev.program.run (RingHom.id K) ρ
          (match s with
           | .inl c => prev.output a c
           | .inr c => prev.output b c)) =
        (fun s : Fin e ⊕ Fin e => match s with
          | .inl c => D.coord (v a) c
          | .inr c => D.coord (v b) c) := by
      funext s
      cases s with
      | inl c => exact ih a c
      | inr c => exact ih b c
    change bankValue (translateCoordinateProgram D I (p.snoc op)) ρ j i = _
    induction j using Fin.lastCases with
    | cast j =>
      cases op <;> simp only [translateCoordinateProgram] <;>
        simp only [bankValue, appendCoordinateBlock_old, substituteCoordinateBlock_old,
          OrderedProgram.run, Fin.lastCases_castSucc] <;>
        exact ih j i
    | last =>
      cases op <;> simp only [translateCoordinateProgram] <;>
        simp only [bankValue, appendCoordinateBlock_last, substituteCoordinateBlock_last,
          OrderedProgram.run, Fin.lastCases_last]
      · exact inputCoordinateBank_eval I ρ _ i
      · rw [wireCoordinateBank, packFamily_eval, wireCoordinateFamily, inputDAG_eval]
        exact ih _ i
      · exact constantCoordinateBank_eval D _ i ρ
      · rename_i a b
        exact (congrArg (fun r => addCoordinateBank.nodes.run (RingHom.id K) r
          (addCoordinateBank.output i)) (inputs a b)).trans (addCoordinateBank_eval D (v a) (v b) i)
      · rename_i a b
        exact (congrArg (fun r => (multiplicationCoordinateBank D).nodes.run (RingHom.id K) r
          ((multiplicationCoordinateBank D).output i)) (inputs a b)).trans
          (multiplicationCoordinateBank_eval D (v a) (v b) i)

/-- Input banks are charged once per source input node, independently of fan-out. -/
def coordinateInputCost {D : CoordinateSystem K E e} (I : CoordinateInputData D τ σ) :
    {n : ℕ} → OrderedProgram σ E n → ℕ
  | _, .nil => 0
  | _, .snoc p op => coordinateInputCost I p + match op with
    | .input x => familyNodeCount e (I.circuits x)
    | _ => 0

theorem translateCoordinateProgram_size_le (source : OrderedProgram σ E m) :
    (translateCoordinateProgram D I source).size ≤
      coordinateInputCost I source + m * (e * (3 + 6 * (e * e))) := by
  induction source with
  | nil => simp [translateCoordinateProgram, coordinateInputCost]
  | @snoc n p op ih =>
    have h : 3 * e ≤ e * (3 + 6 * (e * e)) := by
      rw [Nat.mul_comm 3 e]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hm : e * (1 + 6 * (e * e)) ≤ e * (3 + 6 * (e * e)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (by decide) _)
    cases op <;> simp only [translateCoordinateProgram, coordinateInputCost,
      appendCoordinateBlock, substituteCoordinateBlock, inputCoordinateBank_size,
      constantCoordinateBank_size, wireCoordinateBank_size, addCoordinateBank_size,
      multiplicationCoordinateBank_size, Nat.succ_mul n] <;> omega

#print axioms translateCoordinateProgram_eval
#print axioms translateCoordinateProgram_size_le

open MvPolynomial

section ScalarInputs

variable (one : Fin e) (hone : D.basis one = 1)
include hone

theorem coord_algebraMap (x : K) (i : Fin e) :
    D.coord (algebraMap K E x) i = if i = one then x else 0 := by
  rw [← (Algebra.smul_def x (1 : E)).trans (mul_one _)]
  rw [← hone]
  simp [CoordinateSystem.coord, Finsupp.single_apply, eq_comm]

/-- A base-field variable needs one input node and one zero per other coordinate. -/
noncomputable def scalarCoordinateInputs (σ : Type) : CoordinateInputData D σ σ where
  value ρ x := algebraMap K E (ρ x)
  circuits x i := if i = one then inputDAG x else constantDAG 0
  correct ρ x i := by
    rw [coord_algebraMap D one hone]
    split <;> simp [inputDAG_eval, constantDAG_eval]

theorem scalarCoordinateInputs_size (source : OrderedProgram σ E m) :
    (translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source).size ≤
      m * e + m * (e * (3 + 6 * (e * e))) := by
  apply (translateCoordinateProgram_size_le D _ source).trans
  apply Nat.add_le_add_right
  have count (x : σ) :
      familyNodeCount e ((scalarCoordinateInputs D one hone σ).circuits x) = e := by
    rw [familyNodeCount_constant e 1]
    · exact Nat.mul_one e
    · intro i
      simp only [scalarCoordinateInputs]
      split <;> rfl
  induction source with
  | nil => simp [coordinateInputCost]
  | @snoc n p op ih =>
    cases op <;> simp only [coordinateInputCost, count, Nat.succ_mul n] <;> omega

end ScalarInputs

private theorem mulBankPoly (i : Fin e) (ρ : Fin e ⊕ Fin e → MvPolynomial σ K) :
    (multiplicationCoordinateBank D).nodes.run C ρ ((multiplicationCoordinateBank D).output i) =
      ∑ a : Fin e, ∑ b : Fin e,
        ρ (.inl a) * ρ (.inr b) * C (D.multiplication a b i) := by
  let f (a b : Fin e) := ρ (.inl a) * ρ (.inr b) * C (D.multiplication a b i)
  have term (a b : Fin e) :
      (multiplicationTermDAG a b (D.multiplication a b i)).eval C ρ = f a b := by
    simp only [FiniteDAG.eval, FiniteDAG.evalAt, multiplicationTermDAG, OrderedProgram.run,
      Fin.lastCases_last, Fin.lastCases_castSucc, f]
  rw [multiplicationCoordinateBank, packFamily_eval, multiplicationCoordinateFamily,
    ← coordinatePairList_sum_eq_nested e f]
  generalize coordinatePairList e = ps
  induction ps with
  | nil =>
    simp only [multiplicationCoordinateDAG, constantDAG, FiniteDAG.eval, FiniteDAG.evalAt,
      OrderedProgram.run, Fin.lastCases_last, map_zero, List.map_nil, List.sum_nil]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    simp only [multiplicationCoordinateDAG, addDAG_eval, term, ih, List.map_cons, List.sum_cons]

private theorem coeff_mulBank (i : Fin e) (ρ : Fin e ⊕ Fin e → MvPolynomial σ K)
    (x y : MvPolynomial σ E)
    (hx : ∀ a d, coeff d (ρ (.inl a)) = D.coord (coeff d x) a)
    (hy : ∀ b d, coeff d (ρ (.inr b)) = D.coord (coeff d y) b)
    (d : σ →₀ ℕ) :
    coeff d ((multiplicationCoordinateBank D).nodes.run C ρ
      ((multiplicationCoordinateBank D).output i)) = D.coord (coeff d (x * y)) i := by
  classical
  have scale (p : MvPolynomial σ K) (c : K) : coeff d (p * C c) = coeff d p * c := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  have coordSum (s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (f : _ → E) :
      D.coord (∑ z ∈ s, f z) i = ∑ z ∈ s, D.coord (f z) i :=
    map_sum (D.basis.coord i) f s
  rw [mulBankPoly, coeff_mul x y, coordSum]
  simp only [coeff_sum, scale, coeff_mul, hx, hy, Finset.sum_mul, D.coord_mul]
  rw [Finset.sum_comm (s := Finset.antidiagonal d)]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

private noncomputable def polyBankValue (b : CoordinateProgram σ K e m) (j : Fin m) (i : Fin e) :
    MvPolynomial σ K := b.program.run C X (b.output j i)

section Polynomial

variable (one : Fin e) (hone : D.basis one = 1)

/-- Ordinary coefficients at every monomial and every node, without polynomial
    interpolation or any field-cardinality constraint. -/
theorem translateCoordinateProgram_coeff (source : OrderedProgram σ E m)
    (j : Fin m) (i : Fin e) (d : σ →₀ ℕ) :
    let b := translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source
    coeff d (b.program.run C X (b.output j i)) =
      D.coord (coeff d (source.run C X j)) i := by
  classical
  let I := scalarCoordinateInputs D one hone σ
  change coeff d (polyBankValue (translateCoordinateProgram D I source) j i) = _
  induction source generalizing i d with
  | nil => exact Fin.elim0 j
  | @snoc n p op ih =>
    induction j using Fin.lastCases with
    | cast j =>
      cases op <;> simp only [translateCoordinateProgram] <;>
        simp only [polyBankValue, appendCoordinateBlock, substituteCoordinateBlock,
          Fin.lastCases_castSucc, OrderedProgram.run_append_prefix,
          OrderedProgram.run_substitute_prefix, OrderedProgram.run] <;> exact ih j i d
    | last =>
      cases op <;> simp only [translateCoordinateProgram] <;>
        simp only [polyBankValue, appendCoordinateBlock, substituteCoordinateBlock,
          Fin.lastCases_last, OrderedProgram.run_append, OrderedProgram.run_substitute,
          OrderedProgram.run]
      · rename_i x
        rw [inputCoordinateBank, packFamily_eval]
        have hX : coeff d (X x : MvPolynomial σ E) =
            algebraMap K E (coeff d (X x : MvPolynomial σ K)) := by
          simp [coeff_X, apply_ite (algebraMap K E)]
        rw [hX, coord_algebraMap D one hone]
        simp only [I, scalarCoordinateInputs]
        split <;> simp only [inputDAG, constantDAG, FiniteDAG.eval, FiniteDAG.evalAt,
          OrderedProgram.run, Fin.lastCases_last, map_zero, coeff_zero]
      · rw [wireCoordinateBank, packFamily_eval, wireCoordinateFamily]
        simp only [inputDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
          Fin.lastCases_last]
        exact ih _ i d
      · rw [constantCoordinateBank, packFamily_eval, constantCoordinateFamily]
        simp only [constantDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
          Fin.lastCases_last, coeff_C]
        split <;> simp [CoordinateSystem.coord]
      · rename_i a b
        rw [addCoordinateBank, packFamily_eval, addCoordinateFamily]
        simp only [addCoordinateDAG, FiniteDAG.eval, FiniteDAG.evalAt, OrderedProgram.run,
          Fin.lastCases_last, Fin.lastCases_castSucc, coeff_add, D.coord_add]
        exact congrArg₂ (· + ·) (ih a i d) (ih b i d)
      · rename_i a b
        apply coeff_mulBank
        · exact fun c z => ih a c z
        · exact fun c z => ih b c z

/-- A coefficientwise descended output is recovered exactly in the coordinate of one. -/
theorem translateCoordinateProgram_polynomial (source : OrderedProgram σ E m)
    (j : Fin m) (q : MvPolynomial σ K)
    (hq : source.run C X j = MvPolynomial.map (algebraMap K E) q) :
    let b := translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source
    b.program.run C X (b.output j one) = q := by
  apply MvPolynomial.ext
  intro d
  have h := translateCoordinateProgram_coeff D one hone source j one d
  rw [hq, coeff_map, coord_algebraMap D one hone, if_pos rfl] at h
  exact h

/-- Coefficient membership suffices; no independently supplied K polynomial or circuit. -/
theorem translateCoordinateProgram_descent (source : OrderedProgram σ E m) (j : Fin m)
    (h : ∀ d, ∃ x : K, coeff d (source.run C X j) = algebraMap K E x) :
    let b := translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source
    MvPolynomial.map (algebraMap K E) (b.program.run C X (b.output j one)) =
      source.run C X j := by
  apply MvPolynomial.ext
  intro d
  obtain ⟨x, hx⟩ := h d
  have hc := translateCoordinateProgram_coeff D one hone source j one d
  rw [hx, coord_algebraMap D one hone, if_pos rfl] at hc
  rw [coeff_map, hc, hx]

/-- Evaluating the actual coordinate polynomial agrees with the scalar-input translation. -/
theorem translateCoordinateProgram_polynomial_eval (source : OrderedProgram σ E m)
    (j : Fin m) (i : Fin e) (ρ : σ → K) :
    let b := translateCoordinateProgram D (scalarCoordinateInputs D one hone σ) source
    MvPolynomial.eval ρ (b.program.run C X (b.output j i)) =
      D.coord (source.run (RingHom.id E) (fun x => algebraMap K E (ρ x)) j) i := by
  have commute {n : ℕ} (p : OrderedProgram σ K n) (a : Fin n) :
      MvPolynomial.eval ρ (p.run C X a) = p.run (RingHom.id K) ρ a := by
    induction p with
    | nil => exact Fin.elim0 a
    | snoc p op ih =>
      induction a using Fin.lastCases with
      | cast a => simp only [OrderedProgram.run, Fin.lastCases_castSucc, ih]
      | last => cases op <;> simp [OrderedProgram.run, ih]
  dsimp only
  rw [commute]
  exact translateCoordinateProgram_eval D (scalarCoordinateInputs D one hone σ) source ρ j i

end Polynomial

#print axioms coord_algebraMap
#print axioms scalarCoordinateInputs_size
#print axioms translateCoordinateProgram_coeff
#print axioms translateCoordinateProgram_polynomial
#print axioms translateCoordinateProgram_descent
#print axioms translateCoordinateProgram_polynomial_eval

end P06CompactNormCircuit.Internal


/-! An explicit ordered DAG for the affine row product. -/

namespace P06CompactNormCircuit

open P06CompactNormCircuit.Internal P06TwoTreeCircuit P06AffineCoefficient
open MvPolynomial

variable {E : Type} [Field E]

/-- Append one multiplication gate to two disjoint ordered DAGs. -/
def mulDAG {σ : Type} (p q : FiniteDAG σ E) : FiniteDAG σ E :=
  ⟨p.size + q.size + 1,
    .snoc (.append p.nodes q.nodes)
      (.mul (Fin.castAdd q.size p.output) (Fin.natAdd p.size q.output)),
    Fin.last (p.size + q.size)⟩

theorem mulDAG_size {σ : Type} (p q : FiniteDAG σ E) :
    (mulDAG p q).size = p.size + q.size + 1 := rfl

theorem mulDAG_eval {σ R : Type} [CommSemiring R] (p q : FiniteDAG σ E)
    (coeff : E →+* R) (ρ : σ → R) :
    (mulDAG p q).eval coeff ρ = p.eval coeff ρ * q.eval coeff ρ := by
  change OrderedProgram.run (OrderedProgram.snoc (OrderedProgram.append p.nodes q.nodes)
    (.mul (Fin.castAdd q.size p.output) (Fin.natAdd p.size q.output))) coeff ρ
    (Fin.last (p.size + q.size)) = _
  simp only [OrderedProgram.run, Fin.lastCases_last]
  rw [OrderedProgram.run_append_prefix, OrderedProgram.run_append]
  rfl

/-- One affine summand `C (A i j) * affineVariable j`, represented by two
    leaves and one multiplication gate. The input slot includes the constant
    column, whose valuation is supplied as 1. -/
def affineTermDAG {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (i j : Fin (n + 1)) : FiniteDAG (Fin (n + 1)) E :=
  ⟨3,
    .snoc (.snoc (.snoc .nil (.constant (A i j))) (.input j))
      (.mul (Fin.castSucc (Fin.last 0)) (Fin.last 1)),
    Fin.last 2⟩

theorem affineTermDAG_size {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (i j : Fin (n + 1)) : (affineTermDAG A i j).size = 3 := rfl

theorem affineTermDAG_eval {n : ℕ} {R : Type} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (i j : Fin (n + 1)) (coeff : E →+* R) (ρ : Fin (n + 1) → R) :
    (affineTermDAG A i j).eval coeff ρ = coeff (A i j) * ρ j := by
  change OrderedProgram.run (affineTermDAG A i j).nodes coeff ρ (Fin.last 2) = _
  simp only [affineTermDAG, OrderedProgram.run, Fin.lastCases_last,
    Fin.lastCases_castSucc]

/-- A row sum, folded as actual add-gate DAGs (no expression-tree
    interpretation or assumed circuit existence). -/
def rowDAG {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (i : Fin (n + 1)) : List (Fin (n + 1)) → FiniteDAG (Fin (n + 1)) E
  | [] => constantDAG 0
  | j :: js => addDAG (affineTermDAG A i j) (rowDAG A i js)

theorem rowDAG_eval {n : ℕ} {R : Type} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (i : Fin (n + 1)) (js : List (Fin (n + 1)))
    (coeff : E →+* R) (ρ : Fin (n + 1) → R) :
    (rowDAG A i js).eval coeff ρ =
      (js.map fun j => coeff (A i j) * ρ j).sum := by
  induction js with
  | nil =>
    change coeff 0 = 0
    simp
  | cons j js ih =>
    simp [rowDAG, addDAG_eval, affineTermDAG_eval, ih]

theorem rowDAG_size {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (i : Fin (n + 1)) (js : List (Fin (n + 1))) :
    (rowDAG A i js).size = 1 + 4 * js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp [rowDAG, addDAG_size, affineTermDAG_size, ih]
    omega

/-- Product of row circuits, sharing all prior gates through ordered
    concatenation. -/
noncomputable def rowProductDAG {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    List (Fin (n + 1)) → FiniteDAG (Fin (n + 1)) E
  | [] => constantDAG 1
  | i :: is => mulDAG (rowDAG A i Finset.univ.toList) (rowProductDAG A is)

theorem rowProductDAG_eval {n : ℕ} {R : Type} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (is : List (Fin (n + 1))) (coeff : E →+* R) (ρ : Fin (n + 1) → R) :
    (rowProductDAG A is).eval coeff ρ =
      (is.map fun i => (Finset.univ.toList.map fun j =>
        coeff (A i j) * ρ j).sum).prod := by
  induction is with
  | nil =>
    change coeff 1 = 1
    simp
  | cons i is ih =>
    simp [rowProductDAG, mulDAG_eval, rowDAG_eval, ih]

theorem rowProductDAG_size {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E)
    (is : List (Fin (n + 1))) :
    (rowProductDAG A is).size =
      1 + is.length * (2 + 4 * (n + 1)) := by
  induction is with
  | nil => simp [rowProductDAG, constantDAG]
  | cons i is ih =>
    have hlen : (Finset.univ : Finset (Fin (n + 1))).toList.length = n + 1 := by simp
    rw [rowProductDAG, mulDAG_size, rowDAG_size, hlen, ih]
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- Polynomial semantics of the constructed DAG, for arbitrary polynomial
    inputs. This is stronger than agreement merely on Boolean assignments. -/
theorem rowProductDAG_polynomial (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (rowProductDAG A Finset.univ.toList).eval
      (algebraMap E (MvPolynomial (Fin n) E))
      (fun j => affineVariable (R := E) j) = affineProduct A := by
  classical
  rw [rowProductDAG_eval]
  change (Finset.univ.toList.map fun i =>
      (Finset.univ.toList.map fun j =>
        algebraMap E (MvPolynomial (Fin n) E) (A i j) *
          affineVariable (R := E) j).sum).prod =
    ∏ i : Fin (n + 1), ∑ j : Fin (n + 1),
      MvPolynomial.C (A i j) * affineVariable (R := E) j
  have hrow (i : Fin (n + 1)) :
      (Finset.univ.toList.map fun j =>
        algebraMap E (MvPolynomial (Fin n) E) (A i j) *
          affineVariable (R := E) j).sum =
      ∑ j : Fin (n + 1), MvPolynomial.C (A i j) * affineVariable (R := E) j := by
    rw [list_map_sum_toList]
    rfl
  rw [Finset.prod_map_toList]
  apply Finset.prod_congr rfl
  intro i hi
  exact hrow i

/-- Exact node count of the fully constructed DAG: term occurrences are
    counted, including repeats; sharing is precisely the saved prefix in
    `OrderedProgram.append` inside each `addDAG`/`mulDAG`. -/
theorem affineProductDAG_node_count (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (rowProductDAG A Finset.univ.toList).size =
      1 + (n + 1) * (2 + 4 * (n + 1)) := by
  rw [rowProductDAG_size]
  simp




end P06CompactNormCircuit

namespace P06CompactNormCircuit

open P06CompactNormCircuit.Internal P06TwoTreeCircuit P06AffineCoefficient MvPolynomial

variable {E : Type} [Field E]

/-- Replace the distinguished affine input by the literal one and retain
ordinary inputs for every nonconstant slot. -/
noncomputable def affineInputBank {n : ℕ} :
    Fin (n + 1) → FiniteDAG (Fin n) E :=
  Fin.cases (constantDAG 1) (fun j => inputDAG j)

theorem affineInputBank_eval {n : ℕ} (j : Fin (n + 1)) :
    (affineInputBank (E := E) j).eval
      (algebraMap E (MvPolynomial (Fin n) E)) X =
      affineVariable (R := E) j := by
  refine Fin.cases ?zero ?succ j
  · change OrderedProgram.run
      (OrderedProgram.snoc OrderedProgram.nil (.constant (1 : E)))
      (algebraMap E (MvPolynomial (Fin n) E)) X (Fin.last 0) = _
    simp only [OrderedProgram.run, Fin.lastCases_last]
    simp [affineVariable]
  · intro k
    change OrderedProgram.run
      (OrderedProgram.snoc OrderedProgram.nil (.input k))
      (algebraMap E (MvPolynomial (Fin n) E)) X (Fin.last 0) = _
    simp only [OrderedProgram.run, Fin.lastCases_last]
    simp [affineVariable]

/-- The affine product has an actual source DAG whose input interface is
exactly `Fin n`, with no Boolean-only interpretation. -/
noncomputable def affineProductSource {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E) : FiniteDAG (Fin n) E :=
  substituteFamily affineInputBank (rowProductDAG A Finset.univ.toList)

theorem affineProductSource_polynomial (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (affineProductSource A).eval
      (algebraMap E (MvPolynomial (Fin n) E)) X = affineProduct A := by
  rw [affineProductSource, substituteFamily_eval]
  simp_rw [affineInputBank_eval]
  exact rowProductDAG_polynomial n A

theorem affineProductSource_size (n : ℕ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) E) :
    (affineProductSource A).size =
      1 + (n + 1) * (3 + 4 * (n + 1)) := by
  rw [affineProductSource, substituteFamily_size, affineProductDAG_node_count]
  have hb : familyNodeCount (n + 1) (affineInputBank (E := E)) = n + 1 := by
    rw [familyNodeCount_constant (n + 1) 1 (affineInputBank (E := E))]
    · simp [affineInputBank, constantDAG, inputDAG]
    · intro j
      cases j using Fin.cases <;> simp [affineInputBank, constantDAG, inputDAG]
  rw [hb]
  ring


open P06CompactNormCircuit.Internal P06TwoTreeCircuit MvPolynomial

/-- The literal-constant normalized coordinate system used by the established
finite-coordinate translation. -/
noncomputable def normCoordinates (E : Type) [Field E] [Algebra (ZMod 2) E]
    [Finite E] : CoordinateSystem (ZMod 2) E (Module.finrank (ZMod 2) E) :=
  (normalizedSystem (ZMod 2) E).val

noncomputable def normOneCoordinate (E : Type) [Field E] [Algebra (ZMod 2) E]
    [Finite E] : Fin (Module.finrank (ZMod 2) E) :=
  ⟨0, Module.finrank_pos⟩

/-- Compile the actual affine-product DAG into one F₂ coordinate circuit.
No word encoding, choice of a binary presentation, or payload conversion is
involved in this circuit. -/
noncomputable def affineNormCoordinateCircuit
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) : FiniteDAG (Fin n) (ZMod 2) := by
  let source := affineProductSource
    (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))
  let D := normCoordinates E
  let one := normOneCoordinate E
  let hone : D.basis one = 1 := (normalizedSystem (ZMod 2) E).property
  let I : CoordinateInputData D (Fin n) (Fin n) :=
    scalarCoordinateInputs D one hone (Fin n)
  let translated := translateCoordinateProgram D I source.nodes
  exact ⟨translated.size, translated.program,
    translated.output source.output one⟩



theorem affineNormCoordinateCircuit_size_le
    {E : Type} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) (ZMod 2) E) :
    (affineNormCoordinateCircuit b).size ≤
      (1 + (n + 1) * (3 + 4 * (n + 1))) *
        (Module.finrank (ZMod 2) E +
          Module.finrank (ZMod 2) E *
            (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) := by
  let source := affineProductSource
    (Matrix.of fun i j : Fin (n + 1) => (b j) ^ (2 ^ i.val))
  let D := normCoordinates E
  let one := normOneCoordinate E
  let hone : D.basis one = 1 := (normalizedSystem (ZMod 2) E).property
  change (translateCoordinateProgram D
      (scalarCoordinateInputs D one hone (Fin n)) source.nodes).size ≤ _
  have ht := scalarCoordinateInputs_size D one hone source.nodes
  calc
    _ ≤ source.size * Module.finrank (ZMod 2) E +
        source.size * (Module.finrank (ZMod 2) E *
          (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) := ht
    _ = (1 + (n + 1) * (3 + 4 * (n + 1))) *
        (Module.finrank (ZMod 2) E +
          Module.finrank (ZMod 2) E *
            (3 + 6 * (Module.finrank (ZMod 2) E * Module.finrank (ZMod 2) E))) := by
      rw [affineProductSource_size]
      ring

/-- The package model is the explicit output constructor for the F₂ circuit. -/
noncomputable def P06_CompactAffineNormCircuitModel :=
  @affineNormCoordinateCircuit

end P06CompactNormCircuit


