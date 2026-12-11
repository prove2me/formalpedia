-- Prove2me | Definitions.hex_53.hex_6b.Def_SQChunk028
-- name    : SQChunk028
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:03:39.184676+00:00
-- url     : https://prove2.me/theorems/536b94f3-c5c5-53b7-9015-cf5e088b89c9
-- title:
--   Squareexp chunk 28
-- statement:
--   Chunk 28 of squareexp definition chain after SQChunk027. Predecessor SQChunk027 job abe71145 PUBLISHED theorem 9bfeebae-a86b-5d30-acc9-88096124f7ab this run (harvest-run102-job-abe71145.json asserted; run101 COMPILING); chunk_28.metadata STAGED-READY sandbox lake build OK sha==gate FULL64; L1 import Definitions.Def_SQChunk005, L2 ..026, L3 ..027; 0 bans incl comments; stripped name SQChunk028.
-- source:
--   Local v4.33.1 port; see squareexp/chunk_28.lean (gate run102).

import Definitions.hex_ad.hex_5b.Def_SQChunk005
import Definitions.hex_ef.hex_5f.Def_SQChunk026
import Definitions.hex_9b.hex_fe.Def_SQChunk027
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimeField
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.SpectralBooks.AlgebraicExtensionRank -/
/-! # Asymptotic rank is invariant under algebraic scalar extension

A decomposition of a fixed power has only finitely many coefficients.
Over an algebraic extension they lie in a finite-dimensional intermediate
field, so the finite-extension estimate applies to that power.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F K X Y Z : Type*} [Field F] [Field K] [Algebra F K]

variable [Fintype X] [Fintype Y]

/-- Exact rank does not increase under extension, hence neither does
asymptotic rank. -/
theorem asymptoticRank_map_le (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) ≤ asymptoticRank T := by
  let U := fun x y z => algebraMap F K (T x y z)
  apply le_ciInf
  intro n
  have h := tensorRank_le_of_rankAtMost
    ((rankAtMost_tensorRank (Tensor.power T (n+1))).map (algebraMap F K))
  rw [← power_scalarExtension] at h
  apply (ciInf_le (f := fun k : ℕ => (tensorRank (Tensor.power U (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

/-- An algebraic extension leaves the asymptotic rank of every finite tensor unchanged. -/
theorem asymptoticRank_map_eq_of_isAlgebraic [Algebra.IsAlgebraic F K] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z => algebraMap F K (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  apply le_ciInf
  intro n
  let U := fun x y z => algebraMap F K (T x y z)
  let r := tensorRank (Tensor.power U (n+1))
  have h : Tensor.RankAtMost (fun x y z => algebraMap F K (Tensor.power T (n+1) x y z)) r := by
    rw [← power_scalarExtension]
    exact rankAtMost_tensorRank _
  obtain ⟨S, hS, hfin⟩ := exists_finiteDimensional_rankAtMost h
  have hle := asymptoticRank_le_of_finiteExtension hfin
  rw [asymptoticRank_power] at hle
  have hroot := Real.rpow_le_rpow (pow_nonneg (asymptoticRank_nonneg T) (n+1)) hle
    (inv_nonneg.mpr (Nat.cast_nonneg (n+1)))
  rw [Real.pow_rpow_inv_natCast (asymptoticRank_nonneg _) (Nat.succ_ne_zero n)] at hroot
  simpa only [Nat.cast_add, Nat.cast_one] using hroot

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 1: OAI.LinearAlgebra.SpectralBooks.AbsoluteTensorRank -/
/-! # Asymptotic rank over all fields of a characteristic

The polynomial equations expressing a decomposition over any field extension
have a solution over the algebraic closure. Combining this specialization
with finite-extension descent gives scalar invariance without an algebraicity
hypothesis, hence characteristic invariance for matrix multiplication tensors.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation

section

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
variable (K : Type*) [Field K] [Algebra F K] [IsAlgClosed K]

/-- Specialize a finite tuple to an algebraically closed field while preserving
all polynomial equalities over its ground field. -/
theorem exists_specialization {V : Type*} [Finite V] (a : V → E) :
    ∃ b : V → K, ∀ p : MvPolynomial V F, MvPolynomial.aeval a p = 0 →
      MvPolynomial.aeval b p = 0 := by
  let I := MvPolynomial.vanishingIdeal F {a}
  obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top (inferInstance : I.IsPrime))
  obtain ⟨b, hb⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨b, fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_singleton_iff b p).mp ?_⟩
  rw [← hb]
  exact hIJ ((MvPolynomial.mem_vanishingIdeal_singleton_iff a p).mpr hp)

/-- A finite tensor defined over `F` admitting an exact rank decomposition over
`E` admits one of the same size over an algebraically closed `K` extending `F`. -/
theorem rankAtMost_of_extension_to_algClosed {X Y Z : Type*}
    [Finite X] [Finite Y] [Finite Z] {T : Tensor F X Y Z} {r : ℕ}
    (h : Tensor.RankAtMost (fun x y z ↦ algebraMap F E (T x y z)) r) :
    Tensor.RankAtMost (fun x y z ↦ algebraMap F K (T x y z)) r := by
  classical
  obtain ⟨A, B, C, habc⟩ := h
  let v : Fin r × (X ⊕ Y ⊕ Z) → E := fun p ↦ p.2.elim (A p.1) (Sum.elim (B p.1) (C p.1))
  obtain ⟨w, hw⟩ := exists_specialization (F := F) K v
  refine ⟨fun i x ↦ w (i, .inl x), fun i y ↦ w (i, .inr (.inl y)),
    fun i z ↦ w (i, .inr (.inr z)), ?_⟩
  funext x y z
  let p : MvPolynomial (Fin r × (X ⊕ Y ⊕ Z)) F := MvPolynomial.C (T x y z) - ∑ i,
    MvPolynomial.X (i, .inl x) * MvPolynomial.X (i, .inr (.inl y)) * MvPolynomial.X (i, .inr (.inr z))
  have hp : MvPolynomial.aeval v p = 0 := by
    simpa [p, v, Tensor.rankOne, sub_eq_zero] using congrFun (congrFun (congrFun habc x) y) z
  simpa [p, Tensor.rankOne, sub_eq_zero] using hw p hp

/-- A scalar extension of any transcendence degree preserves the asymptotic
rank of every finite three-tensor. -/
theorem asymptoticRank_map_eq {X Y Z : Type*} [Fintype X] [Fintype Y] [Finite Z]
    (T : Tensor F X Y Z) :
    asymptoticRank (fun x y z ↦ algebraMap F E (T x y z)) = asymptoticRank T := by
  apply le_antisymm (asymptoticRank_map_le T)
  rw [← asymptoticRank_map_eq_of_isAlgebraic (K := AlgebraicClosure F) T]
  apply le_ciInf
  intro n
  let U := fun x y z ↦ algebraMap F E (T x y z)
  let V := fun x y z ↦ algebraMap F (AlgebraicClosure F) (T x y z)
  have h : Tensor.RankAtMost (fun x y z ↦ algebraMap F E (Tensor.power T (n + 1) x y z))
      (tensorRank (Tensor.power U (n + 1))) := by
    rw [← power_scalarExtension (K := E)]
    exact rankAtMost_tensorRank _
  have hV := rankAtMost_of_extension_to_algClosed (AlgebraicClosure F) h
  have hle : tensorRank (Tensor.power V (n + 1)) ≤ tensorRank (Tensor.power U (n + 1)) := by
    apply tensorRank_le_of_rankAtMost
    rw [← power_scalarExtension (K := AlgebraicClosure F)] at hV
    exact hV
  apply (ciInf_le (f := fun k : ℕ ↦ (tensorRank (Tensor.power V (k+1)) : ℝ) ^ ((k+1:ℝ)⁻¹))
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩ n).trans
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) (by positivity)

/-- All fields extending `F` give the same asymptotic rank to the matrix tensor. -/
theorem asymptoticRank_matrixTensor_baseChange (F E : Type*) [Field F] [Field E] [Algebra F E]
    (a b c : ℕ) : asymptoticRank (matrixTensor E a b c) = asymptoticRank (matrixTensor F a b c) := by
  convert asymptoticRank_map_eq (E := E) (matrixTensor F a b c) using 2
  funext x y z
  simp only [matrixTensor, Tensor.matrixCoefficients]
  split <;> simp

/-- The rectangular matrix tensor's asymptotic rank depends only on the
characteristic, including characteristic zero. -/
theorem asymptoticRank_matrixTensor_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) (a b c : ℕ) :
    asymptoticRank (matrixTensor F a b c) = asymptoticRank (matrixTensor E a b c) := by
  by_cases hzero : ringChar F = 0
  · let : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp hzero
    let : CharZero E := (CharP.ringChar_zero_iff_CharZero E).mp (hchar.symm.trans hzero)
    exact (asymptoticRank_matrixTensor_baseChange ℚ F a b c).trans
      (asymptoticRank_matrixTensor_baseChange ℚ E a b c).symm
  · let : Fact (ringChar F).Prime := ⟨(CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hzero⟩
    let : CharP E (ringChar F) := ringChar.eq_iff.mp hchar.symm
    let : Algebra (ZMod (ringChar F)) E := ZMod.algebra _ _
    let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
    exact (asymptoticRank_matrixTensor_baseChange (ZMod (ringChar F)) F a b c).trans
      (asymptoticRank_matrixTensor_baseChange (ZMod (ringChar F)) E a b c).symm

/-- The characteristic-wise comparison in the notation `CharP F p`, with `p = 0`
allowed. -/
theorem matrix_asymptoticRank_eq_of_charP (F G : Type*) [Field F] [Field G]
    (p : ℕ) [CharP F p] [CharP G p] (x y z : ℕ) :
    asymptoticRank (matrixTensor F x y z) = asymptoticRank (matrixTensor G x y z) :=
  asymptoticRank_matrixTensor_eq_of_ringChar_eq F G
    ((ringChar.eq_iff.mpr (inferInstance : CharP F p)).trans
      (ringChar.eq_iff.mpr (inferInstance : CharP G p)).symm) x y z

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 2: OAI.LinearAlgebra.SpectralBooks.RectangularCircuitModel -/
/-! # Cost-preserving translation between two division-free circuit models

The integral model records a set of available polynomials, while the formal
model names registers. Both allow free loads of inputs and field constants. -/

namespace OAI.LinearAlgebra.SpectralBooks

open OAI.MatrixMultiplication.Arithmetic
open MatrixExponent

variable {F : Type*} [Field F] {i j k : ℕ}

private abbrev Inputs (i j k : ℕ) := MatrixInput i k j
private abbrev Poly (F : Type*) [Field F] (i j k : ℕ) := Integral.Poly F i j k

/-- Reading the registers in order builds their polynomials at the same cost. -/
private theorem program_build {r : ℕ} (p : Program F (Inputs i j k) r) :
    ∃ T, Integral.Build (Integral.initial F i j k) p.cost T ∧
      Integral.initial F i j k ⊆ T ∧ ∀ t, registerPolynomial p t ∈ T := by
  induction p with
  | nil => exact ⟨_, .nil, Set.Subset.rfl, fun t => t.elim0⟩
  | step p g ih =>
    obtain ⟨T, build, initial, values⟩ := ih
    have step (g : Gate F (Inputs i j k) _) {U : Set (Poly F i j k)}
        (h : Integral.Build (Integral.initial F i j k) (p.cost + g.cost) U)
        (old : T ⊆ U) (new : gatePolynomial g (registerPolynomial p) ∈ U) :
        ∃ V, Integral.Build (Integral.initial F i j k) (p.step g).cost V ∧
          Integral.initial F i j k ⊆ V ∧ ∀ t, registerPolynomial (p.step g) t ∈ V :=
      ⟨U, h, initial.trans old, Fin.cases new (fun t => old (values t))⟩
    cases g with
    | constant c => exact step _ build Set.Subset.rfl (initial (.inl ⟨c, rfl⟩))
    | input x => exact step _ build Set.Subset.rfl (initial (.inr ⟨x, rfl⟩))
    | add x y =>
      exact step _ (build.add (values x) (values y)) (Set.subset_insert ..) (Set.mem_insert ..)
    | sub x y =>
      exact step _ (build.sub (values x) (values y)) (Set.subset_insert ..) (Set.mem_insert ..)
    | mul x y =>
      exact step _ (build.mul (values x) (values y)) (Set.subset_insert ..) (Set.mem_insert ..)

/-- A finite selection suffices even when the initially available constants form an infinite set. -/
private def CanRead (T : Set (Poly F i j k)) (cost : ℕ) : Prop :=
  ∀ s : Finset (Poly F i j k), (↑s : Set _) ⊆ T →
    ∃ (r : ℕ) (p : Program F (Inputs i j k) r), p.cost = cost ∧
      ∀ v ∈ s, ∃ t, registerPolynomial p t = v

private theorem read_initial : CanRead (Integral.initial F i j k) 0 := by
  classical
  intro s hs
  have load (v : s) : ∃ e : Expression F (Inputs i j k),
      e.cost = 0 ∧ expressionPolynomial e = v.val := by
    rcases hs v.property with ⟨c, hc⟩ | ⟨x, hx⟩
    · exact ⟨.constant c, rfl, hc⟩
    · exact ⟨.input x, rfl, hx⟩
  choose e cost value using load
  let p := Expression.compileFamily e
  refine ⟨_, p.program, p.cost_eq.trans (by simp [cost]), ?_⟩
  intro v hv
  exact ⟨p.output ⟨v, hv⟩, (registerPolynomial_compileFamily e ⟨v, hv⟩).trans (value ⟨v, hv⟩)⟩

private theorem read_binary {T : Set (Poly F i j k)} {m : ℕ} (h : CanRead T m)
    {x y : Poly F i j k} (hx : x ∈ T) (hy : y ∈ T)
    (op : Poly F i j k → Poly F i j k → Poly F i j k)
    (gate : ∀ {r : ℕ}, Fin r → Fin r → Gate F (Inputs i j k) (Fin r))
    (cost : ∀ {r} (a b : Fin r), (gate a b).cost = 1)
    (value : ∀ {r} (a b : Fin r) (v : Fin r → Poly F i j k),
      gatePolynomial (gate a b) v = op (v a) (v b)) :
    CanRead (insert (op x y) T) (m + 1) := by
  classical
  intro s hs
  let need := insert x (insert y (s.erase (op x y)))
  have old : (↑need : Set _) ⊆ T := by
    intro v hv
    simp only [need, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hv
    rcases hv with rfl | rfl | ⟨hne, hin⟩
    · exact hx
    · exact hy
    · exact (hs hin).resolve_left hne
  obtain ⟨r, p, hp, read⟩ := h need old
  obtain ⟨a, ha⟩ := read x (by simp [need])
  obtain ⟨b, hb⟩ := read y (by simp [need])
  refine ⟨_, p.step (gate a b), by simp [hp, cost], ?_⟩
  intro v hv
  by_cases he : v = op x y
  · exact ⟨0, by rw [registerPolynomial_zero, value, ha, hb, he]⟩
  · obtain ⟨t, ht⟩ := read v (by simp [need, he, hv])
    exact ⟨t.succ, ht⟩

private theorem read_build {T : Set (Poly F i j k)} {m : ℕ}
    (h : Integral.Build (Integral.initial F i j k) m T) : CanRead T m := by
  induction h with
  | nil => exact read_initial
  | add _ hx hy ih =>
    exact read_binary ih hx hy (· + ·) Gate.add (fun _ _ => rfl) (fun _ _ _ => rfl)
  | sub _ hx hy ih =>
    exact read_binary ih hx hy (· - ·) Gate.sub (fun _ _ => rfl) (fun _ _ _ => rfl)
  | mul _ hx hy ih =>
    exact read_binary ih hx hy (· * ·) Gate.mul (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- Integral circuits order dimensions as rows, columns, inner dimension. -/
private theorem computes_iff {m : ℕ} : Integral.Computes F i j k m ↔
    ∃ p : MatrixAlgorithm F i k j, FormalCorrect p ∧ p.cost = m := by
  classical
  constructor
  · rintro ⟨T, h, out⟩
    let s := Finset.univ.image (Integral.output F (i := i) (j := j) (k := k))
    obtain ⟨r, p, hp, read⟩ := read_build h s (by
      rintro v hv
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
      exact out q)
    have entry (q : Integral.Pos i j) :=
      read (Integral.output F q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    choose idx hidx using entry
    exact ⟨⟨r, p, fun a b => idx (a, b)⟩, fun a b => hidx (a, b), hp⟩
  · rintro ⟨p, correct, rfl⟩
    obtain ⟨T, build, _, read⟩ := program_build p.program
    refine ⟨T, build, fun q => ?_⟩
    have eq : registerPolynomial p.program (p.output q.1 q.2) = Integral.output F q :=
      correct q.1 q.2
    rw [← eq]
    exact read (p.output q.1 q.2)

/-- The admissible exponents agree after translating wire order to matrix dimensions. -/
theorem formalOmega_eq_integral (F : Type*) [Field F] (a b c : ℝ) :
    formalOmega F a b c = Integral.exponent F c b a := by
  unfold formalOmega Integral.exponent
  congr 1
  ext τ
  change FormalAdmissibleExponent F a b c τ ↔ Integral.Admissible F c b a τ
  constructor
  · intro h ε hε
    obtain ⟨C, hC, bound⟩ := h ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    obtain ⟨p, correct, cost⟩ := bound n hn
    exact ⟨p.cost, computes_iff.mpr ⟨p, correct, rfl⟩, cost⟩
  · intro h ε hε
    obtain ⟨C, hC, bound⟩ := h ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    obtain ⟨m, hm, cost⟩ := bound n hn
    obtain ⟨p, correct, rfl⟩ := computes_iff.mp hm
    exact ⟨p, correct, cost⟩

private theorem wireDimension_max_zero {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    wireDimension n (max w 0) = wireDimension n w := by
  rcases le_total 0 w with hw | hw
  · rw [max_eq_left hw]
  rw [max_eq_right hw]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [wireDimension, Real.rpow_zero, Nat.ceil_one]
  apply Nat.le_antisymm (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
  apply Nat.ceil_le.mpr
  simpa using Real.rpow_le_rpow_of_exponent_le hn' hw

/-- Negative weights and zero give the same rounded dimension at every admissible scale. -/
theorem formalOmega_max_zero (F : Type*) [Field F] (a b c : ℝ) :
    formalOmega F a b c = formalOmega F (max a 0) (max b 0) (max c 0) := by
  unfold formalOmega
  congr 1
  ext τ
  change FormalAdmissibleExponent F a b c τ ↔
    FormalAdmissibleExponent F (max a 0) (max b 0) (max c 0) τ
  constructor <;> intro h ε hε <;> obtain ⟨C, hC, bound⟩ := h ε hε <;>
    refine ⟨C, hC, fun n hn => ?_⟩
  · rw [wireDimension_max_zero hn a, wireDimension_max_zero hn b, wireDimension_max_zero hn c]
    exact bound n hn
  · have hp := bound n hn
    rw [wireDimension_max_zero hn a, wireDimension_max_zero hn b, wireDimension_max_zero hn c] at hp
    exact hp

end OAI.LinearAlgebra.SpectralBooks

/-! unit 3: OAI.LinearAlgebra.SpectralBooks.SquareExponent -/
/-! # Tensor powers and the square arithmetic exponent -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Foundation Filter
open scoped Topology

noncomputable section

/-- Polynomial rank growth at unit wire weights bounds the asymptotic rank of
each fixed square format, after taking roots along tensor powers. -/
theorem square_asymptoticRank_le_of_rank_growth (F : Type*) [Field F] {n : ℕ} (hn : 0 < n)
    {ω : ℝ} (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (tensorRank (matrixTensor F (wireDimension N 1) (wireDimension N 1) (wireDimension N 1)) : ℝ)
        ≤ C * (N : ℝ) ^ (ω + ε)) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ ω := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hcont : Continuous fun ε : ℝ => (n : ℝ) ^ (ω + ε) :=
    (Real.continuous_const_rpow hn').comp (continuous_const.add continuous_id)
  have hlim : Tendsto (fun ε : ℝ => (n : ℝ) ^ (ω + ε)) (𝓝[>] 0) (𝓝 ((n : ℝ) ^ ω)) := by
    simpa using (hcont.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨C, hC, hbound⟩ := hgrowth ε hε
  let r := (n : ℝ) ^ (ω + ε)
  have wd (N : ℕ) : wireDimension N 1 = N := by simp [wireDimension]
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hroot : Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero, Function.comp_def] using
      (Real.continuousAt_const_rpow (a := C) (b := 0) hC.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  apply le_of_tendsto_of_tendsto (tendsto_tensorRank_power_root _)
    (show Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹) * r) atTop (𝓝 r) by simpa using hroot.mul_const r)
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hg : (tensorRank (Tensor.power (matrixTensor F n n n) k) : ℝ) ≤ C * r ^ k := by
    rw [tensorRank_matrixTensor_power]
    have hb := hbound (n ^ k) (Nat.one_le_pow _ _ hn)
    rw [wd] at hb
    simpa only [Nat.cast_pow,
      ← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ), Real.rpow_mul_natCast
      (Nat.cast_nonneg n)] using hb
  calc
    _ ≤ (C * r ^ k) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hg (by positivity)
    _ = _ := by rw [Real.mul_rpow hC.le (pow_nonneg hr _), Real.pow_rpow_inv_natCast hr hk]

/-- Formal square circuits bound asymptotic rank over their ground field. -/
theorem square_asymptoticRank_le_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 0 < n) :
    asymptoticRank (matrixTensor F n n n) ≤ (n : ℝ) ^ formalOmega F 1 1 1 :=
  square_asymptoticRank_le_of_rank_growth F hn
    (formalOmega_admissible F (by norm_num) (by norm_num) (by norm_num)).rank_growth

/-- A uniform bound on the exponent from each finite square rank formula also holds
for the asymptotic rank, by applying it at each power of the fixed order. -/
theorem rpow_formalOmega_le_asymptoticRank (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ formalOmega F 1 1 1 ≤ asymptoticRank (matrixTensor F n n n) := by
  apply le_ciInf
  intro k
  rw [tensorRank_matrixTensor_power]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (show 0 < (k : ℝ) + 1 by positivity)).mpr
  rw [← Nat.cast_succ, Real.rpow_natCast, Real.rpow_pow_comm (Nat.cast_nonneg n), ← Nat.cast_pow]
  apply rpow_formalOmega_le_tensorRank
  exact hn.trans (le_self_pow (by omega) (by omega))

/-- At every square order at least two, asymptotic rank equals the order
raised to the formal arithmetic exponent over the same field. -/
theorem square_asymptoticRank_eq_rpow_formalOmega (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) :
    asymptoticRank (matrixTensor F n n n) = (n : ℝ) ^ formalOmega F 1 1 1 :=
  le_antisymm (square_asymptoticRank_le_rpow_formalOmega F (by omega))
    (rpow_formalOmega_le_asymptoticRank F hn)

/-- The square arithmetic exponent, defined by formal identities, depends only
on the characteristic of the field. -/
theorem formalOmega_square_eq_of_ringChar_eq (F E : Type*) [Field F] [Field E]
    (hchar : ringChar F = ringChar E) : formalOmega F 1 1 1 = formalOmega E 1 1 1 := by
  have h := asymptoticRank_matrixTensor_eq_of_ringChar_eq F E hchar 2 2 2
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide),
      square_asymptoticRank_eq_rpow_formalOmega E (by decide)] at h
  exact (Real.rpow_right_inj (by norm_num) (by norm_num)).mp h

/-- The finite asymptotic-rank radical inequality at order two alone would force
the superquadratic arithmetic lower bound over the same field. -/
theorem formalOmega_square_lower_bound_of_order_two (F : Type*) [Field F]
    (h : RadicalTest (fun _ => 2) (Real.logb 2 (asymptoticRank (matrixTensor F 2 2 2)))) :
    3 / Real.sqrt 2 ≤ formalOmega F 1 1 1 := by
  rw [square_asymptoticRank_eq_rpow_formalOmega F (by decide), Nat.cast_ofNat,
    Real.logb_rpow (by norm_num) (by norm_num)] at h
  exact square_lower_bound h

end

end SpectralBooks
end LinearAlgebra
end OAI

/-! unit 4: OAI.LinearAlgebra.TensorSpectrum.Additive.Catalyst -/
/-!
# Catalysts in the additive-state obstruction

All comparisons retain the catalyst. In particular the multiplicative induction
below keeps a single copy of `s`; it neither cancels `s` nor substitutes `s^j`.
The hypotheses are elementary ordered-semiring laws, to be instantiated by the
concrete tensor restriction semiring.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- The stable equality supplied by a cleared finite additive certificate. -/
def StableEquality (a b : S) : Prop := ∃ c : S, a + c = b + c

omit [PartialOrder S] in
theorem StableEquality.refl (a : S) : StableEquality a a := ⟨0, rfl⟩

omit [PartialOrder S] in
theorem StableEquality.symm {a b : S} (h : StableEquality a b) :
    StableEquality b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

omit [PartialOrder S] in
theorem StableEquality.trans {a b c : S}
    (hab : StableEquality a b) (hbc : StableEquality b c) :
    StableEquality a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨u + v, ?_⟩
  calc
    a + (u + v) = (a + u) + v := by ring
    _ = (b + u) + v := by rw [hu]
    _ = (b + v) + u := by ring
    _ = (c + v) + u := by rw [hv]
    _ = c + (u + v) := by ring

omit [PartialOrder S] in
theorem StableEquality.add {a b c d : S}
    (hab : StableEquality a b) (hcd : StableEquality c d) :
    StableEquality (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hcd
  refine ⟨u + v, ?_⟩
  calc
    a + c + (u + v) = (a + u) + (c + v) := by ring
    _ = (b + u) + (d + v) := by rw [hu, hv]
    _ = b + d + (u + v) := by ring

theorem stable_certificate_to_catalyst
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {m k : ℕ} {T s x y : S} (hxy : x ≤ y)
    (hstable : StableEquality ((m : S) + y + T * s) (x + (k : S) * s)) :
    ∃ D : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  obtain ⟨c, hc⟩ := hstable
  refine ⟨y + c, ?_⟩
  calc
    y + c + (m : S) + T * s = ((m : S) + y + T * s) + c := by ring
    _ = (x + (k : S) * s) + c := hc
    _ = x + ((k : S) * s + c) := by ring
    _ ≤ y + ((k : S) * s + c) := hadd _ _ _ hxy
    _ = y + c + (k : S) * s := by ring

omit [PartialOrder S] in
theorem additiveMap_natCast (F : S →+ ℕ) (hF : F 1 = 1) (n : ℕ) :
    F (n : S) = n := by
  induction n with
  | zero => simp only [Nat.cast_zero, F.map_zero]
  | succ n ih => rw [Nat.cast_succ, F.map_add, ih, hF]

/-- Additive flattening rank, not ordinary tensor rank, rules out `s = 0`. -/
theorem catalyst_nonzero (F : S →+ ℕ) (hF : F 1 = 1) (hmono : Monotone F)
    {D T s : S} {m k : ℕ} (hm : 0 < m)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) : s ≠ 0 := by
  intro hs
  subst s
  have h' := hmono h
  simp only [mul_zero, add_zero, F.map_add, additiveMap_natCast F hF] at h'
  omega

/-- Additive iteration retains one fixed `D`, while both gains scale with `n`. -/
theorem catalyst_additive_iteration
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {D T s : S} {m k : ℕ}
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    D + (n : S) * (m : S) + (n : S) * (T * s) ≤
      D + (n : S) * ((k : S) * s) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      D + ((n : S) + 1) * (m : S) + ((n : S) + 1) * (T * s) =
          (D + (m : S) + T * s) + ((n : S) * (m : S) + (n : S) * (T * s)) := by ring
      _ ≤ (D + (k : S) * s) + ((n : S) * (m : S) + (n : S) * (T * s)) :=
        hadd _ _ _ h
      _ = (D + (n : S) * (m : S) + (n : S) * (T * s)) + (k : S) * s := by ring
      _ ≤ (D + (n : S) * ((k : S) * s)) + (k : S) * s := hadd _ _ _ ih
      _ = D + ((n : S) + 1) * ((k : S) * s) := by ring

/-- Absorb the fixed catalyst using its rank bound and `1 ≤ s`. -/
theorem catalyst_absorbed_comparison
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    {D T s : S} {m k r : ℕ} (hD : D ≤ (r : S)) (hs : 1 ≤ s)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    (n : S) * T * s ≤ ((n * k + r : ℕ) : S) * s := by
  have hDs : D ≤ (r : S) * s :=
    hD.trans (by simpa only [mul_one] using hmul 1 s (r : S) hs)
  calc
    (n : S) * T * s = 0 + ((n : S) * (T * s)) := by ring
    _ ≤ (D + (n : S) * (m : S)) + ((n : S) * (T * s)) :=
      hadd _ _ _ (hzero _)
    _ ≤ D + (n : S) * ((k : S) * s) := catalyst_additive_iteration hadd h n
    _ ≤ (r : S) * s + (n : S) * ((k : S) * s) := hadd _ _ _ hDs
    _ = ((n * k + r : ℕ) : S) * s := by rw [Nat.cast_add, Nat.cast_mul]; ring

/-- Iteration of a catalytic multiplicative comparison does not cancel the tensor. -/
theorem catalytic_power_iteration
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    {a b s : S} (h : b * s ≤ a * s) (j : ℕ) :
    b ^ j * s ≤ a ^ j * s := by
  induction j with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ j ih =>
    calc
      b ^ (j + 1) * s = b ^ j * (b * s) := by ring
      _ ≤ b ^ j * (a * s) := hmul _ _ _ h
      _ = a * (b ^ j * s) := by ring
      _ ≤ a * (a ^ j * s) := hmul _ _ _ ih
      _ = a ^ (j + 1) * s := by ring

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 5: OAI.LinearAlgebra.TensorSpectrum.Additive.RankAnalysis -/
/-! Infimum lemmas for the exact rank exponent. The concrete definition in
`RankExponent` uses the actual rank of square complex matrix tensors. -/

namespace OAI.LinearAlgebra.TensorSpectrum

def rankExponentSet (R : ℕ → ℕ) : Set ℝ :=
  {q | ∃ d : ℕ, 2 ≤ d ∧ q = Real.log (R d : ℝ) / Real.log (d : ℝ)}

noncomputable def rankExponent (R : ℕ → ℕ) : ℝ := sInf (rankExponentSet R)

theorem rankExponentSet_nonempty (R : ℕ → ℕ) : (rankExponentSet R).Nonempty :=
  ⟨_, 2, le_rfl, rfl⟩

theorem two_le_logRank {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ≤ Real.log (R d : ℝ) / Real.log (d : ℝ) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hbound : (d : ℝ) ^ 2 ≤ R d := by exact_mod_cast hR d
  have hlog := Real.log_le_log (pow_pos hd0 2) hbound
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hd1)).mpr (by simpa using hlog)

theorem rankExponentSet_bddBelow {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d) :
    BddBelow (rankExponentSet R) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact two_le_logRank hR hd

theorem two_le_rankExponent {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d) :
    2 ≤ rankExponent R := by
  apply le_csInf (rankExponentSet_nonempty R)
  rintro _ ⟨d, hd, rfl⟩
  exact two_le_logRank hR hd

theorem rankExponent_le_logRank {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    {d : ℕ} (hd : 2 ≤ d) :
    rankExponent R ≤ Real.log (R d : ℝ) / Real.log (d : ℝ) :=
  csInf_le (rankExponentSet_bddBelow hR) ⟨d, hd, rfl⟩

theorem rankExponent_le_three {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    (hupper : ∀ d, R d ≤ d ^ 3) : rankExponent R ≤ 3 := by
  have hlow : (0 : ℝ) < R 2 := by
    have h := hR 2
    exact_mod_cast (show 0 < R 2 by omega)
  have hbound : (R 2 : ℝ) ≤ (2 : ℝ) ^ 3 := by exact_mod_cast hupper 2
  have hlog := Real.log_le_log hlow hbound
  rw [Real.log_pow] at hlog
  have hquot : Real.log (R 2 : ℝ) / Real.log 2 ≤ (3 : ℝ) :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (by simpa using hlog)
  exact (rankExponent_le_logRank hR (d := 2) le_rfl).trans hquot

/-- The infimum gives a lower bound for every individual exact rank. -/
theorem rpow_rankExponent_le_rank {R : ℕ → ℕ} (hR : ∀ d, d ^ 2 ≤ R d)
    {d : ℕ} (hd : 2 ≤ d) :
    (d : ℝ) ^ rankExponent R ≤ R d := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := lt_trans zero_lt_one hd1
  have hbound : (d : ℝ) ^ 2 ≤ R d := by exact_mod_cast hR d
  have hRpos : (0 : ℝ) < R d := (pow_pos hd0 2).trans_le hbound
  apply (Real.rpow_le_iff_le_log hd0 hRpos).mpr
  exact (le_div_iff₀ (Real.log_pos hd1)).mp (rankExponent_le_logRank hR hd)

/-- Positive slack supplies a finite block; the infimum need not be attained. -/
theorem exists_rank_lt_rpow {R : ℕ → ℕ} (_hR : ∀ d, d ^ 2 ≤ R d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℕ, 2 ≤ u ∧ (R u : ℝ) < (u : ℝ) ^ (rankExponent R + δ) := by
  obtain ⟨q, hq, hlt⟩ := exists_lt_of_csInf_lt (rankExponentSet_nonempty R)
    (show sInf (rankExponentSet R) < rankExponent R + δ by
      change rankExponent R < rankExponent R + δ
      linarith)
  obtain ⟨u, hu, rfl⟩ := hq
  have hu1 : (1 : ℝ) < u := by exact_mod_cast (show 1 < u by omega)
  have hu0 : (0 : ℝ) < u := lt_trans zero_lt_one hu1
  refine ⟨u, hu, Real.lt_rpow_of_log_lt hu0 ?_⟩
  exact (div_lt_iff₀ (Real.log_pos hu1)).mp hlt

end OAI.LinearAlgebra.TensorSpectrum


