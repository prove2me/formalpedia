-- Prove2me | Definitions.hex_11.hex_e2.Def_DVLabels
-- name    : DVLabels
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T03:09:10.759878+00:00
-- url     : https://prove2.me/theorems/11e23fd9-8652-5280-9ff5-dbd90bf82123
-- title:
--   Pauli labels and rational codes for square channels
-- statement:
--   A noiseless label specifies a Pauli displacement. Averaging over all labels makes the output maximally mixed while preserving a minimizing orbit. The table transformations implement this extension and compute its rational Choi entries.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.Pauli, Delayed.Proof.PauliTable, Delayed.Proof.CovariantTable, Delayed.Proof.FlatErasure.

import Definitions.hex_0c.hex_38.Def_DVDilation
import Definitions.hex_9d.hex_c8.Def_DVExtension

section

/- Delayed.Proof.Pauli -/
/-!
# Pauli error bases in the computational basis

On one qubit the label `(x,z)` acts by `X^x Z^z`. Tensoring and splitting
off the last binary digit gives the same ordering on basis vectors and
on both components of the label. The empty string acts as the identity.
-/

noncomputable section
namespace Delayed.Proof

open Nonadditivity Nonadditivity.Entropy Nonadditivity.NonadditiveEntropy
open scoped Matrix

private def bitMatrix (a : Bool × Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j =>
    if i = Bool.xor a.1 j then (if a.2 && j then -1 else 1) else 0

private theorem bit_unitary (a : Bool × Bool) :
    bitMatrix a ∈ unitary (Matrix Bool Bool ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  ext i j : 1
  obtain ⟨x, z⟩ := a
  cases x <;> cases z <;> cases i <;> cases j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, bitMatrix, Bool.xor]

private def bitBasis : ErrorBasis Bool (Bool × Bool) where
  U a := ⟨bitMatrix a, bit_unitary a⟩
  index := Equiv.refl _
  orth := by
    rintro ⟨x, z⟩ ⟨u, v⟩
    cases x <;> cases z <;> cases u <;> cases v <;>
      simp [Matrix.trace, Matrix.mul_apply, bitMatrix, Bool.xor, one_add_one_eq_two]

private theorem bit_integer (a : Bool × Bool) (i j : Bool) :
    ∃ n : ℤ, bitMatrix a i j = (n : ℂ) := by
  rw [bitMatrix, Matrix.of_apply]
  split_ifs
  · exact ⟨-1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private def emptyBasis : ErrorBasis (Fin 1) (Fin 1 × Fin 1) where
  U _ := 1
  index := Equiv.refl _
  orth a b := by simp [Subsingleton.elim a b]

/-- Transport an error basis by the same permutation on rows and columns. -/
private def transportBasis {d e G : Type} [Fintype d] [DecidableEq d]
    [Fintype e] [DecidableEq e] [DecidableEq G] (s : e ≃ d) (B : ErrorBasis d G) :
    ErrorBasis e (e × e) :=
  let f := (s.prodCongr s).trans B.index
  { U := fun a => ⟨(B.U (f a) : Matrix d d ℂ).submatrix s s, by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self, Matrix.submatrix_one_equiv]⟩
    index := Equiv.refl _
    orth := by
      intro a b
      have tr (M : Matrix d d ℂ) : (M.submatrix s s).trace = M.trace :=
        s.sum_comp fun i => M i i
      change (((B.U (f a) : Matrix d d ℂ).submatrix s s)ᴴ *
        (B.U (f b) : Matrix d d ℂ).submatrix s s).trace = _
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, tr, B.orth,
        Fintype.card_congr s]
      simp only [Equiv.apply_eq_iff_eq] }

private def splitBit (q : ℕ) : Fin (2 ^ (q + 1)) ≃ Fin (2 ^ q) × Bool :=
  (finCongr (pow_succ 2 q)).trans
    (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv))

/-- The Pauli strings on `q` qubits, indexed by their shift and phase words. -/
def pauliBasis : (q : ℕ) → ErrorBasis (Fin (2 ^ q)) (Fin (2 ^ q) × Fin (2 ^ q))
  | 0 => emptyBasis
  | q + 1 => transportBasis (splitBit q) ((pauliBasis q).tensor bitBasis)

/-- Every entry is an integer, in the same basis used to index the states. -/
theorem pauliBasis_integer (q : ℕ) (z : Fin (2 ^ q) × Fin (2 ^ q)) (i j : Fin (2 ^ q)) :
    ∃ n : ℤ, ((pauliBasis q).U z : Matrix _ _ ℂ) i j = (n : ℂ) := by
  induction q with
  | zero =>
    refine ⟨1, ?_⟩
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) i j = _
    rw [Matrix.one_apply, if_pos (@Subsingleton.elim (Fin 1) _ i j), Int.cast_one]
  | succ q ih =>
    let s := splitBit q
    let a := ((pauliBasis q).tensor bitBasis).index (s z.1, s z.2)
    obtain ⟨m, hm⟩ := ih a.1 (s i).1 (s j).1
    obtain ⟨n, hn⟩ := bit_integer a.2 (s i).2 (s j).2
    refine ⟨m * n, ?_⟩
    change ((pauliBasis q).U a.1 : Matrix _ _ ℂ) (s i).1 (s j).1 *
      bitMatrix a.2 (s i).2 (s j).2 = _
    rw [hm, hn, Int.cast_mul]

/-- The uniform average over the `(2^q)^2` Pauli labels depolarizes every state. -/
theorem pauli_orbit_average (q : ℕ) (ρ : DensityMatrix (Fin (2 ^ q))) :
    DensityMatrix.mixture
      (fun _ : Fin (2 ^ q) × Fin (2 ^ q) =>
        1 / (Fintype.card (Fin (2 ^ q) × Fin (2 ^ q)) : ℝ))
      (fun _ => by positivity) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (fun z => ρ.unitaryConjugate ((pauliBasis q).U z)) =
        maximallyMixed (Fin (2 ^ q)) :=
  (pauliBasis q).orbit_average ρ

end Delayed.Proof

end
end

section

/- Delayed.Proof.PauliTable -/
/-!
# Computing Pauli entries

One step reads the low bit of both labels and both matrix indices, then
divides each word by two. The low-bit factor is the entry of the one-qubit
shift followed in matrix multiplication order by the phase.
-/

namespace Delayed.Proof

private def lowBit (n : ℕ) : Bool :=
  finTwoEquiv ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private def pauliDigit (t : (Bool × Bool) × Bool × Bool) : QEntry :=
  if t.2.1 = Bool.xor t.1.1 t.2.2 then
    if t.1.2 && t.2.2 then entryRat (0, 1, 0) else entryOne
  else entryZero

private abbrev PauliState := QEntry × (ℕ × ℕ) × ℕ × ℕ

private def pauliStep (s : PauliState) : PauliState :=
  let (r, (z, w), a, b) := s
  (entryTimes (pauliDigit ((lowBit z, lowBit w), lowBit a, lowBit b)) r,
    (z / 2, w / 2), a / 2, b / 2)

def pauliEntry (x z w a b : ℕ) : QEntry :=
  (pauliStep^[x] (entryOne, (z, w), a, b)).1

section
open Primrec

private theorem lowBit_rec : Primrec lowBit := by
  have h : Primrec (fun n : ℕ => (⟨n % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) :=
    fin_val_iff.mp (nat_mod.comp .id (const 2))
  exact (dom_finite finTwoEquiv).comp h

private theorem pauliStep_rec : Primrec pauliStep := by
  have z : Primrec (fun s : PauliState => s.2.1.1) := fst.comp (fst.comp snd)
  have w : Primrec (fun s : PauliState => s.2.1.2) := snd.comp (fst.comp snd)
  have a : Primrec (fun s : PauliState => s.2.2.1) := fst.comp (snd.comp snd)
  have b : Primrec (fun s : PauliState => s.2.2.2) := snd.comp (snd.comp snd)
  have bit := (dom_finite pauliDigit).comp
    (((lowBit_rec.comp z).pair (lowBit_rec.comp w)).pair
      ((lowBit_rec.comp a).pair (lowBit_rec.comp b)))
  exact (entryTimes_rec.comp bit fst).pair
    (((nat_div.comp z (const 2)).pair (nat_div.comp w (const 2))).pair
      ((nat_div.comp a (const 2)).pair (nat_div.comp b (const 2))))

theorem pauliEntry_rec {α : Type} [Primcodable α] {x z w a b : α → ℕ}
    (hx : Primrec x) (hz : Primrec z) (hw : Primrec w) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun t => pauliEntry (x t) (z t) (w t) (a t) (b t) :=
  fst.comp (nat_iterate (h := fun _ => pauliStep) hx
    ((const entryOne).pair ((hz.pair hw).pair (ha.pair hb))) (pauliStep_rec.comp snd).to₂)

end

private theorem pauliDigit_val (t : (Bool × Bool) × Bool × Bool) :
    entryVal (pauliDigit t) =
      if t.2.1 = Bool.xor t.1.1 t.2.2 then
        (if t.1.2 && t.2.2 then -1 else 1) else 0 := by
  unfold pauliDigit
  split_ifs
  · simp [entryVal_rat, Noncomputability.Fraction.rat]
  · exact entryVal_one
  · exact entryVal_zero

private theorem pauli_index (x : ℕ) (z w : Fin (2 ^ x)) :
    (pauliBasis x).index (z, w) = (z, w) := by
  cases x <;> rfl

private theorem pauli_accumulator (x : ℕ) (z w a b : Fin (2 ^ x)) (r : QEntry) :
    entryVal (pauliStep^[x] (r, (z.val, w.val), a.val, b.val)).1 =
      ((pauliBasis x).U (z, w) : Matrix _ _ ℂ) a b * entryVal r := by
  induction x generalizing r with
  | zero =>
    change entryVal r = (1 : Matrix (Fin 1) (Fin 1) ℂ) a b * entryVal r
    rw [Matrix.one_apply, if_pos (@Subsingleton.elim (Fin 1) _ a b), one_mul]
  | succ x ih =>
    let s : Fin (2 ^ (x + 1)) ≃ Fin (2 ^ x) × Bool :=
      (finCongr (pow_succ 2 x)).trans
        (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr finTwoEquiv))
    let t := (((s z).2, (s w).2), (s a).2, (s b).2)
    rw [Function.iterate_succ_apply]
    change entryVal (pauliStep^[x] (entryTimes (pauliDigit t) r,
        ((s z).1.val, (s w).1.val), (s a).1.val, (s b).1.val)).1 =
      ((pauliBasis x).U ((pauliBasis x).index ((s z).1, (s w).1)) : Matrix _ _ ℂ)
          (s a).1 (s b).1 *
        (if t.2.1 = Bool.xor t.1.1 t.2.2 then
          (if t.1.2 && t.2.2 then -1 else 1) else 0) * entryVal r
    rw [ih, entryVal_times, pauliDigit_val, pauli_index, mul_assoc]

theorem pauliEntry_val (x : ℕ) (z w a b : Fin (2 ^ x)) :
    entryVal (pauliEntry x z.val w.val a.val b.val) =
      ((pauliBasis x).U (z, w) : Matrix _ _ ℂ) a b := by
  unfold pauliEntry
  rw [pauli_accumulator, entryVal_one, mul_one]

end Delayed.Proof

end

section

/- Delayed.Proof.CovariantTable -/
/-!
# Rational Choi entries of the Pauli extension

A label mismatch gives zero. For a common label, conjugate the data
output by the Pauli matrix indexed by the two parts of that label.
-/

open Primrec Nonadditivity.Channels Nonadditivity.Channels.KrausChannel

namespace Delayed.Proof

def conjugateEntry (x z w i j a b : ℕ) (c : QTable) : QEntry :=
  entrySum (2 ^ x) fun l =>
    entryTimes (entrySum (2 ^ x) fun k =>
      entryTimes (pauliEntry x z w a k) (tableGet c i j k l))
      (entryStar (pauliEntry x z w b l))

def covariantTable (x d : ℕ) (c : QTable) : QTable :=
  tablePack ((2 ^ x * 2 ^ x) * d) (2 ^ x) fun i j a b =>
    if i / d = j / d then
      conjugateEntry x (i / d / 2 ^ x) (i / d % 2 ^ x) (i % d) (j % d) a b c
    else entryZero

variable {α : Type} [Primcodable α]

theorem qubitDim_rec {x : α → ℕ} (hx : Primrec x) : Primrec fun z => 2 ^ (x z) := by
  have power : Primrec₂ (fun d n : ℕ => d ^ n) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact power.comp (const 2) hx

theorem conjugateEntry_rec {x z w i j a b : α → ℕ} {c : α → QTable}
    (hx : Primrec x) (hz : Primrec z) (hw : Primrec w) (hi : Primrec i) (hj : Primrec j)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun u => conjugateEntry (x u) (z u) (w u) (i u) (j u) (a u) (b u) (c u) := by
  unfold conjugateEntry
  refine entrySum_rec (qubitDim_rec hx) (Primrec₂.mk ?_)
  refine entryTimes_rec.comp ?_ (entryStar_rec.comp (pauliEntry_rec (hx.comp fst)
    (hz.comp fst) (hw.comp fst) (hb.comp fst) snd))
  refine entrySum_rec ((qubitDim_rec hx).comp fst) (Primrec₂.mk ?_)
  have hu : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := fst.comp fst
  exact entryTimes_rec.comp
    (pauliEntry_rec (hx.comp hu) (hz.comp hu) (hw.comp hu) (ha.comp hu) snd)
    (tableGet_rec (hc.comp hu) (hi.comp hu) (hj.comp hu) snd (snd.comp fst))

theorem covariantTable_rec {x d : α → ℕ} {c : α → QTable}
    (hx : Primrec x) (hd : Primrec d) (hc : Primrec c) :
    Primrec fun u => covariantTable (x u) (d u) (c u) := by
  have he := qubitDim_rec hx
  unfold covariantTable
  refine tablePack_rec (nat_mul.comp (nat_mul.comp he he) hd) he ?_
  let P := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have hu : Primrec (fun p : P => p.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun p : P => p.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have hj : Primrec (fun p : P => p.1.1.2) := snd.comp (fst.comp fst)
  have hzi := nat_div.comp hi (hd.comp hu)
  exact Primrec.ite (Primrec.eq.comp hzi (nat_div.comp hj (hd.comp hu)))
    (conjugateEntry_rec (hx.comp hu) (nat_div.comp hzi (he.comp hu))
      (nat_mod.comp hzi (he.comp hu)) (nat_mod.comp hi (hd.comp hu))
      (nat_mod.comp hj (hd.comp hu)) (snd.comp fst) snd (hc.comp hu)) (const entryZero)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {d x : ℕ}
  {T : KrausChannel ι (Fin (2 ^ x)) κ} {I : ι ≃ Fin d} {c : QTable}

theorem conjugateEntry_val (h : BasisTable T I (Equiv.refl _) c)
    (z w : Fin (2 ^ x)) (i j : ι) (a b : Fin (2 ^ x)) :
    entryVal (conjugateEntry x z.val w.val (I i).val (I j).val a.val b.val c) =
      (T.outputUnitary ((pauliBasis x).U (z, w))).map (Matrix.single i j 1) a b := by
  rw [outputUnitary_map]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h i j, Equiv.refl_apply,
    conjugateEntry, entryVal_sum, entryVal_times, entryVal_star, pauliEntry_val]

theorem BasisTable.covariant (h : BasisTable T I (Equiv.refl _) c) :
    BasisTable (T.covariantExtension (pauliBasis x).U)
      (prodNumber (prodNumber (Equiv.refl _) (Equiv.refl _)) I) (Equiv.refl _)
      (covariantTable x d c) := by
  rintro ⟨z, i⟩ ⟨w, j⟩ a b
  let E := prodNumber (Equiv.refl (Fin (2 ^ x))) (Equiv.refl (Fin (2 ^ x)))
  have he : (E z).val = (E w).val ↔ z = w := Fin.ext_iff.symm.trans E.apply_eq_iff_eq
  rw [covariantExtension, controlled_single, covariantTable, tableGet_pack]
  simp only [prodNumber_div, prodNumber_mod, Equiv.refl_apply]
  unfold E at he
  simp only [he]
  split
  · exact (conjugateEntry_val h z.1 z.2 i j a b).symm
  · exact entryVal_zero.symm

end Delayed.Proof

end

section

/- Delayed.Proof.FlatErasure -/
/-!
# Erasure on a second application

The first use produces an independent uniform control register. On the
second use the selected unitaries therefore average the data output over
the entire error basis.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {ζ ι κ : Type} [Fintype ζ] [DecidableEq ζ] [Nonempty ζ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Each diagonal block of an independent uniform register has the same weight. -/
theorem selector_flat_block (z : ζ) (X : Matrix ι ι ℂ) :
    selector z * ((maximallyMixed ζ).matrix ⊗ₖ X) * (selector z)ᴴ =
      ((1 / (Fintype.card ζ : ℝ) : ℝ) : ℂ) • X := by
  have h : ((1 : Matrix ζ ζ ℂ) ⊗ₖ X) * (selector z)ᴴ = (selector z)ᴴ * X := by
    ext ⟨w, i⟩ j : 1
    by_cases hw : w = z <;>
      simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, hw]
  simp only [maximallyMixed, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, selector_mul_adjoint, if_pos rfl, Matrix.one_mul]

/-- Uniform independent labels implement the error-basis average on the data. -/
theorem covariantExtension_flat_output {ο : Type} [Fintype ο] [DecidableEq ο] [Nonempty ο]
    (T : KrausChannel ι ο κ) (B : NonadditiveEntropy.ErrorBasis ο ζ) (σ : DensityMatrix ι) :
    (T.covariantExtension B.U).output ((maximallyMixed ζ).tensor σ) = maximallyMixed ο := by
  apply DensityMatrix.ext
  simp only [KrausChannel.output_matrix, KrausChannel.covariantExtension,
    KrausChannel.controlled_map, DensityMatrix.tensor_matrix, selector_flat_block,
    KrausChannel.map_smul, KrausChannel.outputUnitary_map]
  exact congrArg DensityMatrix.matrix (B.orbit_average (T.output σ))

variable [Nonempty ι]

/-- The extended channel erases every input after two sequential applications. -/
theorem flat_erasure (T : KrausChannel ι ι κ) (B : NonadditiveEntropy.ErrorBasis ι ζ)
    (ρ : DensityMatrix (ζ × ι)) :
    let S := prependFlat ζ (T.covariantExtension B.U)
    S.output (S.output ρ) = maximallyMixed _ := by
  dsimp only
  simp only [prependFlat_output, covariantExtension_flat_output, maximallyMixed_tensor_eq]

end Delayed.Proof

end

section

/- Delayed.Proof.FlatData -/
/-!
# Controlling only the data register

The input consists of a label, an environment and data. The last two
factors together support the given mixed-unitary channel. Controlling
the data alone keeps the size of the label independent of the environment.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
open Nonadditivity.Channels.KrausChannel Nonadditivity.NonadditiveEntropy
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {ζ F D κ : Type} [Fintype ζ] [DecidableEq ζ]
  [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype D] [DecidableEq D] [Fintype κ]

private theorem idle_register (U : unitary (Matrix D D ℂ)) (X : Matrix D D ℂ) :
    let V := (tensorUnitary (1 : unitary (Matrix F F ℂ)) U : Matrix (F × D) (F × D) ℂ)
    V * ((maximallyMixed F).matrix ⊗ₖ X) * Vᴴ =
      (maximallyMixed F).matrix ⊗ₖ ((U : Matrix D D ℂ) * X * (U : Matrix D D ℂ)ᴴ) := by
  change ((1 : Matrix F F ℂ) ⊗ₖ (U : Matrix D D ℂ)) * _ *
    ((1 : Matrix F F ℂ) ⊗ₖ (U : Matrix D D ℂ))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

theorem covariant_flat_map (T : KrausChannel (F × D) D κ) (U : ζ → unitary (Matrix D D ℂ)) :
    let V := fun z => tensorUnitary (1 : unitary (Matrix F F ℂ)) (U z)
    (prependFlat F (T.covariantExtension U)).map =
      ((prependFlat F T).covariantExtension V).map := by
  dsimp only
  funext X
  simp only [prependFlat_map, covariantExtension, controlled_map, outputUnitary_map, idle_register]
  ext ⟨a, i⟩ ⟨b, k⟩ : 1
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

variable [Nonempty ζ]

theorem mixedUnitary_data_labels {T : KrausChannel (F × D) D κ}
    (h : mixedUnitary (prependFlat F T)) (U : ζ → unitary (Matrix D D ℂ)) :
    mixedUnitary (prependFlat ζ (prependFlat F (T.covariantExtension U))) := by
  obtain ⟨m, p, hp, hs, W, hW⟩ := mixedUnitary_flat_extension h
    (fun z => tensorUnitary (1 : unitary (Matrix F F ℂ)) (U z))
  refine ⟨m, p, hp, hs, W, ?_⟩
  rw [← hW]
  funext X
  rw [prependFlat_map, prependFlat_map ζ, covariant_flat_map]

theorem data_labels_erasure [Nonempty D] (T : KrausChannel (F × D) D κ) (B : ErrorBasis D ζ)
    (ρ : DensityMatrix (ζ × F × D)) :
    let S := prependFlat ζ (prependFlat F (T.covariantExtension B.U))
    S.output (S.output ρ) = maximallyMixed _ := by
  dsimp only
  simp only [prependFlat_output, covariantExtension_flat_output, maximallyMixed_tensor_eq]

omit [Nonempty ζ] in
theorem data_labels_card (B : ErrorBasis D ζ) (F : Type) [Fintype F] :
    Fintype.card (ζ × F × D) = Fintype.card D ^ 3 * Fintype.card F := by
  rw [Fintype.card_prod, Fintype.card_prod, ← Fintype.card_congr B.index, Fintype.card_prod]
  ring

end Delayed.Proof

end

section

/- Delayed.Proof.OrbitPower -/
/-!
# The Holevo bound attained by a complete orbit

At each length the orbit of every data output occurs in the output set
of the controlled channel. Its average is uniform and all its entropies
are equal. Taking a minimum or assuming an optimizer is unnecessary.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.StateEnsembles
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo Nonadditivity.NonadditiveEntropy

namespace Delayed.Proof

variable {ι ο κ ζ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype ζ] [DecidableEq ζ] [Nonempty ο] [Nonempty ζ]

noncomputable def powerBasis (B : ErrorBasis ο ζ) : (j : ℕ) →
    ErrorBasis (PositiveTensorIndex ο j) (PositiveTensorIndex ζ j)
  | 0 => B
  | j + 1 => (powerBasis B j).tensor B

omit [Fintype ζ] [Nonempty ο] [Nonempty ζ] in
theorem branch_power_basis (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    (z : PositiveTensorIndex ζ j) :
    branchPower (fun a => T.outputUnitary (B.U a)) j z =
      (positiveTensorPower T j).outputUnitary ((powerBasis B j).U z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [branchPower, ih z.1, positiveTensorPower]
    apply KrausChannel.ext
    exact funext fun _ => Matrix.mul_kronecker_mul _ _ _ _

omit [Nonempty ο] [Nonempty ζ] in
theorem orbit_output_mem (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) (z : PositiveTensorIndex ζ j) :
    ((positiveTensorPower T j).output ρ).unitaryConjugate ((powerBasis B j).U z) ∈
      (positiveTensorPower (T.covariantExtension B.U) j).outputs := by
  let F := fun a => T.outputUnitary (B.U a)
  have he := outputs_input_reindex (positiveTensorPower (controlled F) j)
    (zipSplit ζ ι j) (zipSplit ζ κ j)
  rw [control_power_split] at he
  change _ ∈ (positiveTensorPower (controlled F) j).outputs
  rw [← he]
  refine ⟨labelledState z ρ, ?_⟩
  rw [controlled_output_labelled, show branchPower F j z = _ from branch_power_basis T B j z,
    outputUnitary_output]

theorem holevo_ge_of_orbit (S : KrausChannel ι ο κ) (B : ErrorBasis ο ζ)
    (σ : DensityMatrix ο)
    (h : ∀ z, σ.unitaryConjugate (B.U z) ∈ S.outputs) :
    Real.log (Fintype.card ο) - σ.vonNeumann ≤ S.holevo := by
  let w (_ : ζ) := 1 / (Fintype.card ζ : ℝ)
  have hw : ∀ z, 0 ≤ w z := fun _ => by dsimp [w]; positivity
  have hs : ∑ z, w z = 1 := by simp [w, Fintype.card_ne_zero]
  let s z := σ.unitaryConjugate (B.U z)
  have hav : DensityMatrix.mixture w hw hs s = maximallyMixed ο := B.orbit_average σ
  have ent : ∑ z, w z * (s z).vonNeumann = σ.vonNeumann := by
    simp only [s, DensityMatrix.unitaryConjugate_entropy, ← Finset.sum_mul, hs, one_mul]
  have info := Ensemble.ofFinite_information w hw hs s h
  rw [hav, maximallyMixed_entropy, ent] at info
  exact info.symm.le.trans (le_csSup (information_bddAbove S.outputs)
    ⟨Ensemble.ofFinite w hw hs s h, rfl⟩)

theorem log_dimension_power (ο : Type) [Fintype ο] (j : ℕ) :
    Scalar.log2 (Fintype.card (PositiveTensorIndex ο j)) =
      ((j + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card ο) := by
  rw [positiveTensorIndex_card, Nat.cast_pow, Scalar.log2, Real.log_pow, mul_div_assoc]
  rfl

theorem orbit_holevo_lower (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    ((j + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card ο) -
      renyiBits 1 ((positiveTensorPower T j).output ρ) ≤
        (positiveTensorPower (T.covariantExtension B.U) j).holevoBits := by
  rw [← log_dimension_power, renyiBits_one, Scalar.log2, ← sub_div, holevoBits]
  exact div_le_div_of_nonneg_right (holevo_ge_of_orbit _ (powerBasis B j) _
    (orbit_output_mem T B j ρ)) Scalar.log_two_pos.le

theorem orbit_holevo_iff [Nonempty ι] (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ)
    (j : ℕ) (s : ℝ) :
    (positiveTensorPower (T.covariantExtension B.U) j).holevoBits ≤
      ((j + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card ο) - s ↔
    ∀ ρ, s ≤ renyiBits 1 ((positiveTensorPower T j).output ρ) := by
  constructor
  · intro h ρ
    exact (sub_le_sub_iff_left _).mp ((orbit_holevo_lower T B j ρ).trans h)
  · intro h
    have h' := (unitary_labels_bound_iff T B.U j 1 s).mpr h
    have bound := (positiveTensorPower (T.covariantExtension B.U) j).holevo_le_of_output_entropy
      (s := s * Real.log 2) (fun ρ => (le_div_iff₀ Scalar.log_two_pos).mp
        (by rw [← renyiBits_one]; exact h' ρ))
    rw [← log_dimension_power, Scalar.log2, holevoBits]
    simpa only [sub_div, mul_div_cancel_right₀ _ Scalar.log_two_pos.ne'] using!
      div_le_div_of_nonneg_right bound Scalar.log_two_pos.le

end Delayed.Proof

end

section

/- Delayed.Proof.FlatRates -/
/-!
# Entropy and rate at a fixed block length

The input and output spaces of the data channel need not agree. The
register added to the output may include the environment as well as
the label. This separates the information argument from the choice of
a square implementation.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
open Nonadditivity.RegularizedHolevo Nonadditivity.NonadditiveEntropy
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ ζ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype ζ] [DecidableEq ζ] [Nonempty ο] [Nonempty ζ]
variable (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]

omit [Nonempty ο] in
/-- The same labelled input works simultaneously at every order. -/
theorem flat_attain (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    ∃ τ, ∀ α : ℝ≥0,
      renyiBits α ((positiveTensorPower (prependFlat L (T.covariantExtension B.U)) j).output τ) =
        ((j + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card L) +
          renyiBits α ((positiveTensorPower T j).output ρ) := by
  obtain ⟨z⟩ := positiveTensorIndexNonempty ζ j
  obtain ⟨τ, hτ⟩ := orbit_output_mem T B j ρ z
  refine ⟨τ, fun α => ?_⟩
  rw [renyi_prependFlat_power, hτ, renyiBits_unitary]

omit [Nonempty ο] in
theorem flat_strict (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ) {α : ℝ≥0} {t g : ℝ}
    (h : ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) < ((j + 1 : ℕ) : ℝ) * (t - g)) :
    ∃ τ, renyiBits α ((positiveTensorPower (prependFlat L (T.covariantExtension B.U)) j).output τ)
      < ((j + 1 : ℕ) : ℝ) * (Scalar.log2 (Fintype.card L) + t - g) := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨τ, hτ⟩ := flat_attain L T B j ρ
  refine ⟨τ, ?_⟩
  rw [hτ, add_sub_assoc, mul_add]
  exact add_lt_add_right hρ _

variable [Nonempty ι]

omit [Nonempty ο] in
theorem flat_least (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    {α : ℝ≥0} {t : ℝ} (h : IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
      (((j + 1 : ℕ) : ℝ) * t)) :
    IsLeast (renyiBits α '' (positiveTensorPower
      (prependFlat L (T.covariantExtension B.U)) j).outputs)
      (((j + 1 : ℕ) : ℝ) * (Scalar.log2 (Fintype.card L) + t)) := by
  rw [mul_add]
  constructor
  · obtain ⟨_, ⟨ρ, rfl⟩, hρ⟩ := h.1
    obtain ⟨τ, hτ⟩ := flat_attain L T B j ρ
    exact ⟨_, ⟨τ, rfl⟩, (hτ α).trans (congrArg (_ + ·) hρ)⟩
  · rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    rw [renyi_prependFlat_power]
    refine add_le_add le_rfl ?_
    exact (unitary_labels_bound_iff T B.U j α _).mpr
      (fun σ => h.2 ⟨_, ⟨σ, rfl⟩, rfl⟩) ρ

theorem normalized_prependFlat (T : KrausChannel ι ο κ) (j : ℕ) :
    normalizedPowerHolevo (prependFlat L T) j = normalizedPowerHolevo T j := by
  rw [normalizedPowerHolevo, normalizedPowerHolevo, flat_holevo]

theorem flat_rate (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ) {t : ℝ}
    (h : IsLeast (renyiBits 1 '' (positiveTensorPower T j).outputs) (((j + 1 : ℕ) : ℝ) * t)) :
    normalizedPowerHolevo (prependFlat L (T.covariantExtension B.U)) j =
      Scalar.log2 (Fintype.card ο) - t := by
  rw [normalizedPowerHolevo, flat_holevo, div_eq_iff (by positivity),
    mul_comm (_ - t), mul_sub]
  refine le_antisymm ((orbit_holevo_iff T B j _).mpr ?_) ?_
  · exact fun σ => h.2 ⟨_, ⟨σ, rfl⟩, rfl⟩
  · obtain ⟨_, ⟨ρ, rfl⟩, hρ⟩ := h.1
    rw [← hρ]
    exact orbit_holevo_lower T B j ρ

theorem flat_rate_gt (T : KrausChannel ι ο κ) (B : ErrorBasis ο ζ) (j : ℕ)
    {t g : ℝ} (h : ∃ ρ, renyiBits 1 ((positiveTensorPower T j).output ρ) <
      ((j + 1 : ℕ) : ℝ) * (t - g)) :
    Scalar.log2 (Fintype.card ο) - t + g <
      normalizedPowerHolevo (prependFlat L (T.covariantExtension B.U)) j := by
  obtain ⟨ρ, hρ⟩ := h
  rw [normalizedPowerHolevo, flat_holevo, lt_div_iff₀ (by positivity),
    show Scalar.log2 (Fintype.card ο) - t + g = Scalar.log2 (Fintype.card ο) - (t - g) by ring,
    mul_comm (_ - (t - g)), mul_sub]
  exact lt_of_lt_of_le (sub_lt_sub_left hρ _) (orbit_holevo_lower T B j ρ)

end Delayed.Proof

end

section

/- Delayed.Proof.RelabelChoi -/
/-!
# Choi entries after relabeling

Relabeling the basis permutes the four Choi indices. Relabeling the Kraus
family leaves the map unchanged.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel

namespace Delayed.Proof

variable {ι μ κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype κ] [Fintype η]

theorem relabel_choi_entry (T : KrausChannel ι ι κ) (e : ι ≃ μ) (f : κ ≃ η)
    (i j a b : μ) :
    ((T.reindex e e).reindexKraus f).map (Matrix.single i j 1) a b =
      T.map (Matrix.single (e.symm i) (e.symm j) 1) (e.symm a) (e.symm b) := by
  have hu : Matrix.reindex e e (Matrix.single (e.symm i) (e.symm j) (1 : ℂ)) =
      Matrix.single i j 1 := by
    simp [Matrix.reindex_apply]
  rw [reindexKraus_map, ← hu]
  exact congrArg (fun A : Matrix μ μ ℂ => A a b) (T.reindex_map e e _)

theorem mixedUnitary_relabel {T : KrausChannel ι ι κ} (h : mixedUnitary T)
    (e : ι ≃ μ) (f : κ ≃ η) : mixedUnitary ((T.reindex e e).reindexKraus f) := by
  obtain ⟨n, w, hw, hs, U, hU⟩ := mixedUnitary_reindex h e
  refine ⟨n, w, hw, hs, U, ?_⟩
  funext X
  rw [reindexKraus_map, hU]

end Delayed.Proof

end

section

/- Delayed.Proof.SquareTransfer -/
/-!
# Attained and strict bounds on qubit registers

The data and environment sizes may be chosen in advance. This allows
two unrelated rectangular channels to be put on the same qubit space.
The codes here are pointwise rational codes.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

theorem log_qubits (n : ℕ) : Scalar.log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  rw [Scalar.log2, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ Scalar.log_two_pos.ne']

end Delayed.Proof

end

section

/- Delayed.Proof.LabelTable -/
/-!
# Uniform Choi tables for the square Pauli extension

The input and output registers are numbered in label, environment, data
order. Renumbering the Kraus family does not change the table. Each of
the uniform registers contributes its qubit count to the output entropy.
-/

open Primrec Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
open Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

def labelTable (x y : ℕ) (c : QTable) : QTable :=
  let D := 2 ^ x
  let F := 2 ^ y
  let Z := D * D
  let n := Z * (F * D)
  flatTable n (F * D) Z (flatTable n D F (covariantTable x (F * D) c))

theorem labelTable_rec {α : Type} [Primcodable α] {x y : α → ℕ} {c : α → QTable}
    (hx : Primrec x) (hy : Primrec y) (hc : Primrec c) :
    Primrec fun a => labelTable (x a) (y a) (c a) := by
  have hD := qubitDim_rec hx
  have hF := qubitDim_rec hy
  have hZ := nat_mul.comp hD hD
  have hFD := nat_mul.comp hF hD
  have hn := nat_mul.comp hZ hFD
  exact flatTable_rec hn hFD hZ (flatTable_rec hn hD hF (covariantTable_rec hx hFD hc))

def labelNumber (x y : ℕ) :
    (Fin (2 ^ x) × Fin (2 ^ x)) × Fin (2 ^ y) × Fin (2 ^ x) ≃ Fin (2 ^ (3*x+y)) :=
  (prodNumber finProdFinEquiv finProdFinEquiv).trans (finCongr (extension_card x y).symm)

theorem labelTable_basis {κ : Type} [Fintype κ] (x y : ℕ)
    (A : KrausChannel (Fin (2^y) × Fin (2^x)) (Fin (2^x)) κ) (c : QTable)
    (hA : BasisTable A finProdFinEquiv (Equiv.refl _) c) :
    BasisTable (prependFlat (Fin (2^x) × Fin (2^x))
      (prependFlat (Fin (2^y)) (A.covariantExtension (pauliBasis x).U)))
      (labelNumber x y) (labelNumber x y) (labelTable x y c) := by
  intro i j a b
  exact ((hA.covariant.prependFlat (Equiv.refl (Fin (2^y)))).prependFlat
    (finProdFinEquiv (m := 2^x) (n := 2^x))) i j a b

theorem transfer_labels_table {κ : Type} [Fintype κ] (x y : ℕ)
    (A : KrausChannel (Fin (2^y) × Fin (2^x)) (Fin (2^x)) κ) (c : QTable)
    (hU : mixedUnitary (prependFlat (Fin (2^y)) A))
    (hA : BasisTable A finProdFinEquiv (Equiv.refl _) c) :
    ∃ (f : ℕ) (T : KrausChannel (Fin (2 ^ (3*x+y))) (Fin (2 ^ (3*x+y))) (Fin f)),
      TableFor T (labelTable x y c) ∧ mixedUnitary T ∧
      (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
      ∀ (j : ℕ) (t g : ℝ),
        let k := ((j + 1 : ℕ) : ℝ)
        let p := (2 * (x : ℝ) + y) + t
        (IsLeast (renyiBits 1 '' (positiveTensorPower A j).outputs) (k * t) →
          normalizedPowerHolevo T j = (x : ℝ) - t) ∧
        ((∃ ρ, renyiBits 1 ((positiveTensorPower A j).output ρ) < k * (t - g)) →
          (x : ℝ) - t + g < normalizedPowerHolevo T j) ∧
        ∀ α : ℝ≥0,
          (IsLeast (renyiBits α '' (positiveTensorPower A j).outputs) (k * t) →
            IsLeast (renyiBits α '' (positiveTensorPower T j).outputs) (k * p)) ∧
          ((∃ ρ, renyiBits α ((positiveTensorPower A j).output ρ) < k * (t - g)) →
            ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) < k * (p - g)) := by
  let F := Fin (2^y)
  let Z := Fin (2^x) × Fin (2^x)
  let B := pauliBasis x
  let S := prependFlat Z (prependFlat F (A.covariantExtension B.U))
  let e := labelNumber x y
  let u := Fintype.equivFin (Z × F × Z × κ)
  refine ⟨_, (S.reindex e e).reindexKraus u, ?_,
    mixedUnitary_relabel (mixedUnitary_data_labels hU B.U) e u,
    relabel_erasure S e u (data_labels_erasure A B), ?_⟩
  · intro i j a b
    rw [KrausChannel.reindexKraus_map]
    exact (labelTable_basis x y A c hA).reindex i j a b
  intro j t g k p
  have hz : Scalar.log2 (Fintype.card Z) = 2 * (x : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_add, log_qubits, Nat.cast_add, two_mul]
  have hp : p = Scalar.log2 (Fintype.card Z) + (Scalar.log2 (Fintype.card F) + t) := by
    rw [hz, Fintype.card_fin, log_qubits, ← add_assoc]
  rw [relabel_rate, show normalizedPowerHolevo S j =
    normalizedPowerHolevo (prependFlat F (A.covariantExtension B.U)) j from
      normalized_prependFlat Z _ j, hp]
  refine ⟨fun h => ?_, fun h => ?_, fun α => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa only [Fintype.card_fin, log_qubits] using! flat_rate F A B j h
  · simpa only [Fintype.card_fin, log_qubits] using! flat_rate_gt F A B j h
  · rw [relabel_entropy_values]
    exact prependFlat_least Z _ j (flat_least F A B j h)
  · obtain ⟨ρ, hρ⟩ := prependFlat_strict Z _ j (flat_strict F A B j h)
    refine ⟨ρ.reindex (powerEquiv e j), ?_⟩
    rw [power_relabel, relabel_output, renyiBits_reindex]
    exact hρ

end Delayed.Proof

end

section

/- Delayed.Proof.SquareCode -/
/-!
# Computing the full square channel

The first step enlarges the data channel to the prescribed registers.
The second adds the two labels. The table of each step is determined
by the dimensions and the preceding table.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal
namespace Delayed.Proof

def squareCode (n o x y : ℕ) (c : QTable) : QTable :=
  labelTable x y (dataCode n o (2^x) (2^y) c)

open Primrec in
theorem squareCode_rec {α : Type} [Primcodable α] {n o x y : α → ℕ} {c : α → QTable}
    (hn : Primrec n) (ho : Primrec o) (hx : Primrec x) (hy : Primrec y) (hc : Primrec c) :
    Primrec fun z => squareCode (n z) (o z) (x z) (y z) (c z) :=
  labelTable_rec hx hy (dataCode_rec hn ho (tableDimPow_rec.comp (const 2) hx)
    (tableDimPow_rec.comp (const 2) hy) hc)

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]

theorem transfer_qubits_table {n o : ℕ} (E : KrausChannel ι ο κ) (x y : ℕ)
    (I : ι ≃ Fin n) (O : ο ≃ Fin o) (c : QTable)
    (hd : 2 * o ≤ 2 ^ x) (hf : n * 2 ^ x ≤ 2 ^ y)
    (hE : BasisTable E I O c) :
    ∃ (f : ℕ) (T : KrausChannel (Fin (2 ^ (3*x+y))) (Fin (2 ^ (3*x+y))) (Fin f)),
      TableFor T (squareCode n o x y c) ∧ mixedUnitary T ∧
      (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
      ∀ (j : ℕ) (t g : ℝ),
        let k := ((j + 1 : ℕ) : ℝ)
        let p := (2 * (x : ℝ) + y) + t
        (IsLeast (renyiBits 1 '' (positiveTensorPower E j).outputs) (k * t) →
          normalizedPowerHolevo T j = (x : ℝ) - t) ∧
        ((∃ ρ, renyiBits 1 ((positiveTensorPower E j).output ρ) < k * (t - g)) →
          (x : ℝ) - t + g < normalizedPowerHolevo T j) ∧
        ∀ α : ℝ≥0,
          (IsLeast (renyiBits α '' (positiveTensorPower E j).outputs) (k * t) →
            IsLeast (renyiBits α '' (positiveTensorPower T j).outputs) (k * p)) ∧
          ((∃ ρ, renyiBits α ((positiveTensorPower E j).output ρ) < k * (t - g)) →
            ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) < k * (p - g)) := by
  obtain ⟨m, A, hu, ha, hdata⟩ := extend_data_table E I O c hE hd hf
  obtain ⟨f, T, hc, hm, he, ht⟩ :=
    transfer_labels_table x y A (dataCode n o (2^x) (2^y) c) hu ha
  refine ⟨f, T, hc, hm, he, ?_⟩
  intro j t g k p
  have hl (α : ℝ≥0) (h : IsLeast (renyiBits α '' (positiveTensorPower E j).outputs) (k*t)) :
      IsLeast (renyiBits α '' (positiveTensorPower A j).outputs) (k*t) := by
    constructor
    · obtain ⟨_, ⟨ρ, rfl⟩, hρ⟩ := h.1
      obtain ⟨σ, hσ⟩ := (hdata j α).1 ρ
      exact ⟨_, ⟨σ, rfl⟩, hσ.trans hρ⟩
    · rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact (hdata j α).2 _ (fun ρ => h.2 ⟨_, ⟨ρ, rfl⟩, rfl⟩) σ
  have hs (α : ℝ≥0) (h : ∃ ρ, renyiBits α ((positiveTensorPower E j).output ρ) < k*(t-g)) :
      ∃ σ, renyiBits α ((positiveTensorPower A j).output σ) < k*(t-g) := by
    obtain ⟨ρ, hρ⟩ := h
    obtain ⟨σ, hσ⟩ := (hdata j α).1 ρ
    exact ⟨σ, hσ.trans_lt hρ⟩
  have h := ht j t g
  exact ⟨fun a => h.1 (hl 1 a), fun a => h.2.1 (hs 1 a),
    fun α => ⟨fun a => (h.2.2 α).1 (hl α a), fun a => (h.2.2 α).2 (hs α a)⟩⟩

end Delayed.Proof

end

section

/- Delayed.Proof.EndpointCode -/
/-!
# Both tested lengths for the computed square channel

Apply the entropy argument before adjoining labels. For the rate, take
the order-one member of the same family of bounds. The strict witness
at a different order need not be the same state.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]

theorem endpoint_rates_table {r o : ℕ} (E : KrausChannel ι ο κ) (x y : ℕ)
    (I : ι ≃ Fin r) (O : ο ≃ Fin o) (c : QTable)
    (hd : 2 * o ≤ 2 ^ x) (hf : r * 2 ^ x ≤ 2 ^ y)
    (hE : BasisTable E I O c)
    {N n : ℕ} {t g : ℝ} {b : ℝ≥0}
    (hN : 0 < N) (hn : 0 < n) (hg : 0 < g) (hb : 1 ≤ b)
    (ht : ∃ ρ, renyiBits 0 (E.output ρ) ≤ t)
    (hs : ∀ ρ, (N : ℝ)*t ≤ renyiBits b ((positiveTensorPower E (N-1)).output ρ))
    (hl : ∃ ρ, renyiBits 0 ((positiveTensorPower E (n-1)).output ρ) ≤
      (n : ℝ)*t - 2*g*n) :
    ∃ (f : ℕ) (T : KrausChannel (Fin (2 ^ (3*x+y))) (Fin (2 ^ (3*x+y))) (Fin f)),
      TableFor T (squareCode r o x y c) ∧ mixedUnitary T ∧
      (∀ ρ, T.output (T.output ρ) = maximallyMixed _) ∧
      (∀ j : ℕ, j+1 ≤ N →
        normalizedPowerHolevo T j = (x : ℝ) - t ∧
        ∀ α : ℝ≥0, α ≤ b → IsLeast (renyiBits α '' (positiveTensorPower T j).outputs)
          (((j+1 : ℕ) : ℝ) * (2 * (x : ℝ) + y + t))) ∧
      (∀ j : ℕ, n ≤ j+1 →
        (x : ℝ) - t + g < normalizedPowerHolevo T j ∧
        ∀ α : ℝ≥0, α ≤ b → ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
          ((j+1 : ℕ) : ℝ) * (2 * (x : ℝ) + y + t - g)) := by
  obtain ⟨f, T, hc, hu, he, h⟩ := transfer_qubits_table E x y I O c hd hf hE
  have H := fun (α : ℝ≥0) (hα : α ≤ b) => (lt_or_eq_of_le hb).elim
    (fun h => entropy_endpoints E hN hn hg h ht hs hl α hα)
    (fun h => entropy_endpoints_one E hN hn hg ht (h.symm ▸ hs) hl α (hα.trans_eq h.symm))
  refine ⟨f, T, hc, hu, he, fun j hj => ?_, fun j hj => ?_⟩
  · exact ⟨(h j t g).1 ((H 1 hb).1 j hj),
      fun α hα => ((h j t g).2.2 α).1 ((H α hα).1 j hj)⟩
  · exact ⟨(h j t g).2.1 ((H 1 hb).2 j hj),
      fun α hα => ((h j t g).2.2 α).2 ((H α hα).2 j hj)⟩

end Delayed.Proof

end

section

/- Delayed.Proof.PairBudget -/
/-!
# The numerical fields of a search result

Each branch carries its input and output dimensions and its Choi table.
The first four numbers specify the common output register, reset entropy
and the two padding entropies.
-/

set_option autoImplicit false
open Primrec
namespace Delayed.Proof

abbrev DelayRequest := ℕ × ℕ × ℕ
abbrev BranchCode := (ℕ × ℕ) × QTable
abbrev PairCode := ((ℕ × ℕ) × ℕ × ℕ) × BranchCode × BranchCode

def PairBudget (K N g Δ d t a b k o l u : ℕ) : Prop :=
  (5*d+4)*Δ ≤ K*g*(N+Δ)^2 ∧ 0 < k ∧ 0 < l ∧
    1 + (k + l ^ (N+Δ-1)) ≤ 2^d ∧ 2^t ≤ 2^d ∧
    2^a * o ≤ 2^d ∧ 2^b * u^(N+Δ-1) ≤ 2^d

theorem pairBudget_rec {α : Type} [Primcodable α] {K N g Δ d t a b k o l u : α → ℕ}
    (hK : Primrec K) (hN : Primrec N) (hg : Primrec g) (hΔ : Primrec Δ)
    (hd : Primrec d) (ht : Primrec t) (ha : Primrec a) (hb : Primrec b)
    (hk : Primrec k) (ho : Primrec o) (hl : Primrec l) (hu : Primrec u) :
    PrimrecPred fun z => PairBudget (K z) (N z) (g z) (Δ z) (d z) (t z) (a z) (b z)
      (k z) (o z) (l z) (u z) := by
  have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have n := nat_add.comp hN hΔ
  have L := nat_sub.comp n (const 1)
  have D := pow.comp (const 2) hd
  have q := nat_add.comp (nat_mul.comp (const 5) hd) (const 4)
  have size := nat_le.comp (nat_mul.comp q hΔ) (nat_mul.comp (nat_mul.comp hK hg)
    (pow.comp n (const 2)))
  have inp := nat_le.comp (nat_add.comp (const 1) (nat_add.comp hk (pow.comp hl L))) D
  have reset := nat_le.comp (pow.comp (const 2) ht) D
  have left := nat_le.comp (nat_mul.comp (pow.comp (const 2) ha) ho) D
  have right := nat_le.comp (nat_mul.comp (pow.comp (const 2) hb) (pow.comp hu L)) D
  exact size.and ((nat_lt.comp (const 0) hk).and ((nat_lt.comp (const 0) hl).and
    (inp.and (reset.and (left.and right)))))

end Delayed.Proof

end

section

/- Delayed.Proof.FinalCode -/
/-!
# Header and entries from a successful search

The same output code supplies the two channels. The Boolean selector is
true for the channel with constant normalized Holevo information.
-/

set_option autoImplicit false
open Primrec
namespace Delayed.Proof

abbrev DelayHeader := ℕ × (ℕ × ℕ) × (ℕ × ℕ)
abbrev DelayIndex := ℕ × ℕ × ℕ × ℕ

def pairHeader (z : PairCode) : DelayHeader :=
  let d := z.1.1.1
  let t := z.1.1.2
  let x := d+1
  let y := d+x
  (3*x+y,(x,t),(2*x+y+t,0))

def mainCode (L : ℕ) (z : PairCode) : QTable :=
  let d := z.1.1.1
  let k := z.2.1.1.1
  let l := z.2.2.1.1
  let u := z.2.2.1.2
  let x := d+1
  let y := d+x
  squareCode (1+(k+l^L)) (2^d) x y (branchTable d z.1.1.2 z.1.2.1 z.1.2.2
    k z.2.1.1.2 (l^L) (u^L) z.2.1.2 (tablePower l u z.2.2.2 L))

def referenceCode (d t : ℕ) : QTable :=
  squareCode 1 (2^t) (d+1) (d+(d+1)) (resetTable (2^t))

def compiledEntry (p : (ℕ × PairCode) × Bool × DelayIndex) : QEntry :=
  let z := p.1.2
  let i := p.2.2
  tableGet (bif p.2.1 then referenceCode z.1.1.1 z.1.1.2 else mainCode p.1.1 z)
    i.1 i.2.1 i.2.2.1 i.2.2.2

theorem pairHeader_rec : Primrec pairHeader := by
  have d : Primrec fun z : PairCode => z.1.1.1 := fst.comp (fst.comp fst)
  have t : Primrec fun z : PairCode => z.1.1.2 := snd.comp (fst.comp fst)
  have x := succ.comp d
  have y := nat_add.comp d x
  exact (nat_add.comp (nat_mul.comp (const 3) x) y).pair ((x.pair t).pair
    ((nat_add.comp (nat_add.comp (nat_mul.comp (const 2) x) y) t).pair (const 0)))

theorem mainCode_rec : Primrec₂ mainCode := by
  have h : Primrec fun p : ℕ × PairCode => p.2 := snd
  have d := fst.comp (fst.comp (fst.comp h))
  have t := snd.comp (fst.comp (fst.comp h))
  have a := fst.comp (snd.comp (fst.comp h))
  have b := snd.comp (snd.comp (fst.comp h))
  have P := fst.comp (snd.comp h)
  have Q := snd.comp (snd.comp h)
  have k := fst.comp (fst.comp P)
  have o := snd.comp (fst.comp P)
  have l := fst.comp (fst.comp Q)
  have u := snd.comp (fst.comp Q)
  have v := tableDimPow_rec.comp l fst
  have w := tableDimPow_rec.comp u fst
  have H := branchTable_rec d t a b k o v w (snd.comp P) (tablePower_rec l u (snd.comp Q) fst)
  exact squareCode_rec (nat_add.comp (const 1) (nat_add.comp k v))
    (tableDimPow_rec.comp (const 2) d) (succ.comp d) (nat_add.comp d (succ.comp d)) H

theorem referenceCode_rec : Primrec₂ referenceCode := by
  have m : Primrec fun p : ℕ × ℕ => 2^p.2 := tableDimPow_rec.comp (const 2) snd
  exact squareCode_rec (const 1) m (succ.comp fst) (nat_add.comp fst (succ.comp fst))
    (resetTable_rec m)

theorem compiledEntry_rec : Primrec compiledEntry := by
  let X := (ℕ × PairCode) × Bool × DelayIndex
  have z : Primrec fun p : X => p.1.2 := snd.comp fst
  have i : Primrec fun p : X => p.2.2 := snd.comp snd
  have ref := referenceCode_rec.comp (fst.comp (fst.comp (fst.comp z)))
    (snd.comp (fst.comp (fst.comp z)))
  exact tableGet_rec (Primrec.cond (fst.comp snd) ref (mainCode_rec.comp (fst.comp fst) z))
    (fst.comp i) (fst.comp (snd.comp i)) (fst.comp (snd.comp (snd.comp i)))
    (snd.comp (snd.comp (snd.comp i)))

def delayEntry (alg : DelayRequest → PairCode) (p : DelayRequest × Bool × DelayIndex) : QEntry :=
  compiledEntry ((p.1.1+p.1.2.2-1,alg p.1),p.2)

theorem delayEntry_comp {alg : DelayRequest → PairCode} (h : Computable alg) :
    Computable (delayEntry alg) := by
  have L : Primrec fun p : DelayRequest => p.1 + p.2.2 - 1 :=
    nat_sub.comp (nat_add.comp fst (snd.comp snd)) (const 1)
  exact compiledEntry_rec.to_comp.comp
    (((L.to_comp.pair h).comp Computable.fst).pair Computable.snd)

end Delayed.Proof

end


