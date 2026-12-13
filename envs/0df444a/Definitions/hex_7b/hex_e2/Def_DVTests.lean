-- Prove2me | Definitions.hex_7b.hex_e2.Def_DVTests
-- name    : DVTests
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:42:25.673249+00:00
-- url     : https://prove2.me/theorems/7be243cb-e46f-5c22-aa74-86bb10503f10
-- title:
--   Certificates for long blocks and rank bounds
-- statement:
--   A long-block certificate consists of a rational input and a bound on the rank of the resulting output. The rank condition can be tested by matrix minors. Combining these certificates with the short tests yields the criteria for an admissible pair.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.RankThreshold, Delayed.Proof.RationalRank, Delayed.Proof.LongTable, Delayed.Proof.JointCode.

import Definitions.hex_83.hex_5b.Def_DVBranches
import Definitions.hex_5d.hex_4c.Def_DVChannels
import Definitions.hex_3d.hex_92.Def_DVEntropy
import Definitions.hex_ec.hex_0f.Def_DVRational
import Definitions.hex_b7.hex_a2.Def_DVTables
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

section

/- Delayed.Proof.RankThreshold -/
/-!
# An integer threshold for the long rank test

Multiplying by the positive change-of-base factor and collecting logarithms
gives a comparison of natural powers. The block count may be zero.
-/

open Nonadditivity Nonadditivity.Entropy

namespace Delayed.Proof

theorem rank_threshold {d : Type} [Fintype d] [DecidableEq d]
    (ρ : DensityMatrix d) (L g t a b : ℕ) :
    L * renyiBits 0 ρ + 2*(g:ℝ)*(L+1) ≤ L*((t:ℝ)-a) + ((t:ℝ)-b) ↔
      ρ.matrix.rank ^ L * 2^(2*g*(L+1) + L*a + b) ≤ 2^((L+1)*t) := by
  have hr := density_rank_pos ρ
  have compare (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
      x ≤ y ↔ Real.log (x:ℝ) ≤ Real.log (y:ℝ) := by
    rw [Real.log_le_log_iff (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hy), Nat.cast_le]
  rw [compare _ _ (by positivity) (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, renyiBits_zero, Scalar.log2, ← mul_le_mul_iff_of_pos_right Scalar.log_two_pos,
    add_mul, mul_assoc (L:ℝ) (_ / _), div_mul_cancel₀ _ Scalar.log_two_pos.ne']
  push_cast
  constructor <;> intro h <;> linarith only [h]

end Delayed.Proof

end

section

/- Delayed.Proof.RationalRank -/
/-!
# Rational certificates for rank bounds

Subtract the outer product of a pivot column and the normalized pivot row.
Each remaining column belongs to the original span, and its pivot coordinate
vanishes. This strictly lowers the rank and gives a factorization by induction.
-/

namespace Delayed.Proof

theorem rationalEntries_inv {z : ℂ} (hz : z ∈ rationalEntries) : z⁻¹ ∈ rationalEntries := by
  obtain ⟨a, b, ha, hb⟩ := hz
  refine ⟨a / (a * a + b * b), -b / (a * a + b * b), ?_, ?_⟩ <;>
    simp [Complex.normSq_apply, ha, hb]

variable {d e : Type} [Fintype d] [Fintype e]

private theorem rank_drop (X Y : Matrix d e ℂ) (p : d) (q : e) (f : e → ℂ)
    (hp : X p q ≠ 0) (hrow : ∀ j, Y p j = 0)
    (entry : ∀ i j, Y i j = X i j - X i q * f j) : Y.rank < X.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_lt_finrank_of_lt
  have col (j : e) : X.col j ∈ Submodule.span ℂ (Set.range X.col) :=
    Submodule.subset_span (Set.mem_range_self j)
  refine lt_of_le_not_ge ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have eq : Y.col j = X.col j - f j • X.col q := by
      funext i
      simp only [Matrix.col_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, entry,
        mul_comm (f j)]
    rw [eq]
    exact Submodule.sub_mem _ (col j) (Submodule.smul_mem _ _ (col q))
  · have zeros : Submodule.span ℂ (Set.range Y.col) ≤ LinearMap.ker (LinearMap.proj p) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hrow j
    exact fun h => hp (zeros (h (col q)))

/-- The inner dimension of a Gaussian-rational factorization certifies the
complex rank, including for the zero matrix and empty index types. -/
theorem rational_rank (X : Matrix d e ℂ) (hRat : ∀ i j, X i j ∈ rationalEntries) (r : ℕ) :
    X.rank ≤ r ↔ ∃ (n : ℕ) (U : Matrix d (Fin n) ℂ) (V : Matrix (Fin n) e ℂ),
      n ≤ r ∧ (∀ i j, U i j ∈ rationalEntries) ∧ (∀ i j, V i j ∈ rationalEntries) ∧
        X = U * V := by
  constructor
  · induction r using Nat.strong_induction_on generalizing X
    rename_i r ih
    intro hr
    by_cases h : ∃ p q, X p q ≠ 0
    · obtain ⟨p, q, hp⟩ := h
      let f (j : e) := (X p q)⁻¹ * X p j
      have hf (j : e) : f j ∈ rationalEntries :=
        rationalEntries.mul_mem (rationalEntries_inv (hRat p q)) (hRat p j)
      let Y : Matrix d e ℂ := Matrix.of fun i j => X i j - X i q * f j
      have hrow (j : e) : Y p j = 0 := by
        simp [Y, f, mul_inv_cancel_left₀ hp]
      have hY (i : d) (j : e) : Y i j ∈ rationalEntries :=
        rationalEntries.sub_mem (hRat i j) (rationalEntries.mul_mem (hRat i q) (hf j))
      have lt := (rank_drop X Y p q f hp hrow (fun _ _ => rfl)).trans_le hr
      obtain ⟨n, U, V, hn, hu, hv, eq⟩ := ih Y.rank lt Y hY le_rfl
      let A : Matrix d (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (X i q) (U i)
      let B : Matrix (Fin (n + 1)) e ℂ := Matrix.of (Fin.cons f V)
      refine ⟨n + 1, A, B, Nat.succ_le_of_lt (hn.trans_lt lt), ?_, ?_, ?_⟩
      · intro i k
        cases k using Fin.cases
        · exact hRat i q
        · exact hu i _
      · intro k j
        cases k using Fin.cases
        · exact hf j
        · exact hv _ j
      · ext i j : 1
        simp only [Matrix.mul_apply, Fin.sum_univ_succ, A, B, Matrix.of_apply,
          Fin.cons_zero, Fin.cons_succ]
        change X i j = X i q * f j + (U * V) i j
        rw [← eq, show Y i j = X i j - X i q * f j from rfl]
        abel
    · push Not at h
      refine ⟨0, 0, 0, Nat.zero_le _, ?_, ?_, ?_⟩
      · simp
      · simp
      · ext i j : 1
        simp [h]
  · rintro ⟨n, U, V, hn, _, _, rfl⟩
    exact (Matrix.rank_mul_le_left U V).trans
      (U.rank_le_card_width.trans ((Fintype.card_fin n).le.trans hn))

end Delayed.Proof

end

section

/- Delayed.Proof.LongTable -/
/-!
# An exact table certificate for the long test

The joint Choi action uses one pair of input indices for each matrix
entry. The rank of the resulting rational matrix can be certified by a
rectangular factorization. Only a natural power comparison remains.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped ComplexOrder Kronecker

namespace Delayed.Proof

noncomputable def jointMatrix (d e k l : ℕ) (c c' : QTable)
    (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    Matrix (Fin e × Fin l) (Fin e × Fin l) ℂ :=
  Matrix.of fun a b => ∑ i, ∑ j, X i j *
    entryVal (tableGet c i.1.val j.1.val a.1.val b.1.val) *
    entryVal (tableGet c' i.2.val j.2.val a.2.val b.2.val)

def LongTable (d e k l : ℕ) (c c' : QTable) (L g t a b : ℕ) : Prop :=
  ∃ (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) (r n : ℕ)
    (U : Matrix (Fin e × Fin l) (Fin n) ℂ) (V : Matrix (Fin n) (Fin e × Fin l) ℂ),
    (∀ i j, X i j ∈ rationalEntries) ∧ X.PosSemidef ∧ X.trace = 1 ∧
    (∀ i j, U i j ∈ rationalEntries) ∧ (∀ i j, V i j ∈ rationalEntries) ∧
    n ≤ r ∧ r ^ L * 2^(2*g*(L+1) + L*a + b) ≤ 2^((L+1)*t) ∧
    jointMatrix d e k l c c' X = U * V

variable {d e k l : ℕ} {κ η : Type} [Fintype κ] [Fintype η]

theorem jointMatrix_rational (e l : ℕ) (c c' : QTable)
    {X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ} (hX : ∀ i j, X i j ∈ rationalEntries)
    (a b : Fin e × Fin l) : jointMatrix d e k l c c' X a b ∈ rationalEntries :=
  rationalEntries.sum_mem fun i _ => rationalEntries.sum_mem fun j _ =>
    rationalEntries.mul_mem (rationalEntries.mul_mem (hX i j) (entryVal_mem _)) (entryVal_mem _)

theorem jointMatrix_map (P : KrausChannel (Fin d) (Fin e) κ)
    (Q : KrausChannel (Fin k) (Fin l) η) (c c' : QTable) (hP : TableFor P c) (hQ : TableFor Q c')
    (X : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    jointMatrix d e k l c c' X = (P.tensor Q).map X := by
  have expand : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using! Matrix.matrix_eq_sum_single X
  change _ = (P.tensor Q).linearMap X
  conv_rhs => rw [expand]
  ext a b : 1
  simp only [jointMatrix, Matrix.of_apply, map_sum, _root_.map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = X i j * (P.tensor Q).map (Matrix.single i j 1) a b
  obtain ⟨i, u⟩ := i
  obtain ⟨j, v⟩ := j
  have h := Matrix.single_kronecker_single i j u v (1 : ℂ) 1
  rw [one_mul] at h
  rw [← h, tensor_map, Matrix.kroneckerMap_apply, hP i j a.1 b.1, hQ u v a.2 b.2, mul_assoc]

theorem long_table_iff (P : KrausChannel (Fin d) (Fin e) κ)
    (Q : KrausChannel (Fin k) (Fin l) η) (c c' : QTable) (hP : TableFor P c) (hQ : TableFor Q c')
    (L g t a b : ℕ) :
    (∃ ρ : DensityMatrix (Fin d × Fin k), (∀ i j, ρ.matrix i j ∈ rationalEntries) ∧
      L * renyiBits 0 ((P.tensor Q).output ρ) + 2*(g:ℝ)*(L+1) ≤
        L*((t:ℝ)-a) + ((t:ℝ)-b)) ↔ LongTable d e k l c c' L g t a b := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    rw [rank_threshold, output_matrix, ← jointMatrix_map P Q c c' hP hQ] at h
    let M := jointMatrix d e k l c c' ρ.matrix
    obtain ⟨n, U, V, hn, hU, hV, hM⟩ :=
      (rational_rank M (jointMatrix_rational e l c c' hρ) M.rank).mp le_rfl
    exact ⟨ρ.matrix, M.rank, n, U, V, hρ, ρ.positive, ρ.normalized, hU, hV, hn, h, hM⟩
  · rintro ⟨X, r, n, U, V, hX, hpos, htr, hU, hV, hn, h, hM⟩
    have hr := (rational_rank _ (jointMatrix_rational e l c c' hX) r).mpr
      ⟨n, U, V, hn, hU, hV, hM⟩
    refine ⟨⟨X, hpos, htr⟩, hX, ?_⟩
    rw [rank_threshold, output_matrix, ← jointMatrix_map P Q c c' hP hQ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr L)).trans h

end Delayed.Proof

end

section

/- Delayed.Proof.JointCode -/
/-!
# Computing the joint output table

Each input index consists of one position in each data register.
The four finite sums keep that order throughout the contraction.
-/

namespace Delayed.Proof

private def pairSum (d k : ℕ) (f : ℕ → ℕ → QEntry) : QEntry :=
  entrySum d fun i => entrySum k (f i)

private theorem entryVal_pairSum (d k : ℕ) (f : ℕ → ℕ → QEntry) :
    entryVal (pairSum d k f) = ∑ i : Fin d × Fin k, entryVal (f i.1.val i.2.val) := by
  rw [Fintype.sum_prod_type]
  simp only [pairSum, entryVal_sum]

private def jointEntry (d k : ℕ) (c c' X : QTable) (a b u v : ℕ) : QEntry :=
  pairSum d k fun i p => pairSum d k fun j q =>
    entryTimes (entryTimes (tableGet X i j p q) (tableGet c i j a b)) (tableGet c' p q u v)

def jointCode (d e k l : ℕ) (c c' X : QTable) : QTable :=
  tablePack e l (jointEntry d k c c' X)

theorem tableMatrix_joint (d e k l : ℕ) (c c' X : QTable) :
    tableMatrix e l (jointCode d e k l c c' X) =
      jointMatrix d e k l c c' (tableMatrix d k X) := by
  ext ⟨a,u⟩ ⟨b,v⟩ : 1
  simp only [tableMatrix, Matrix.of_apply, jointCode, tableGet_pack, jointEntry,
    entryVal_pairSum, entryVal_times, jointMatrix]

section

open Primrec
variable {α : Type} [Primcodable α] {d e k l : α → ℕ} {c c' X : α → QTable}

private theorem pairSum_rec {f : α → ℕ → ℕ → QEntry} (hd : Primrec d) (hk : Primrec k)
    (hf : Primrec fun z : (α × ℕ) × ℕ => f z.1.1 z.1.2 z.2) :
    Primrec fun a => pairSum (d a) (k a) (f a) :=
  entrySum_rec hd (entrySum_rec (hk.comp fst) hf.to₂).to₂

private theorem jointEntry_rec {a b u v : α → ℕ} (hd : Primrec d) (hk : Primrec k)
    (hc : Primrec c) (hc' : Primrec c') (hX : Primrec X)
    (ha : Primrec a) (hb : Primrec b) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => jointEntry (d z) (k z) (c z) (c' z) (X z) (a z) (b z) (u z) (v z) := by
  unfold jointEntry
  refine pairSum_rec hd hk ?_
  refine pairSum_rec (hd.comp (fst.comp fst)) (hk.comp (fst.comp fst)) ?_
  let Z := (((α × ℕ) × ℕ) × ℕ) × ℕ
  have src : Primrec (fun z : Z => z.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
  have hi : Primrec (fun z : Z => z.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
  have hp : Primrec (fun z : Z => z.1.1.2) := snd.comp (fst.comp fst)
  have hj : Primrec (fun z : Z => z.1.2) := snd.comp fst
  exact entryTimes_rec.comp
    (entryTimes_rec.comp (tableGet_rec (hX.comp src) hi hj hp snd)
      (tableGet_rec (hc.comp src) hi hj (ha.comp src) (hb.comp src)))
    (tableGet_rec (hc'.comp src) hp snd (hu.comp src) (hv.comp src))

theorem jointCode_rec (hd : Primrec d) (he : Primrec e) (hk : Primrec k) (hl : Primrec l)
    (hc : Primrec c) (hc' : Primrec c') (hX : Primrec X) :
    Primrec fun z => jointCode (d z) (e z) (k z) (l z) (c z) (c' z) (X z) := by
  unfold jointCode
  refine tablePack_rec he hl ?_
  have src : Primrec (fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1) :=
    fst.comp (fst.comp (fst.comp fst))
  exact jointEntry_rec (hd.comp src) (hk.comp src) (hc.comp src) (hc'.comp src) (hX.comp src)
    (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd

end

end Delayed.Proof

end

section

/- Delayed.Proof.LeastRank -/
/-!
# Attainment at order zero

The set of attainable ranks has a least element. This turns a comparison
of universal lower bounds into an actual input with small output rank.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]

theorem least_rank_output (T : KrausChannel ι ο κ) :
    ∃ ρ, ∀ σ, renyiBits 0 (T.output ρ) ≤ renyiBits 0 (T.output σ) := by
  classical
  have h : ∃ n : ℕ, ∃ ρ, (T.output ρ).matrix.rank = n :=
    ⟨_, maximallyMixed ι, rfl⟩
  obtain ⟨ρ, hρ⟩ := Nat.find_spec h
  refine ⟨ρ, fun σ => ?_⟩
  have hr : (T.output ρ).matrix.rank ≤ (T.output σ).matrix.rank :=
    hρ.le.trans (Nat.find_min' h ⟨σ, rfl⟩)
  rw [renyiBits_zero, renyiBits_zero]
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (density_rank_pos _))
    (Nat.cast_le.mpr hr)) Nonadditivity.Scalar.log_two_pos.le

end Delayed.Proof

end

section

/- Delayed.Proof.LongCheck -/
/-!
# A decidable certificate for the long test

The inner dimension of the two factors is itself an upper bound on the
rank. The comparison is monotone in this dimension, so the search need
not name a separate rank bound.
-/

set_option autoImplicit false
open Primrec Noncomputability
open scoped Matrix
namespace Delayed.Proof

abbrev LongWitness := (QTable × GramWitness) × ℕ × RectCode × RectCode

def LongCheck (d e k l : ℕ) (c c' : QTable) (L g t a b : ℕ) (w : LongWitness) : Prop :=
  GramCheck d k w.1.1 w.1.2 ∧ (tableMatrix d k w.1.1).trace = 1 ∧
    w.2.1 ^ L * 2^(2*g*(L+1) + L*a + b) ≤ 2^((L+1)*t) ∧
    tableMatrix e l (jointCode d e k l c c' w.1.1) =
      tableMatrix e l (rectProduct e l w.2.1 w.2.2.1 w.2.2.2)

theorem longCheck_iff (d e k l : ℕ) (c c' : QTable) (L g t a b : ℕ) :
    (∃ w, LongCheck d e k l c c' L g t a b w) ↔ LongTable d e k l c c' L g t a b := by
  constructor
  · rintro ⟨⟨⟨X,W⟩,n,A,B⟩, hX, ht, hn, h⟩
    refine ⟨tableMatrix d k X, n, n, rectMatrix e l n A, (rectMatrix e l n B)ᵀ,
      fun _ _ => entryVal_mem _, (gramCheck_iff d k X).mp ⟨W,hX⟩, ht,
      rectMatrix_mem _ _ _ _, fun i j => rectMatrix_mem _ _ _ _ j i, le_rfl, hn, ?_⟩
    rw [← tableMatrix_joint, ← tableMatrix_rect]
    exact h
  · rintro ⟨X, r, n, U, V, hX, hp, ht, hU, hV, hn, hg, h⟩
    obtain ⟨Y,rfl⟩ := tableMatrix_surj X hX
    obtain ⟨W,hW⟩ := (gramCheck_iff d k Y).mpr hp
    obtain ⟨A,rfl⟩ := rectMatrix_surj U hU
    obtain ⟨B,hB⟩ := rectMatrix_surj Vᵀ (fun i j => hV j i)
    refine ⟨((Y,W),n,A,B), hW, ht, (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn L)).trans hg, ?_⟩
    simp only [tableMatrix_joint, tableMatrix_rect, hB, Matrix.transpose_transpose, h]

theorem natPow_rec : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem longCheck_rec {α : Type} [Primcodable α] {d e k l L g t a b : α → ℕ}
    {c c' : α → QTable} {w : α → LongWitness}
    (hd : Primrec d) (he : Primrec e) (hk : Primrec k) (hl : Primrec l)
    (hc : Primrec c) (hc' : Primrec c') (hL : Primrec L) (hg : Primrec g)
    (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) (hw : Primrec w) :
    PrimrecPred fun z => LongCheck (d z) (e z) (k z) (l z) (c z) (c' z)
      (L z) (g z) (t z) (a z) (b z) (w z) := by
  have X := fst.comp (fst.comp hw)
  have n := fst.comp (snd.comp hw)
  have p := nat_add.comp (nat_add.comp (nat_mul.comp (nat_mul.comp (const 2) hg) (succ.comp hL))
    (nat_mul.comp hL ha)) hb
  exact (gramCheck_rec hd hk X (snd.comp (fst.comp hw))).and
    ((unitTrace_rec hd hk X).and
      ((nat_le.comp (nat_mul.comp (natPow_rec.comp n hL) (natPow_rec.comp (const 2) p))
        (natPow_rec.comp (const 2) (nat_mul.comp (succ.comp hL) ht))).and
        (tableEq_rec he hl (jointCode_rec hd he hk hl hc hc' X)
          (rectProduct_rec he hl n (fst.comp (snd.comp (snd.comp hw)))
            (snd.comp (snd.comp (snd.comp hw)))))))

end Delayed.Proof

end

section

/- Delayed.Proof.PairPower -/
/-!
# Repeating a joint input on two channel blocks

Copies of the input may be entangled within each pair. Regrouping all
first factors and all second factors preserves every Rényi order.
-/

open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels
open Nonadditivity.Channels.KrausChannel
open scoped NNReal

namespace Delayed.Proof

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem renyiBits_tensorChain_const (α : ℝ≥0) (ρ : DensityMatrix ι) (L : ℕ) :
    renyiBits α (DensityMatrix.tensorChain (fun _ => ρ) L) = (L : ℝ) * renyiBits α ρ := by
  induction L with
  | zero =>
    have h : emptyTensorState.{0} = maximallyMixed Unit := by
      apply DensityMatrix.ext
      simp [emptyTensorState, maximallyMixed]
    change renyiBits α emptyTensorState.{0} = _
    simp [h, Scalar.log2]
  | succ L ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← ih]
    exact renyiBits_tensor α (DensityMatrix.tensorChain (fun _ => ρ) L) ρ

variable {ο κ μ ν η : Type} [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

/-- The same grouped input witnesses the repeated output entropy at every order. -/
theorem pair_power_output (P : KrausChannel ι ο κ) (Q : KrausChannel μ ν η)
    (ρ : DensityMatrix (ι × μ)) (L : ℕ) :
    ∃ σ, ∀ α : ℝ≥0, renyiBits α
      (((tensorChain (fun _ => P) L).tensor (tensorChain (fun _ => Q) L)).output σ) =
      (L : ℝ) * renyiBits α ((P.tensor Q).output ρ) := by
  refine ⟨(DensityMatrix.tensorChain (fun _ => ρ) L).reindex (pairChainEquiv ι μ L), fun α => ?_⟩
  rw [BlockBell.pairedTensorChain_output, renyiBits_reindex, renyiBits_tensorChain_const]

end Delayed.Proof

end

section

/- Delayed.Proof.PairTests -/
/-!
# Finite tests for the two branches

The reset-only string is handled separately. Every nonempty short
selection has a strict Rényi margin. One rational joint input suffices
for the long test. All discrete parameters are natural numbers.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped NNReal
namespace Delayed.Proof

variable {ι ο κ μ ν η : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

structure PairTests (P : KrausChannel ι ο κ) (Q : KrausChannel μ ν η)
    (β : ℝ≥0) (N g L d t a b : ℕ) : Prop where
  input : 1 + (Fintype.card ι + Fintype.card μ ^ L) ≤ 2 ^ d
  reset : 2 ^ t ≤ 2 ^ d
  left : 2 ^ a * Fintype.card ο ≤ 2 ^ d
  right : 2 ^ b * Fintype.card ν ^ L ≤ 2 ^ d
  first : ∀ i j u v, P.map (Matrix.single i j 1) u v ∈ rationalEntries
  second : ∀ i j u v, Q.map (Matrix.single i j 1) u v ∈ rationalEntries
  short : ∀ i j : ℕ, i+j ≤ N → 0 < i+j → ∀ ρ,
    i*((t:ℝ)-a) + j*((t:ℝ)-b) < renyiBits β
      (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ)
  long : ∃ ρ : DensityMatrix (ι × μ), (∀ i j, ρ.matrix i j ∈ rationalEntries) ∧
    L * renyiBits 0 ((P.tensor Q).output ρ) + 2*(g:ℝ)*(L+1) ≤
      L*((t:ℝ)-a) + ((t:ℝ)-b)

end Delayed.Proof

end

section

/- Delayed.Proof.RankSelections -/
/-!
# Two selections at order zero

Evaluate the universal bound at the true minimum rank. Selecting no
nonconstant branches gives the one-use rank bound. Selecting L copies of
the first channel and one block of the second gives the long witness.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ μ ν η A B K : Type}
  [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Fintype K]

theorem rank_selection_gap (E : KrausChannel A B K) (P : KrausChannel ι ο κ)
    (Q : KrausChannel μ ν η) (L g : ℕ) (t x y : ℝ)
    (h : ∀ (n : ℕ) (r : ℝ),
      (∀ ρ, r + ((n+1 : ℕ) : ℝ)*t ≤ renyiBits 0 ((positiveTensorPower E n).output ρ)) →
        ∀ i j : ℕ, i+j ≤ n+1 → ∀ ρ,
          r + i*x + j*y ≤ renyiBits 0
            (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ))
    (hp : ∃ ρ, L * renyiBits 0 ((P.tensor Q).output ρ) + 2*(g:ℝ)*(L+1) ≤ L*x+y) :
    (∃ ρ, renyiBits 0 (E.output ρ) ≤ t) ∧
    (∃ ρ, renyiBits 0 ((positiveTensorPower E L).output ρ) ≤
      ((L+1 : ℕ) : ℝ)*t - 2*g*((L+1 : ℕ) : ℝ)) := by
  constructor
  · obtain ⟨ρ, hρ⟩ := least_rank_output E
    let r := renyiBits 0 (E.output ρ) - t
    have hb : ∀ σ, r + ((0+1 : ℕ) : ℝ)*t ≤
        renyiBits 0 ((positiveTensorPower E 0).output σ) := by
      intro σ
      simpa [r] using! hρ σ
    have h0 := h 0 r hb 0 0 (by decide)
    rw [Nat.zero_mul L] at h0
    let σ := emptyTensorState.{0}.tensor emptyTensorState.{0}
    have hd := (h0 σ).trans (renyiBits_le_dimension _ _)
    simp only [Nat.cast_zero, zero_mul, add_zero] at hd
    refine ⟨ρ, sub_nonpos.mp ?_⟩
    change r ≤ Nonadditivity.Scalar.log2 (Fintype.card (Unit × Unit)) at hd
    change r ≤ 0
    simpa [Fintype.card_prod, Nonadditivity.Scalar.log2] using! hd
  · obtain ⟨ρ, hρ⟩ := least_rank_output (positiveTensorPower E L)
    let s := renyiBits 0 ((positiveTensorPower E L).output ρ)
    have hb := h L (s - ((L+1 : ℕ) : ℝ)*t)
      (fun σ => by rw [sub_add_cancel]; exact hρ σ) L 1 le_rfl
    rw [Nat.one_mul] at hb
    obtain ⟨τ, hτ⟩ := hp
    obtain ⟨σ, hσ⟩ := pair_power_output P Q τ L
    have hl := (hb σ).trans (hσ 0).le
    refine ⟨ρ, ?_⟩
    unfold s at hl
    push_cast at hl ⊢
    linarith only [hl, hτ]

theorem rank_selections (E : KrausChannel A B K) (P : KrausChannel ι ο κ)
    (Q : KrausChannel μ ν η) (L g : ℕ) (U V t : ℝ) (x : ℤ)
    (h : ∀ (n : ℕ) (r : ℝ),
      (∀ ρ, r + ((n+1 : ℕ) : ℝ)*t ≤ renyiBits 0 ((positiveTensorPower E n).output ρ)) →
        ∀ i j : ℕ, i+j ≤ n+1 → ∀ ρ,
          r + i*(x:ℝ) + j*(branchY U V L g x : ℝ) ≤ renyiBits 0
            (((tensorChain (fun _ => P) i).tensor (tensorChain (fun _ => Q) (j*L))).output ρ))
    (hp : ∃ ρ, renyiBits 0 ((P.tensor Q).output ρ) ≤ U+V) :
    (∃ ρ, renyiBits 0 (E.output ρ) ≤ t) ∧
    (∃ ρ, renyiBits 0 ((positiveTensorPower E L).output ρ) ≤
      ((L+1 : ℕ) : ℝ)*t - 2*g*((L+1 : ℕ) : ℝ)) := by
  refine rank_selection_gap E P Q L g t x (branchY U V L g x) h ?_
  obtain ⟨τ, hτ⟩ := hp
  refine ⟨τ, ?_⟩
  linarith only [(branch_long_bounds U V L g x).1,
    mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg (α := ℝ) L)]

end Delayed.Proof

end

section

/- Delayed.Proof.PairSound -/
/-!
# Soundness of the two finite tests

Apply the branch identity at orders zero and β only. An all-reset
selection contributes exactly its padding entropy. The strict margin
is needed only for the other selections.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open Nonadditivity.RegularizedHolevo
open scoped NNReal
namespace Delayed.Proof

variable {ι ο κ μ ν η A B K : Type}
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
  [Fintype μ] [DecidableEq μ] [Nonempty μ] [Fintype ν] [DecidableEq ν] [Fintype η]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Fintype K]

theorem pair_sound (E : KrausChannel A B K) (P : KrausChannel ι ο κ) (Q : KrausChannel μ ν η)
    {N g L d t a b : ℕ} {β : ℝ≥0} (hN : 0 < N) (pass : PairTests P Q β N g L d t a b)
    (h : ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
      [Fintype Y] [DecidableEq Y] [Fintype Z] (H : KrausChannel X Y Z) (α : ℝ≥0) (s : ℝ),
      (∀ ρ, s ≤ renyiBits α ((E.tensor H).output ρ)) ↔
      (∀ ρ, s - (t:ℝ) ≤ renyiBits α (H.output ρ)) ∧
      (∀ ρ, s - (a:ℝ) ≤ renyiBits α ((P.tensor H).output ρ)) ∧
      (∀ ρ, s - (b:ℝ) ≤ renyiBits α (((tensorChain (fun _ => Q) L).tensor H).output ρ))) :
    (∃ ρ, renyiBits 0 (E.output ρ) ≤ t) ∧
    (∀ ρ, (N : ℝ)*t ≤ renyiBits β ((positiveTensorPower E (N-1)).output ρ)) ∧
    (∃ ρ, renyiBits 0 ((positiveTensorPower E L).output ρ) ≤
      ((L+1 : ℕ) : ℝ)*t - 2*g*((L+1 : ℕ) : ℝ)) := by
  obtain ⟨τ, _, ht⟩ := pass.long
  obtain ⟨h₀, hl⟩ := rank_selection_gap E P Q L g t ((t:ℝ)-a) ((t:ℝ)-b)
    (fun n r => (counted_power_bound E P Q L 0 t a b (fun H => h H 0) n r).mp) ⟨τ, ht⟩
  refine ⟨h₀, ?_, hl⟩
  have hb := counted_power_bound E P Q L β t a b (fun H => h H β) (N-1) 0
  rw [Nat.sub_add_cancel hN, zero_add] at hb
  apply hb.mpr
  intro i j hij ρ
  rw [zero_add]
  by_cases pos : 0 < i+j
  · exact (pass.short i j hij pos ρ).le
  · have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    simpa only [Nat.cast_zero, zero_mul, add_zero] using!
      renyiBits_nonneg β (((tensorChain (fun _ => P) 0).tensor
        (tensorChain (fun _ => Q) (0*L))).output ρ)

end Delayed.Proof

end


