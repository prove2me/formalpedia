-- Prove2me | Definitions.hex_89.hex_ac.Def_NCCode05
-- name    : NCCode05
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:17:56.963543+00:00
-- url     : https://prove2.me/theorems/89accbde-1b9d-5d76-9086-0a5e7c84a41f
-- title:
--   Strict comparisons and approximation with a halting oracle
-- statement:
--   Finite witnesses certify strict lower bounds for the three information rates and strict upper bounds for minimum output entropy. Testing these searches with a halting oracle gives rational approximations of the regularized quantities. A finite grid supplies an effective bound for a coherent information calculation.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Positivity.Approximation, Positivity.QuantumSearch, Positivity.PrivateSearch, Advances.Threshold.Search.

import Definitions.hex_92.hex_5d.Def_NCCode04
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_8f.hex_e2.Def_NCReduction
import Mathlib.Analysis.Matrix.Order

/- Positivity.Approximation -/
section
/-!
# Computable enclosures for coherent information

The two estimates use the same rational input table. The lower estimate
subtracts the error on the reference and receiver system and the upper
one adds the error on the receiver. No environment data enters the search.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open RationalMatrix (Table matrix)
open Filter Topology

def estimate (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  (RationalMatrix.entropySum (s.2.1, Evaluate.receiver s t) k).val -
    (RationalMatrix.entropySum (s.2.1 * s.1, Evaluate.joint s t) k).val

def lower (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  estimate s t k - (↑(s.2.1 * s.1) : ℝ) / ((k : ℝ) + 1)

def upper (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  estimate s t k + (s.2.1 : ℝ) / ((k : ℝ) + 1)

section Programs
variable {α : Type} [Primcodable α] {s : α → MatrixCode} {t : α → Table} {k : α → ℕ}

theorem estimate_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => estimate (s x) (t x) (k x) := by
  have ho := Computable.fst.comp (Computable.snd.comp hs)
  have hi := Computable.fst.comp hs
  have hprod := Primrec.nat_mul.to_comp.comp ho hi
  have a := RationalMatrix.entropySum_rec.to_comp.comp
    (ho.pair (Evaluate.receiver_rec.to_comp.comp hs ht)) hk
  have b := RationalMatrix.entropySum_rec.to_comp.comp
    (hprod.pair (Evaluate.joint_rec.to_comp.comp hs ht)) hk
  exact Named.sub ⟨_, a, fun _ => rfl⟩ ⟨_, b, fun _ => rfl⟩

theorem lower_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => lower (s x) (t x) (k x) := by
  have ho := Computable.fst.comp (Computable.snd.comp hs)
  have hi := Computable.fst.comp hs
  have h := Named.nat (Primrec.nat_mul.to_comp.comp ho hi)
  simpa only [lower, Nat.cast_succ] using
    (estimate_named hs ht hk).sub (h.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

theorem upper_named (hs : Computable s) (ht : Computable t) (hk : Computable k) :
    Named fun x => upper (s x) (t x) (k x) := by
  have h := Named.nat (Computable.fst.comp (Computable.snd.comp hs))
  simpa only [upper, Nat.cast_succ] using
    (estimate_named hs ht hk).add (h.divNat (Computable.succ.comp hk) (fun _ => Nat.succ_pos _))

end Programs

variable {T : Channel} {s : MatrixCode} {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (he : Encodes s T) (hρ : ρ.matrix = matrix T.input t)

include he hρ in
theorem estimate_eq (k : ℕ) :
    estimate s t k = entropySum (T.kraus.output ρ).matrix k -
      entropySum (choiProduct T ρ.matrix) k := by
  have hj : matrix (T.output * T.input) (Evaluate.joint s t) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (choiProduct T ρ.matrix) := by
    ext a b : 1
    obtain ⟨⟨x,i⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective a
    obtain ⟨⟨y,j⟩, rfl⟩ := (@finProdFinEquiv T.output T.input).surjective b
    rw [Evaluate.matrix_joint he]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      choiProduct, Matrix.of_apply, hρ]
  have hm (d : ℕ) (u : Table) : (RationalMatrix.entropySum (d,u) k).val =
      entropySum (matrix d u) k := RationalMatrix.val_entropySum d u k
  rw [estimate, he.dims.1, he.dims.2, hm, hm, Evaluate.matrix_receiver he,
    ← hρ, hj, entropySum_reindex, KrausChannel.output_matrix]

include he hρ in
theorem coherent_enclosure (k : ℕ) :
    lower s t k ≤ coherent T.kraus ρ ∧ coherent T.kraus ρ ≤ upper s t k := by
  rw [lower, upper, estimate_eq he hρ, he.dims.1, he.dims.2, coherent]
  have hb := entropySum_bounds (T.kraus.output ρ) k
  rw [Fintype.card_fin] at hb
  have hc := complementary_bounds T ρ k
  dsimp only at hc
  constructor <;> linarith

include he hρ in
theorem coherent_limits :
    Tendsto (lower s t) atTop (𝓝 (coherent T.kraus ρ)) ∧
    Tendsto (upper s t) atTop (𝓝 (coherent T.kraus ρ)) := by
  have zero (d : ℕ) : Tendsto (fun k : ℕ => (d : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
  have hw : Tendsto (fun k => upper s t k - lower s t k) atTop (𝓝 0) := by
    simpa only [upper, lower, add_sub_sub_cancel, add_zero] using
      (zero s.2.1).add (zero (s.2.1 * s.1))
  have h := coherent_enclosure he hρ
  constructor
  · have a := (tendsto_const_nhds (x := coherent T.kraus ρ)).sub hw
    rw [sub_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds
      (fun k => by have := (h k).2; dsimp; linarith) (fun k => (h k).1)
  · have a := (tendsto_const_nhds (x := coherent T.kraus ρ)).add hw
    rw [add_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
      (fun k => (h k).2) (fun k => by have := (h k).1; dsimp; linarith)

end CapacityPositivity
end
end

/- Positivity.QuantumSearch -/
section
/-!
# Recognition of strict lower bounds on quantum capacity

A witness consists of a block index, a matrix of Gaussian rational numbers,
and an order of truncation. The test checks that the matrix has positive
Gram trace before treating its normalized Gram matrix as a state.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel Nonadditivity Entropy Channels
open RationalMatrix (Table matrix)
open Filter Topology

theorem strict_limit_test {x y : ℝ} {u : ℕ → ℝ} (hx : 0 ≤ x)
    (hu : ∀ k, u k ≤ y) (ht : Tendsto u atTop (𝓝 y)) :
    x * Real.log 2 < y ↔ ∃ k, x * logUpper k < u k := by
  constructor
  · intro h
    have hd := ht.sub ((tendsto_const_nhds (x := x)).mul logUpper_tendsto)
    obtain ⟨k,hk⟩ := (hd.eventually_const_lt (sub_pos.mpr h)).exists
    exact ⟨k, sub_pos.mp hk⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (log_le_logUpper k) hx) (hk.trans_le (hu k))

theorem price_named {α : Type} [Primcodable α] (r : ℚ) {n k : α → ℕ}
    (hn : Computable n) (hk : Computable k) :
    Named fun a => (r : ℝ) * (↑(n a + 1 : ℕ) : ℝ) * logUpper (k a) := by
  obtain ⟨z,hz⟩ := Fraction.rat_surjective r
  have hr : Named (fun _ : α => (r : ℝ)) :=
    ⟨_, Computable.const z, fun _ => by rw [Fraction.val, hz]⟩
  exact (hr.mul (Named.nat (Computable.succ.comp hn))).mul (logUpper_named.comp hk)

def quantumTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : Table × ℕ) : Prop :=
  0 < (Evaluate.mass (s.1,w.1)).val ∧
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 <
      lower s (Evaluate.normalize (s.1,w.1)) w.2

theorem quantumTest_computable (r : ℚ) :
    ComputablePred (fun z : MatrixCode × ℕ × Table × ℕ =>
      quantumTest r z.1 z.2.1 z.2.2) := by
  let X := MatrixCode × ℕ × Table × ℕ
  have hs : Computable (fun z : X => z.1) := Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hA := (Computable.fst.comp hs).pair (Computable.fst.comp hw)
  have hk := Computable.snd.comp hw
  have hm : Named (fun z : X => (Evaluate.mass (z.1.1,z.2.2.1)).val) :=
    ⟨_, Evaluate.mass_rec.to_comp.comp hA, fun _ => rfl⟩
  have h0 : Named (fun _ : X => (0:ℝ)) := by simpa using Named.const (α := X) 0
  exact search_and (h0.lt hm) ((price_named r hn hk).lt
    (lower_named hs (Evaluate.normalize_rec.to_comp.comp hA) hk))

theorem quantumTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.q 0 ↔ ∃ w, quantumTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [lt_q_iff, zero_add, Nat.cast_one, mul_one]
  change (∃ ρ, x * Real.log 2 < coherent T.kraus ρ) ↔ _
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨A,σ,hA,ht⟩ := exists_rational_gram_states ρ
    obtain ⟨j,hj⟩ := ((coherent_tendsto T.kraus ht).eventually_const_lt hρ).exists
    obtain ⟨t,ht'⟩ := (RationalMatrix.table_iff _).mpr (hA j).1
    have hm : (σ j).matrix = matrix T.input (Evaluate.normalize (T.input,t)) := by
      rw [Evaluate.matrix_normalize, ht']
      exact (hA j).2.2.1
    obtain ⟨k,hk⟩ := (strict_limit_test hx (fun i => (coherent_enclosure he hm i).1)
      (coherent_limits he hm).1).mp hj
    refine ⟨(t,k), ?_⟩
    simp only [quantumTest, he.dims.1, Evaluate.val_mass, ht']
    exact ⟨(hA j).2.1, hk⟩
  · rintro ⟨⟨t,k⟩, hw⟩
    simp only [quantumTest, he.dims.1, Evaluate.val_mass] at hw
    let ρ := gramState (matrix T.input t) hw.1
    have hm : ρ.matrix = matrix T.input (Evaluate.normalize (T.input,t)) :=
      (Evaluate.matrix_normalize T.input t).symm
    exact ⟨ρ, (strict_limit_test hx (fun i => (coherent_enclosure he hm i).1)
      (coherent_limits he hm).1).mpr ⟨k, hw.2⟩⟩

/-- Semidecision for the strict quantum threshold, on every valid input code. -/
theorem recognizable_quantum (r : ℚ) (hr : 0 ≤ r) :
    RecognizableOn unrestricted (fun T => (r : ℝ) < T.Q) :=
  block_search _ (fun n T => (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.q 0)
    (quantumTest r) (quantumTest_computable r) (fun T => quantum_blocks T r)
    (fun _ _ n h => quantumTest_iff h hr n)

end CapacityPositivity
end
end

/- Positivity.PrivateSearch -/
section
/-!
# Recognition of strict lower bounds on private capacity

The search uses one ensemble code and one truncation order. A lower bound
on coherent information at the mean input is reduced by a weighted sum of
upper bounds at the signals. The validity check certifies the nonnegative
weights needed to preserve the direction of the inequalities.
-/

noncomputable section
namespace CapacityPositivity
open Noncomputability Noncomputability.Channel Nonadditivity Entropy
open RationalMatrix (matrix)
open EnsembleCode
open Filter Topology

/-- Lower bound on the private difference for a valid ensemble. -/
def privateLower (s : MatrixCode) (c : EnsembleCode.Code) (k : ℕ) : ℝ :=
  lower s (average s.1 c) k -
    ∑ i : Fin c.length, (c.get i).1.val * upper s (Evaluate.normalize (s.1, (c.get i).2)) k

theorem privateLower_named {α : Type} [Primcodable α]
    {s : α → MatrixCode} {c : α → EnsembleCode.Code} {k : α → ℕ}
    (hs : Computable s) (hc : Computable c) (hk : Computable k) :
    Named fun a => privateLower (s a) (c a) (k a) := by
  have hd := Computable.fst.comp hs
  have hm := lower_named hs (average_rec.to_comp.comp hd hc) hk
  have hi : Computable (fun z : α × ℕ => item (c z.1) z.2) :=
    item_rec.to_comp.comp (hc.comp Computable.fst) Computable.snd
  have hp : Named (fun z : α × ℕ => (item (c z.1) z.2).1.val) :=
    ⟨_, Computable.fst.comp hi, fun _ => rfl⟩
  have ht := Evaluate.normalize_rec.to_comp.comp
    ((hd.comp Computable.fst).pair (Computable.snd.comp hi))
  have hu := upper_named (hs.comp Computable.fst) ht (hk.comp Computable.fst)
  have hsum := Named.finSum (Primrec.list_length.to_comp.comp hc) (hp.mul hu)
  simpa only [privateLower, item_get] using hm.sub hsum

/-- An exact finite test on the supplied Choi table and the coded ensemble. -/
def privateTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : EnsembleCode.Code × ℕ) : Prop :=
  Valid s.1 w.1 ∧ (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 < privateLower s w.1 w.2

theorem privateTest_computable (r : ℚ) :
    ComputablePred (fun z : MatrixCode × ℕ × EnsembleCode.Code × ℕ =>
      privateTest r z.1 z.2.1 z.2.2) := by
  let X := MatrixCode × ℕ × EnsembleCode.Code × ℕ
  have hs : Primrec (fun z : X => z.1) := Primrec.fst
  have hn : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
  have hw : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
  have hc := Primrec.fst.comp hw
  have hk := (Primrec.snd.comp hw).to_comp
  have hv := (valid_rec.comp (Primrec.fst.comp hs) hc).computablePred
  exact search_and hv ((price_named r hn.to_comp hk).lt (privateLower_named hs.to_comp hc.to_comp hk))

private theorem private_limit_test {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {x : ℝ} (hx : 0 ≤ x) {c : EnsembleCode.Code} (hc : Valid T.input c)
    {σ : Fin c.length → DensityMatrix (Fin T.input)} {ρ : DensityMatrix (Fin T.input)}
    (hσ : ∀ i, (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2)))
    (hρ : ρ.matrix = matrix T.input (average T.input c)) :
    x * Real.log 2 < coherent T.kraus ρ - ∑ i, (c.get i).1.val * coherent T.kraus (σ i) ↔
      ∃ k, x * logUpper k < privateLower s c k := by
  apply strict_limit_test hx
  · intro k
    rw [privateLower, he.dims.1]
    refine sub_le_sub (coherent_enclosure he hρ k).1 (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (coherent_enclosure he (hσ i) k).2 (hc.1 _ (c.get_mem i)).1
  · unfold privateLower
    rw [he.dims.1]
    refine (coherent_limits he hρ).1.sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
    exact tendsto_const_nhds.mul (coherent_limits he (hσ i)).2

/-- The test succeeds at some truncation order exactly for a strict block witness. -/
theorem privateTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.p 0 ↔ ∃ w, privateTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [lt_p_iff, zero_add, Nat.cast_one, mul_one]
  change (∃ e, x * Real.log 2 < privateDifference T.kraus e) ↔ _
  rw [private_code_iff]
  constructor
  · rintro ⟨c, σ, ρ, hc, hσ, hρ, h⟩
    obtain ⟨k, hk⟩ := (private_limit_test he hx hc hσ hρ).mp h
    exact ⟨(c,k), by simpa only [he.dims.1] using hc, hk⟩
  · rintro ⟨⟨c,k⟩, hw⟩
    have hc : Valid T.input c := by simpa only [he.dims.1] using hw.1
    obtain ⟨σ, ρ, hσ, hρ⟩ := valid_states hc
    exact ⟨c, σ, ρ, hc, hσ, hρ, (private_limit_test he hx hc hσ hρ).mpr ⟨k, hw.2⟩⟩

/-- Semidecision of a strict private threshold on every valid channel description. -/
theorem recognizable_private (r : ℚ) (hr : 0 ≤ r) :
    RecognizableOn unrestricted (fun T => (r : ℝ) < T.P) :=
  block_search _ (fun n T => (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.p 0)
    (privateTest r) (privateTest_computable r) (fun T => private_blocks T r)
    (fun _ _ n h => privateTest_iff h hr n)

end CapacityPositivity
end
end

/- Advances.Threshold.Search -/
section
/-!
# Enumerating strict quantum and private thresholds

Uniform comparisons of the encoded threshold use the same block
witnesses as in the fixed-threshold tests.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity
open CapacityPositivity.RationalMatrix (Table)

namespace Threshold

theorem price {α : Type} [Primcodable α] {r : α → Fraction} {n k : α → ℕ}
    (hr : Computable r) (hn : Computable n) (hk : Computable k) :
    Named fun a => (r a).val * (↑(n a + 1 : ℕ) : ℝ) * logUpper (k a) := by
  have h : Named fun a => (r a).val := ⟨_, hr, fun _ => rfl⟩
  exact (h.mul (Named.nat (Computable.succ.comp hn))).mul (logUpper_named.comp hk)

theorem ensemble_test (f : MatrixCode → EnsembleCode.Code → ℕ → ℝ)
    (hf : ∀ {α : Type} [Primcodable α] {s : α → MatrixCode}
      {c : α → EnsembleCode.Code} {k : α → ℕ},
      Computable s → Computable c → Computable k → Named fun z => f (s z) (c z) (k z)) :
    ComputablePred (fun z : Instance (EnsembleCode.Code × ℕ) =>
      EnsembleCode.Valid z.1.1.1 z.2.2.1 ∧
      z.1.2.val * (↑(z.2.1+1 : ℕ) : ℝ) * logUpper z.2.2.2 < f z.1.1 z.2.2.1 z.2.2.2) := by
  let X := Instance (EnsembleCode.Code × ℕ)
  have hs : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Computable (fun z : X => z.1.2) := Computable.snd.comp Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
  have hc := Primrec.fst.comp hw
  have hk := (Primrec.snd.comp hw).to_comp
  have hv := (EnsembleCode.valid_rec.comp (Primrec.fst.comp hs) hc).computablePred
  exact search_and hv ((price hr hn hk).lt (hf hs.to_comp hc.to_comp hk))

private theorem quantum_test :
    ComputablePred (fun z : Instance (Table × ℕ) =>
      quantumTest z.1.2.rat z.1.1 z.2.1 z.2.2) := by
  let X := Instance (Table × ℕ)
  have hs : Computable (fun z : X => z.1.1) := Computable.fst.comp Computable.fst
  have hr : Computable (fun z : X => z.1.2) := Computable.snd.comp Computable.fst
  have hn : Computable (fun z : X => z.2.1) := Computable.fst.comp Computable.snd
  have hw : Computable (fun z : X => z.2.2) := Computable.snd.comp Computable.snd
  have hA := (Computable.fst.comp hs).pair (Computable.fst.comp hw)
  have hk := Computable.snd.comp hw
  have hm : Named (fun z : X => (Evaluate.mass (z.1.1.1,z.2.2.1)).val) :=
    ⟨_, Evaluate.mass_rec.to_comp.comp hA, fun _ => rfl⟩
  have h0 : Named (fun _ : X => (0:ℝ)) := by simpa using Named.const (α := X) 0
  exact search_and (h0.lt hm) ((price hr hn hk).lt
    (lower_named hs (Evaluate.normalize_rec.to_comp.comp hA) hk))

end Threshold

theorem quantum_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.Q :=
  Threshold.capacity Channel.Q (fun T => T.q 0) quantumTest Threshold.quantum_test
    (fun T => (T.q_nonneg 0).trans (T.q_le_Q 0)) quantum_blocks
    (fun _ _ h _ hr => quantumTest_iff h hr)

theorem private_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.P :=
  Threshold.capacity Channel.P (fun T => T.p 0) privateTest
    (Threshold.ensemble_test privateLower privateLower_named)
    (fun T => (T.q_nonneg 0).trans ((T.q_le_Q 0).trans T.Q_le_P)) private_blocks
    (fun _ _ h _ hr => privateTest_iff h hr)

end Noncomputability.Advances
end
end

/- Advances.Threshold.Classical -/
section
/-!
# Rational lower tests for Holevo information

Use a lower entropy estimate for the mean output, and upper entropy
estimates for the individual outputs of the very same ensemble.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity Nonadditivity Entropy
open CapacityPositivity.RationalMatrix (matrix)
open CapacityPositivity.EnsembleCode
open Filter Topology

namespace Threshold

def classicalLower (s : MatrixCode) (c : EnsembleCode.Code) (k : ℕ) : ℝ :=
  outputLower s (average s.1 c) k -
    ∑ i : Fin c.length, (c.get i).1.val * outputUpper s (Evaluate.normalize (s.1, (c.get i).2)) k

theorem classicalLower_named {α : Type} [Primcodable α]
    {s : α → MatrixCode} {c : α → EnsembleCode.Code} {k : α → ℕ}
    (hs : Computable s) (hc : Computable c) (hk : Computable k) :
    Named fun a => classicalLower (s a) (c a) (k a) := by
  have hd := Computable.fst.comp hs
  have hm := outputLower_named hs (average_rec.to_comp.comp hd hc) hk
  have hi : Computable (fun z : α × ℕ => item (c z.1) z.2) :=
    item_rec.to_comp.comp (hc.comp Computable.fst) Computable.snd
  have hp : Named (fun z : α × ℕ => (item (c z.1) z.2).1.val) :=
    ⟨_, Computable.fst.comp hi, fun _ => rfl⟩
  have ht := Evaluate.normalize_rec.to_comp.comp
    ((hd.comp Computable.fst).pair (Computable.snd.comp hi))
  have hu := outputUpper_named (hs.comp Computable.fst) ht (hk.comp Computable.fst)
  have hsum := Named.finSum (Primrec.list_length.to_comp.comp hc) (hp.mul hu)
  simpa only [classicalLower, item_get] using hm.sub hsum

def classicalTest (r : ℚ) (s : MatrixCode) (n : ℕ) (w : EnsembleCode.Code × ℕ) : Prop :=
  Valid s.1 w.1 ∧ (r : ℝ) * (↑(n+1 : ℕ) : ℝ) * logUpper w.2 < classicalLower s w.1 w.2

private theorem classical_limit_test {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {x : ℝ} (hx : 0 ≤ x) {c : EnsembleCode.Code} (hc : Valid T.input c)
    {σ : Fin c.length → DensityMatrix (Fin T.input)} {ρ : DensityMatrix (Fin T.input)}
    (hσ : ∀ i, (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2)))
    (hρ : ρ.matrix = matrix T.input (average T.input c)) :
    x * Real.log 2 < (T.kraus.output ρ).vonNeumann -
      ∑ i, (c.get i).1.val * (T.kraus.output (σ i)).vonNeumann ↔
      ∃ k, x * logUpper k < classicalLower s c k := by
  apply strict_limit_test hx
  · intro k
    rw [classicalLower, he.dims.1]
    refine sub_le_sub (output_bounds he hρ k).1 (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul_of_nonneg_left (output_bounds he (hσ i) k).2 (hc.1 _ (c.get_mem i)).1
  · unfold classicalLower
    rw [he.dims.1]
    refine (output_limits he hρ).1.sub (tendsto_finsetSum Finset.univ fun i _ => ?_)
    exact tendsto_const_nhds.mul (output_limits he (hσ i)).2

theorem classicalTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < T.c 0 ↔ ∃ w, classicalTest r s n w := by
  let x := (r : ℝ) * (↑(n+1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  rw [code_iff]
  constructor
  · rintro ⟨c,σ,ρ,hc,hσ,hρ,h⟩
    obtain ⟨k,hk⟩ := (classical_limit_test he hx hc hσ hρ).mp h
    exact ⟨(c,k), by simpa only [he.dims.1] using hc, hk⟩
  · rintro ⟨⟨c,k⟩,hw⟩
    have hc : Valid T.input c := by simpa only [he.dims.1] using hw.1
    obtain ⟨σ,ρ,hσ,hρ⟩ := valid_states hc
    exact ⟨c,σ,ρ,hc,hσ,hρ, (classical_limit_test he hx hc hσ hρ).mpr ⟨k,hw.2⟩⟩

end Threshold

theorem classical_cut :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < T.C :=
  Threshold.capacity Channel.C (fun T => T.c 0) Threshold.classicalTest
    (Threshold.ensemble_test Threshold.classicalLower Threshold.classicalLower_named)
    (fun T => (T.q_nonneg 0).trans ((T.q_le_Q 0).trans (T.Q_le_P.trans T.P_le_C)))
    Threshold.classical_blocks (fun _ _ h _ hr => Threshold.classicalTest_iff h hr)

end Noncomputability.Advances
end
end

/- Advances.Threshold.Unique -/
section
/-!
# Independence from the chosen Kraus representation

A single predicate on a matrix code and a rational threshold cannot
represent two different cuts. This applies to all rational thresholds,
including the noncanonical encodings of each rational.
-/

namespace Noncomputability.Advances

private theorem separating_fraction {x y : ℝ} (h : x < y) :
    ∃ r : Fraction, x < r.val ∧ r.val < y := by
  obtain ⟨q,hx,hy⟩ := exists_rat_btwn h
  obtain ⟨r,rfl⟩ := Fraction.rat_surjective q
  exact ⟨r,hx,hy⟩

theorem lower_cut_unique {F : Channel → ℝ}
    (cut : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < F T)
    {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    F T = F U := by
  obtain ⟨p,_,h⟩ := cut
  have same (r : Fraction) : r.val < F T ↔ r.val < F U :=
    (h _ _ hT r).symm.trans (h _ _ hU r)
  rcases lt_trichotomy (F T) (F U) with hlt | heq | hgt
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hlt
    exact (hr.not_ge ((same r).mpr hr').le).elim
  · exact heq
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hgt
    exact (hr.not_ge ((same r).mp hr').le).elim

theorem upper_cut_unique {F : Channel → ℝ}
    (cut : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ F T < r.val)
    {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    F T = F U := by
  obtain ⟨p,_,h⟩ := cut
  have same (r : Fraction) : F T < r.val ↔ F U < r.val :=
    (h _ _ hT r).symm.trans (h _ _ hU r)
  rcases lt_trichotomy (F T) (F U) with hlt | heq | hgt
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hlt
    exact (hr'.not_ge ((same r).mp hr).le).elim
  · exact heq
  · obtain ⟨r,hr,hr'⟩ := separating_fraction hgt
    exact (hr'.not_ge ((same r).mpr hr).le).elim

end Noncomputability.Advances
end

/- Advances.Threshold.Cuts -/
section
/-!
# Uniform strict threshold searches

The four entry points are `Noncomputability.Advances.quantum_cut`,
`private_cut`, `classical_cut`, and `entropy_cut`. Each uses one
recursively enumerable predicate on pairs of channel and rational codes.
-/

namespace Noncomputability.Advances

/-- A shared rational Choi description fixes all four rates, even when
the two channels have different environment dimensions. -/
theorem rates_unique {s : MatrixCode} {T U : Channel} (hT : Encodes s T) (hU : Encodes s U) :
    T.Q = U.Q ∧ T.P = U.P ∧ T.C = U.C ∧ T.hInf = U.hInf :=
  ⟨lower_cut_unique (F := Channel.Q) quantum_cut hT hU,
    lower_cut_unique (F := Channel.P) private_cut hT hU,
    lower_cut_unique (F := Channel.C) classical_cut hT hU,
    upper_cut_unique (F := Channel.hInf) entropy_cut hT hU⟩

end Noncomputability.Advances
end


/- Advances.Oracle.Upper -/
section
/-! # Computing a real by asking the halting oracle about a rational grid -/
namespace Noncomputability.Advances
open Nat.Partrec Nat.Partrec.Code Encodable

/-- Compile a uniform semidecision procedure into programs with input zero. -/
theorem query_compiler {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ q : α → Code, Computable q ∧ ∀ a, ((q a).eval 0).Dom ↔ p a := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  refine ⟨fun a => Code.comp c (Code.const (encode a)),
    primrec₂_comp.to_comp.comp (Computable.const c) (primrec_const.to_comp.comp Computable.encode), ?_⟩
  intro a
  have e : (Code.comp c (Code.const (encode a))).eval 0 = c.eval (encode a) := by
    simp only [eval, eval_const]
    exact Part.bind_some _ (fun n => c.eval n)
  rw [e, hc]
  simp [Part.dom_iff_mem, Part.mem_assert_iff]

/-- Stop at the first grid point weakly above the target for a lower cut,
or strictly above it for an upper cut. No equality test on reals is needed. -/
theorem halting_grid {F : Channel → ℝ} (hF : ∀ T, 0 ≤ F T) (b : Bool)
    {p : MatrixCode × Fraction → Prop} (hp : REPred p)
    (cut : ∀ s T, Encodes s T → ∀ r : Fraction,
      p (s,r) ↔ if b then F T < r.val else r.val < F T) :
    HaltingApproximates F := by
  obtain ⟨q,hq,ok⟩ := query_compiler hp
  let ask := fun a : MatrixCode × ℕ × ℕ => q (a.1,a.2.2,0,a.2.1)
  refine ⟨ask, hq.comp (Computable.fst.pair ((Computable.snd.comp Computable.snd).pair
    ((Computable.const 0).pair (Computable.fst.comp Computable.snd)))), b, ?_⟩
  intro s T hs n
  have dn : 0 < (n : ℝ) + 1 := by positivity
  let stop (j : ℕ) := ((ask (s,n,j)).eval 0).Dom ↔ b = true
  have bounds (j : ℕ) :
      (stop j → F T ≤ (j : ℝ) / (n + 1)) ∧
      (¬stop j → (j : ℝ) / (n + 1) ≤ F T) := by
    simp only [stop, ask, ok, cut s T hs, Fraction.val_eq, Nat.cast_zero, sub_zero]
    cases b <;> simp <;> exact le_of_lt
  classical
  have exists_stop : ∃ j, stop j := by
    obtain ⟨j,hj⟩ := exists_nat_gt (F T * (n + 1))
    exact ⟨j, by_contra fun h => hj.not_ge ((div_le_iff₀ dn).mp ((bounds j).2 h))⟩
  let k := Nat.find exists_stop
  have last : stop k := Nat.find_spec exists_stop
  have prev : ∀ j < k, ¬stop j := fun _ h => Nat.find_min exists_stop h
  refine ⟨k,prev,last,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((bounds k).1 last))]
  cases hk : k with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    linarith [hF T, show 0 < 1 / ((n : ℝ) + 1) by positivity]
  | succ j =>
    have h := (bounds j).2 (prev j (by omega))
    rw [Nat.cast_succ, add_div]
    linarith

end Noncomputability.Advances
end

/- Advances.Oracle.Positive -/
section
/-! # Arbitrary accuracy from a halting oracle -/
namespace Noncomputability.Advances

theorem upper_degree :
    HaltingApproximates Channel.Q ∧ HaltingApproximates Channel.P ∧
    HaltingApproximates Channel.C ∧ HaltingApproximates Channel.hInf := by
  have q (T : Channel) := (T.q_nonneg 0).trans (T.q_le_Q 0)
  obtain ⟨_, hq, cq⟩ := quantum_cut
  obtain ⟨_, hp, cp⟩ := private_cut
  obtain ⟨_, hc, cc⟩ := classical_cut
  obtain ⟨_, hh, ch⟩ := entropy_cut
  exact ⟨halting_grid q false hq cq,
    halting_grid (fun T => (q T).trans T.Q_le_P) false hp cp,
    halting_grid (fun T => (q T).trans (T.Q_le_P.trans T.P_le_C)) false hc cc,
    halting_grid Channel.hInf_nonneg true hh ch⟩

end Noncomputability.Advances
end

/- Advances.Oracle.Lower -/
section
/-! # A robust halting test from a sequence of separating thresholds -/

namespace Noncomputability.Advances
open Nat.Partrec Nat.Partrec.Code

/-- The score is large at every stage for halting machines. A nonhalting
machine has at least one low stage, without an effective stage bound. -/
def Margin (G : Channel → ℝ) (P : Channel → Prop) (e : ℝ) : Prop :=
  ∃ (M : Stage → Channel) (u : Stage → ℝ), Described M ∧ Named u ∧
    (∀ i, P (M i)) ∧
    (∀ c : Code, (c.eval 0).Dom → ∀ k, u (c,k) + e < G (M (c,k))) ∧
    (∀ c : Code, ¬(c.eval 0).Dom → ∃ k, G (M (c,k)) + e < u (c,k))

/-- One step of the dovetailed decision. The simulation only uses the
stage number. The other test depends on the current oracle answer. -/
def race (test : Stage × Fraction → Bool) (z : Stage × Fraction) : Option Bool :=
  if (evaln z.1.2 z.1.1 0).isSome then some true
  else if test z then some false else none

theorem race_computable {test : Stage × Fraction → Bool} (ht : Computable test) :
    Computable (race test) := by
  have h : Computable (fun z : Stage × Fraction => (evaln z.1.2 z.1.1 0).isSome) :=
    Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
      (((Computable.snd.comp Computable.fst).pair (Computable.fst.comp Computable.fst)).pair
        (Computable.const 0)))
  exact (Computable.cond h (Computable.const (some true))
    (Computable.cond ht (Computable.const (some false)) (Computable.const none))).of_eq
    fun z => by simp only [race, Bool.cond_eq_ite]

theorem margin_decides {F : Channel → ℝ} {P : Channel → Prop} {ε : ℚ}
    (g : ℝ → ℝ) (code : Named fun z : Stage × Fraction => g z.2.val)
    (dist : ∀ x y, |g x - g y| = |x - y|)
    (gap : Margin (fun T => g (F T)) P ε) :
    EstimatesDecideHalting F P ε := by
  obtain ⟨M,u,⟨s,hs,enc⟩,hu,hp,yes,no⟩ := gap
  obtain ⟨test,ht,eq⟩ := ComputablePred.computable_iff.mp (code.lt (hu.comp Computable.fst))
  have test_spec (z : Stage × Fraction) : test z = true ↔ g z.2.val < u z.1 := by
    change test z = true ↔ (fun w : Stage × Fraction => g w.2.val < u w.1) z
    rw [eq]
  refine ⟨M,s,race test,hs,race_computable ht,fun i => ⟨enc i,hp i⟩,?_⟩
  intro c a ha
  have err (k : ℕ) := abs_le.mp ((dist _ _).trans_le (ha k))
  have negative k (h : ¬ (c.eval 0).Dom) : (evaln k c 0).isSome = false := by
    apply Bool.eq_false_iff.mpr
    intro hk
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk
    exact h (Part.dom_iff_mem.mpr ⟨x,evaln_sound hx⟩)
  by_cases h : (c.eval 0).Dom
  · have high k : ¬ test ((c,k),a k) = true := by
      rw [test_spec]
      exact not_lt.mpr (by dsimp; linarith only [yes c h k,(err k).1])
    constructor
    · obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp h
      obtain ⟨k,hk⟩ := evaln_complete.mp hx
      have hit : (evaln k c 0).isSome := Option.isSome_iff_exists.mpr ⟨x,hk⟩
      exact ⟨k,true,by simp only [race,hit,if_true]⟩
    · intro k b hb
      simp only [race, if_neg (high k)] at hb
      split at hb
      · exact iff_of_true (Option.some.inj hb).symm h
      · contradiction
  · constructor
    · obtain ⟨k,hk⟩ := no c h
      have hit : test ((c,k),a k) = true :=
        (test_spec _).mpr (by dsimp; linarith only [hk,(err k).2])
      exact ⟨k,false,by simp [race,negative k h,hit]⟩
    · intro k b hb
      simp only [race,negative k h, Bool.false_eq_true, if_false] at hb
      split at hb
      · rw [← Option.some.inj hb]
        simp [h]
      · contradiction

end Noncomputability.Advances
end

/- Advances.Oracle.Separation -/
section
/-! # Computable query lists for the capacity and entropy oracles

Apply the sharing construction with a single copy. Its additive loss
can be absorbed in the unbounded entropy separation. No numerical
halting gap or uniform stage of onset is needed.
-/
noncomputable section
namespace Noncomputability.Advances
open Nat.Partrec Filter

theorem entropy_stages (tests : HardTests) (entropy : EntropyConstruction) :
    ∃ (N : Stage → Channel) (U : Stage → ℝ), Described N ∧ UnitApprox U ∧
      (∀ c : Code, (c.eval 0).Dom → ∀ k, (N (c,k)).hInf ≤ U (c,k)) ∧
      (∀ c : Code, ¬(c.eval 0).Dom → ∀ B : ℝ, ∃ k, U (c,k) + B < (N (c,k)).hInf) := by
  obtain ⟨T,desc,perfect⟩ := tests
  obtain ⟨N,U,x,hN,hu,hx,growth,bell,accounting⟩ := entropy T desc
  refine ⟨N,U,hN,hu,stage_separation T perfect N U (fun i => tau (x i)) ?_
    (fun c => tau_tendsto (growth c)) (fun i => (bell i).bound) ?_⟩
  · intro i
    have : 0 < x i := zero_lt_one.trans_le (hx i)
    unfold tau
    positivity
  · intro c
    obtain ⟨K,D,hK,hD,est⟩ := accounting c
    exact ⟨5*K, eventual_uniform_lower (fun k => N (c,k)) (T c)
      (fun k => x (c,k)) (fun k => U (c,k)) (growth c) K D hK hD est⟩

theorem entropy_margin (tests : HardTests) (entropy : EntropyConstruction) (e : ℝ) :
    Margin (fun T => -T.hInf) AllChannels e := by
  obtain ⟨N,U,hN,⟨u,hu,herr⟩,yes,no⟩ := entropy_stages tests entropy
  obtain ⟨b,hb⟩ := exists_nat_gt (e+1)
  refine ⟨N,_,hN,hu.neg.sub (Named.const b),fun _ => trivial,?_,?_⟩
  · intro c hc k
    linarith only [hb,yes c hc k,(abs_le.mp (herr (c,k))).1]
  · intro c hc
    obtain ⟨k,hk⟩ := no c hc (b+e+1)
    exact ⟨k, by linarith only [hk,(abs_le.mp (herr (c,k))).2]⟩

theorem capacity_margin (tests : HardTests) (entropy : EntropyConstruction)
    (share : SharingConstruction) (δ : ℚ) (hd : 0 < δ)
    (F : Channel → ℝ) (hf : ∀ T, T.Q ≤ F T ∧ F T ≤ T.C) (e : ℝ) :
    Margin F (CloseRates δ) e := by
  obtain ⟨N,U,hN,⟨u,hu,herr⟩,yes,no⟩ := entropy_stages tests entropy
  obtain ⟨W,A,hW,ha,hpromise,hi,_⟩ := (share N hN δ hd).interval F hf
  let base (i : Stage) : Trial := (i,0)
  have hb : Computable base := Computable.id.pair (Computable.const 0)
  have near (i : Stage) :
      A (base i) - F (W (base i)) ≤ (N i).hInf ∧
      (N i).hInf ≤ A (base i) - F (W (base i)) + δ := by
    simpa [base, Channel.hInf_power] using hi (base i)
  obtain ⟨d,hbig⟩ := exists_nat_gt (e+1)
  refine ⟨_,_,hW.comp hb, ((ha.comp hb).sub hu).sub (Named.const d),
    fun i => hpromise (base i),?_,?_⟩
  · intro c hc k
    linarith only [hbig,yes c hc k,(abs_le.mp (herr (c,k))).1,(near (c,k)).1]
  · intro c hc
    obtain ⟨k,hk⟩ := no c hc ((δ : ℝ) + d + e + 1)
    exact ⟨k, by linarith only [hk,(abs_le.mp (herr (c,k))).2,(near (c,k)).2]⟩

theorem capacity_decides (tests : HardTests) (entropy : EntropyConstruction)
    (share : SharingConstruction) (δ ε : ℚ) (hd : 0 < δ)
    (F : Channel → ℝ) (hf : ∀ T, T.Q ≤ F T ∧ F T ≤ T.C) :
    EstimatesDecideHalting F (CloseRates δ) ε :=
  margin_decides id ⟨_, Computable.snd, fun _ => rfl⟩ (fun _ _ => rfl)
    (capacity_margin tests entropy share δ hd F hf ε)

theorem entropy_decides (tests : HardTests) (entropy : EntropyConstruction) (ε : ℚ) :
    EstimatesDecideHalting Channel.hInf AllChannels ε := by
  have a : Named (fun z : Stage × Fraction => z.2.val) :=
    ⟨_, Computable.snd, fun _ => rfl⟩
  refine margin_decides (fun x => -x) a.neg ?_ (entropy_margin tests entropy ε)
  intro x y
  rw [neg_sub_neg, abs_sub_comm]

theorem capacity_threshold {F : Channel → ℝ} {P : Channel → Prop}
    (hp : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < F T)
    (gap : Margin F P 0) : CutDegree (fun T r => r < F T) P := by
  obtain ⟨M,u,⟨s,hs,enc⟩,⟨v,hv,hv'⟩,prom,yes,no⟩ := gap
  refine ⟨hp,M,_,hs.pair hv,fun i => ⟨enc i,prom i⟩,fun c => ⟨?_,?_⟩⟩
  · intro hc
    obtain ⟨k,hk⟩ := no c hc
    exact ⟨k, not_lt.mpr (by dsimp; rw [hv']; linarith)⟩
  · rintro ⟨k,hk⟩ hc
    apply hk
    dsimp
    rw [hv']
    simpa only [add_zero] using yes c hc k

theorem entropy_threshold
    (hp : ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ T.hInf < r.val)
    (gap : Margin (fun T => -T.hInf) AllChannels 0) :
    CutDegree (fun T r => T.hInf < r) AllChannels := by
  obtain ⟨M,u,⟨s,hs,enc⟩,hu,prom,yes,no⟩ := gap
  obtain ⟨v,hv,hv'⟩ := hu.neg
  refine ⟨hp,M,_,hs.pair hv,fun i => ⟨enc i,prom i⟩,fun c => ⟨?_,?_⟩⟩
  · intro hc
    obtain ⟨k,hk⟩ := no c hc
    exact ⟨k, not_lt.mpr (by dsimp; rw [hv']; linarith)⟩
  · rintro ⟨k,hk⟩ hc
    apply hk
    dsimp
    rw [hv']
    linarith only [yes c hc k]

end Noncomputability.Advances
end
end

/- Advances.Net.Lipschitz -/
section
/-! Uniform bounds and moduli for complex matrix polynomials on an input grid.
The same natural number bounds the size of each entry and its change divided
by the mesh parameter. No spectral gap or choice of eigenvectors is used. -/

noncomputable section
namespace Noncomputability.Advances.Net

open scoped Matrix

structure Control (ε : ℝ) (b : ℕ) (z w : ℂ) : Prop where
  left : ‖z‖ ≤ (b : ℝ)
  right : ‖w‖ ≤ (b : ℝ)
  diff : ‖z - w‖ ≤ (b : ℝ) * ε

namespace Control

variable {ε : ℝ} {a b : ℕ} {x y z w : ℂ}

theorem same (hε : 0 ≤ ε) (hx : ‖x‖ ≤ (a : ℝ)) : Control ε a x x :=
  ⟨hx, hx, by rw [sub_self, norm_zero]; positivity⟩

theorem star (h : Control ε a x y) : Control ε a (star x) (star y) :=
  ⟨by simpa only [norm_star] using h.left, by simpa only [norm_star] using h.right,
    by rw [← star_sub, norm_star]; exact h.diff⟩

theorem sub (h : Control ε a x y) (k : Control ε b z w) : Control ε (a+b) (x-z) (y-w) := by
  constructor
  · rw [Nat.cast_add]
    exact (norm_sub_le _ _).trans (add_le_add h.left k.left)
  · rw [Nat.cast_add]
    exact (norm_sub_le _ _).trans (add_le_add h.right k.right)
  · rw [sub_sub_sub_comm, Nat.cast_add, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add h.diff k.diff)

theorem mul (h : Control ε a x y) (k : Control ε b z w) :
    Control ε (2*a*b) (x*z) (y*w) := by
  have bd : (a : ℝ) * b ≤ (↑(2*a*b : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right b (by omega : a ≤ 2*a)
  constructor
  · rw [norm_mul]
    exact (mul_le_mul h.left k.left (norm_nonneg _) (by positivity)).trans bd
  · rw [norm_mul]
    exact (mul_le_mul h.right k.right (norm_nonneg _) (by positivity)).trans bd
  · calc
      ‖x*z-y*w‖ = ‖(x-y)*z+y*(z-w)‖ := by ring_nf
      _ ≤ ‖(x-y)*z‖ + ‖y*(z-w)‖ := norm_add_le _ _
      _ ≤ (a : ℝ) * ε * b + (a : ℝ) * (b * ε) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul h.diff k.left (norm_nonneg _) ((norm_nonneg _).trans h.diff))
          (mul_le_mul h.right k.diff (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

theorem sum {ι : Type*} [Fintype ι] {f g : ι → ℂ} (h : ∀ i, Control ε a (f i) (g i)) :
    Control ε (Fintype.card ι * a) (∑ i, f i) (∑ i, g i) := by
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul] using
      norm_sum_le_of_le (f := f) (n := fun _ => (a : ℝ)) Finset.univ (fun i _ => (h i).left)
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul] using
      norm_sum_le_of_le (f := g) (n := fun _ => (a : ℝ)) Finset.univ (fun i _ => (h i).right)
  · rw [← Finset.sum_sub_distrib]
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc] using
      norm_sum_le_of_le (f := fun i => f i - g i) (n := fun _ => (a : ℝ) * ε)
        Finset.univ (fun i _ => (h i).diff)

theorem re (h : Control ε a x y) : |x.re - y.re| ≤ (a : ℝ) * ε :=
  (Complex.abs_re_le_norm (x-y)).trans h.diff

end Control

variable {ε : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ℕ}
  {A B : Matrix ι ι ℂ}

/-- Entrywise bound for `A * (1-A)^k`. -/
def stepBound (n b : ℕ) := n * 2 * (1+b) + 1

theorem moment_control (hε : 0 ≤ ε) (h : ∀ i j, Control ε b (A i j) (B i j))
    (k : ℕ) (i j : ι) :
    Control ε (b * stepBound (Fintype.card ι) b ^ k)
      ((A * (1 - A)^k) i j) ((B * (1 - B)^k) i j) := by
  induction k generalizing j with
  | zero => simpa using h i j
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_apply, Matrix.mul_apply]
    have hc (t : ι) : Control ε (1+b) ((1 - A) t j) ((1 - B) t j) := by
      rw [Matrix.sub_apply, Matrix.sub_apply]
      exact (Control.same (a := 1) hε (by by_cases he : t = j <;> simp [Matrix.one_apply, he])).sub
        (h t j)
    have s := Control.sum fun t => (ih t).mul (hc t)
    have hle : Fintype.card ι * (2 * (b * stepBound (Fintype.card ι) b ^ k) * (1 + b)) ≤
        b * (stepBound (Fintype.card ι) b ^ k * stepBound (Fintype.card ι) b) := by
      nth_rw 3 [stepBound]
      exact Nat.le.intro (k := b * stepBound (Fintype.card ι) b ^ k) (by ring)
    exact ⟨s.left.trans (Nat.cast_le.mpr hle), s.right.trans (Nat.cast_le.mpr hle),
      s.diff.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hε)⟩

def polyBound (n b r : ℕ) := r * (n * (b * stepBound n b ^ r))

theorem polynomial_error (hε : 0 ≤ ε) (h : ∀ i j, Control ε b (A i j) (B i j)) (r : ℕ) :
    |(∑ k ∈ Finset.range r, (A * (1-A)^(k+1)).trace.re / ((k:ℝ)+1)) -
     (∑ k ∈ Finset.range r, (B * (1-B)^(k+1)).trace.re / ((k:ℝ)+1))| ≤
    (polyBound (Fintype.card ι) b r : ℝ) * ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let n := Fintype.card ι
  let c := n * (b * stepBound n b ^ r)
  have term (k : ℕ) (hk : k ∈ Finset.range r) :
      |(A * (1-A)^(k+1)).trace.re / ((k:ℝ)+1) -
        (B * (1-B)^(k+1)).trace.re / ((k:ℝ)+1)| ≤ (c : ℝ) * ε := by
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    have hl : n * (b * stepBound n b ^ (k+1)) ≤ c := Nat.mul_le_mul_left n
      (Nat.mul_le_mul_left b (pow_le_pow_right₀ (by unfold stepBound; omega) (Finset.mem_range.mp hk)))
    refine (div_le_self (abs_nonneg _) (by simp)).trans ?_
    exact (Control.sum (fun i => moment_control hε h (k+1) i i)).re.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hε)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, polyBound, c, n,
    Nat.cast_mul, mul_assoc] using Finset.sum_le_sum term

end Noncomputability.Advances.Net
end
end

/- Advances.Net.Bounds -/
section
/-! Entrywise estimates on Gram factors and Choi matrices.
The channel bounds do not depend on the size of the environment. -/

noncomputable section
namespace Noncomputability.Advances.Net

open Nonadditivity Entropy Channels
open scoped ComplexOrder MatrixOrder Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem trace_gram (A : Matrix ι κ ℂ) :
    (A * Aᴴ).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem row_energy {A : Matrix ι κ ℂ} (h : (A * Aᴴ).trace.re = 1) (i : ι) :
    (∑ j, ‖A i j‖ ^ 2) ≤ 1 := by
  rw [trace_gram] at h
  exact (Finset.single_le_sum (f := fun t => ∑ j, ‖A t j‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h

theorem factor_entry {A : Matrix ι κ ℂ} (h : (A * Aᴴ).trace.re = 1)
    (i : ι) (j : κ) : ‖A i j‖ ≤ 1 := by
  have hj : ‖A i j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun t => ‖A i t‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans (row_energy h i)
  nlinarith

theorem inner_bound {f g : κ → ℂ} (hf : (∑ i, ‖f i‖ ^ 2) ≤ 1)
    (hg : (∑ i, ‖g i‖ ^ 2) ≤ 1) : ‖∑ i, f i * star (g i)‖ ≤ 2 := by
  calc
    _ ≤ ∑ i, (‖f i‖ ^ 2 + ‖g i‖ ^ 2) := norm_sum_le_of_le _ fun i _ => by
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]
    _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith

section Density

variable [DecidableEq ι]

theorem factor (ρ : DensityMatrix ι) :
    ∃ A : Matrix ι ι ℂ, A * Aᴴ = ρ.matrix ∧ (A * Aᴴ).trace.re = 1 := by
  let X := CFC.sqrt ρ.matrix
  have hx : X * Xᴴ = ρ.matrix := by
    have hX : X.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian
    rw [hX.eq]
    exact CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg
  exact ⟨X, hx, by rw [hx, ρ.normalized]; rfl⟩

theorem density_entry (ρ : DensityMatrix ι) (i j : ι) : ‖ρ.matrix i j‖ ≤ 2 := by
  obtain ⟨A,ha,ht⟩ := factor ρ
  rw [← ha, Matrix.mul_apply]
  exact inner_bound (row_energy ht i) (row_energy ht j)

end Density

variable (T : Channel)

private theorem choi_dot (i j : Fin T.input) (x y : Fin T.output) :
    T.choi (i,x) (j,y) = ∑ e, T.kraus.kraus e x i * star (T.kraus.kraus e y j) := by
  rw [Channel.choi, Matrix.of_apply, KrausChannel.map, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

def column (i : Fin T.input) : Matrix (Fin T.output) (Fin T.env) ℂ :=
  Matrix.of fun x e => T.kraus.kraus e x i

theorem column_trace (i : Fin T.input) : (column T i * (column T i)ᴴ).trace.re = 1 := by
  have he : column T i * (column T i)ᴴ = T.kraus.map (Matrix.single i i 1) := by
    ext x y : 1
    rw [Matrix.mul_apply]
    exact (choi_dot T i i x y).symm
  rw [he, T.kraus.trace_map, Matrix.trace_single_eq_same]
  rfl

theorem choi_entry (i j : Fin T.input) (x y : Fin T.output) :
    ‖T.choi (i,x) (j,y)‖ ≤ 2 := by
  rw [choi_dot]
  exact inner_bound (row_energy (column_trace T i) x) (row_energy (column_trace T j) y)

theorem expansion (X : Matrix (Fin T.input) (Fin T.input) ℂ) (x y : Fin T.output) :
    T.kraus.map X x y = ∑ i, ∑ j, X i j * T.choi (i,x) (j,y) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    simp only [KrausChannel.map_add, Matrix.add_apply, hX, hY, add_mul, Finset.sum_add_distrib]
  | h_std_basis i j c =>
    have he : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, T.kraus.map_smul]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply, Channel.choi]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

end Noncomputability.Advances.Net
end
end

/- Advances.Net.ScalarGrid -/
section
/-! Primitive recursive box grids. Turning a real coordinate in [-1,1] into a
mesh point needs one rounding step. The approximation argument uses rounding
only to establish coverage. The program simply enumerates the grid. -/

namespace Noncomputability.Advances.Net

def points (m : ℕ) : List Fraction :=
  (List.range (2 * (m+1) + 1)).map fun a => (a,m+1,m)

def pixels (m : ℕ) : List (Fraction × Fraction) :=
  (points m).flatMap fun p => (points m).map fun q => (p,q)

def words {α : Type} (alphabet : List α) (n : ℕ) : List (List α) :=
  Nat.rec (motive := fun _ => List (List α)) [[]]
    (fun _ acc => alphabet.flatMap fun a => acc.map (List.cons a)) n

section Recursion

open Primrec

theorem points_rec : Primrec points :=
  list_map (list_range.comp (succ.comp (nat_mul.comp (const 2) succ)))
    (snd.pair ((succ.comp fst).pair fst)).to₂

theorem pixels_rec : Primrec pixels :=
  list_flatMap points_rec
    (list_map (points_rec.comp fst) ((snd.comp fst).pair snd).to₂).to₂

theorem words_rec {α : Type} [Primcodable α] : Primrec₂ (@words α) :=
  nat_rec (g := fun (A : List α) t => A.flatMap fun a => t.2.map (List.cons a)) (const [[]])
    (list_flatMap fst (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂

end Recursion

theorem words_mem {α : Type} {alphabet : List α} {n : ℕ} (f : Fin n → α)
    (h : ∀ i, f i ∈ alphabet) : List.ofFn f ∈ words alphabet n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    change List.ofFn f ∈ alphabet.flatMap fun a => (words alphabet n).map (List.cons a)
    rw [List.ofFn_succ, List.mem_flatMap]
    exact ⟨_, h 0, List.mem_map.mpr ⟨_, ih (fun i => f i.succ) (fun i => h i.succ), rfl⟩⟩

noncomputable def mesh (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem mesh_pos (m : ℕ) : 0 < mesh m := by unfold mesh; positivity

theorem mesh_le_one (m : ℕ) : mesh m ≤ 1 :=
  (div_le_one (by positivity : 0 < (m : ℝ)+1)).mpr (by simp)

theorem cover_real (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ q ∈ points m, |x - q.val| ≤ mesh m := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let r := (x+1) * ((m:ℝ)+1)
  have hr : 0 ≤ r := mul_nonneg (by linarith) (by positivity)
  have ht : (↑⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr
  have hb : ⌊r⌋₊ ≤ 2 * (m+1) := by
    have h : (↑⌊r⌋₊ : ℝ) ≤ 2 * ((m : ℝ)+1) :=
      ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact_mod_cast h
  refine ⟨(⌊r⌋₊, m+1, m), List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hb), rfl⟩, ?_⟩
  have hlt := Nat.lt_floor_add_one r
  rw [Fraction.val_eq, mesh, abs_le]
  simp only [Nat.cast_add, Nat.cast_one]
  constructor
  · rw [neg_div', le_sub_iff_add_le, ← add_div, div_le_iff₀ (by positivity)]
    unfold r at ht
    linarith
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    unfold r at hlt
    linarith

theorem cover_complex (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ p ∈ pixels m, Control (mesh m) 3 z ⟨p.1.val, p.2.val⟩ := by
  obtain ⟨a,ha,ea⟩ := cover_real m ((Complex.abs_re_le_norm z).trans hz)
  obtain ⟨b,hb,eb⟩ := cover_real m ((Complex.abs_im_le_norm z).trans hz)
  let w : ℂ := ⟨a.val, b.val⟩
  have hw : ‖z-w‖ ≤ mesh m + mesh m :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ea eb)
  refine ⟨(a,b), List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
    ?_, ?_, ?_⟩
  · norm_num
    linarith
  · change ‖w‖ ≤ (↑(3 : ℕ) : ℝ)
    have hh := norm_sub_le z (z-w)
    rw [sub_sub_cancel] at hh
    norm_num
    linarith [mesh_le_one m]
  · change ‖z-w‖ ≤ (↑(3 : ℕ) : ℝ) * mesh m
    norm_num
    linarith [mesh_pos m]

end Noncomputability.Advances.Net
end

/- Advances.Net.Gram -/
section
/-! A computable covering family for all density matrices. Round the square
root, then normalize its Gram matrix. Positive trace follows from the mesh
size. The normalization estimate uses bounds on the normalized state and
never divides a rounding error by a small eigenvalue. -/

namespace Noncomputability.Advances.Net

open Nonadditivity Entropy CapacityPositivity
open RationalMatrix (Table matrix)
open scoped Matrix

def tables (n m : ℕ) : List Table := words (words (pixels m) n) n

theorem tables_rec : Primrec₂ tables := by
  open Primrec in
    exact (words_rec.comp (words_rec.comp (pixels_rec.comp snd) fst) fst).to₂

theorem cover_factor {n : ℕ} (m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : (X * Xᴴ).trace.re = 1) :
    ∃ t ∈ tables n m, ∀ i j, Control (mesh m) 3 (X i j) (matrix n t i j) := by
  choose f hf he using fun i j => cover_complex m (factor_entry hX i j)
  refine ⟨List.ofFn fun i => List.ofFn (f i), words_mem _ (fun i => words_mem _ (hf i)), ?_⟩
  intro i j
  simpa only [RationalMatrix.matrix, Matrix.of_apply, RationalMatrix.entry,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, dif_pos, Option.getD_some,
    Fin.eta, RationalMatrix.eval] using he i j

def gramBound (n : ℕ) := n * (2*3*3)

def massBound (n : ℕ) := n * gramBound n

def stateBound (n : ℕ) := 2 + gramBound n + massBound n * 2

theorem gram_control {n m : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, Control (mesh m) 3 (X i j) (Y i j)) (i j : Fin n) :
    Control (mesh m) (gramBound n) ((X * Xᴴ) i j) ((Y * Yᴴ) i j) := by
  simpa only [gramBound, Fintype.card_fin, Matrix.mul_apply, Matrix.conjTranspose_apply] using
    Control.sum fun k => (h i k).mul (h j k).star

theorem mass_lt_one {n m : ℕ} (h : massBound n ≤ m) :
    (massBound n : ℝ) * mesh m < 1 := by
  rw [mesh, ← mul_div_assoc, mul_one, div_lt_one (by positivity)]
  exact lt_add_of_le_of_pos (Nat.cast_le.mpr h) zero_lt_one

theorem normalize_control {n m : ℕ} (ρ σ : DensityMatrix (Fin n))
    {t : ℝ} (ht : |1 - t| ≤ (massBound n : ℝ) * mesh m)
    (h : ∀ i j, ‖ρ.matrix i j - (t : ℂ) * σ.matrix i j‖ ≤ (gramBound n : ℝ) * mesh m)
    (i j : Fin n) :
    Control (mesh m) (stateBound n) (ρ.matrix i j) (σ.matrix i j) := by
  have hb : (2:ℝ) ≤ (stateBound n : ℝ) := by
    unfold stateBound
    push_cast
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨(density_entry ρ i j).trans hb, (density_entry σ i j).trans hb, ?_⟩
  have ht' : ‖(1:ℂ) - t‖ ≤ (massBound n : ℝ) * mesh m := by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using ht
  calc
    _ = ‖(ρ.matrix i j - (t : ℂ) * σ.matrix i j) - ((1 : ℂ) - t) * σ.matrix i j‖ := by ring_nf
    _ ≤ (gramBound n : ℝ) * mesh m + (massBound n : ℝ) * mesh m * 2 := by
      refine (norm_sub_le _ _).trans (add_le_add (h i j) ?_)
      rw [norm_mul]
      exact mul_le_mul ht' (density_entry σ i j) (norm_nonneg _) ((norm_nonneg _).trans ht')
    _ ≤ _ := by
      unfold stateBound
      push_cast
      linarith [mesh_pos m]

theorem cover_density {n m : ℕ} (hm : massBound n ≤ m) (ρ : DensityMatrix (Fin n)) :
    ∃ t ∈ tables n m, ∃ σ : DensityMatrix (Fin n),
      0 < (matrix n t * (matrix n t)ᴴ).trace.re ∧
      σ.matrix = ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) •
        (matrix n t * (matrix n t)ᴴ) ∧
      ∀ i j, Control (mesh m) (stateBound n) (ρ.matrix i j) (σ.matrix i j) := by
  obtain ⟨X,hX,htr⟩ := factor ρ
  obtain ⟨t,ht,h⟩ := cover_factor m X htr
  let Y := matrix n t
  have err : |1 - (Y * Yᴴ).trace.re| ≤ (massBound n : ℝ) * mesh m := by
    have h' : |(X * Xᴴ).trace.re - (Y * Yᴴ).trace.re| ≤
        (↑(Fintype.card (Fin n) * gramBound n) : ℝ) * mesh m :=
      (Control.sum fun i => gram_control h i i).re
    simpa only [htr, Fintype.card_fin, massBound] using h'
  have hy : 0 < (Y * Yᴴ).trace.re := by
    have := (abs_lt.mp (err.trans_lt (mass_lt_one hm))).2
    linarith
  let σ := gramState Y hy
  refine ⟨t,ht,σ,hy,rfl,normalize_control ρ σ err ?_⟩
  intro i j
  have recover : ((Y * Yᴴ).trace.re : ℂ) * σ.matrix i j = (Y * Yᴴ) i j := by
    change ((Y * Yᴴ).trace.re : ℂ) * (((((Y * Yᴴ).trace.re)⁻¹ : ℝ) : ℂ) •
      (Y * Yᴴ)) i j = _
    rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne'), one_mul]
  rw [recover, ← hX]
  exact (gram_control h i j).diff

end Noncomputability.Advances.Net
end

/- Advances.Net.Modulus -/
section
/-! A finite modulus for the coherent-information objective. Both polynomial
error bounds are computed from the input and output dimensions. The actual
environment can be arbitrarily large. -/

noncomputable section
namespace Noncomputability.Advances.Net

open Nonadditivity Entropy Channels CapacityPositivity Channel

/-- Input dimension n, output dimension d. -/
def receiverBound (n : ℕ) := n * (n * (2 * stateBound n * 2))

def jointBound (n : ℕ) := n * (2 * 2 * stateBound n)

def totalBound (n d r : ℕ) :=
  polyBound d (receiverBound n) r + polyBound (d*n) (jointBound n) r

def trunc (n d : ℕ) := 2 * (d + d*n)

def meshIndex (n d : ℕ) := massBound n + 2 * totalBound n d (trunc n d)

theorem mass_le_index (n d : ℕ) : massBound n ≤ meshIndex n d :=
  Nat.le_add_right _ _

theorem half_error (n d : ℕ) :
    (totalBound n d (trunc n d) : ℝ) * mesh (meshIndex n d) ≤ 1/2 := by
  have h : 2 * totalBound n d (trunc n d) ≤ meshIndex n d := Nat.le_add_left _ _
  rw [mesh, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  have hl : 2 * (totalBound n d (trunc n d) : ℝ) ≤ (meshIndex n d : ℝ) := by
    exact_mod_cast h
  linarith

variable (T : Channel)

def price (ρ : DensityMatrix (Fin T.input)) (r : ℕ) :=
  entropySum (T.kraus.output ρ).matrix r - entropySum (choiProduct T ρ.matrix) r

theorem control_price {ρ σ : DensityMatrix (Fin T.input)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, Control ε (stateBound T.input) (ρ.matrix i j) (σ.matrix i j)) (r : ℕ) :
    |price T ρ r - price T σ r| ≤ (totalBound T.input T.output r : ℝ) * ε := by
  have hchoi (i j : Fin T.input) (x y : Fin T.output) :=
    Control.same (a := 2) hε (show ‖T.choi (i,x) (j,y)‖ ≤ (↑(2:ℕ):ℝ) by
      simpa using choi_entry T i j x y)
  have hrecv (x y : Fin T.output) : Control ε (receiverBound T.input)
      ((T.kraus.output ρ).matrix x y) ((T.kraus.output σ).matrix x y) := by
    rw [KrausChannel.output_matrix, KrausChannel.output_matrix, expansion, expansion]
    simpa only [Fintype.card_fin, receiverBound] using
      Control.sum fun i => Control.sum fun j => (h i j).mul (hchoi i j x y)
  have hjoint (p q : Fin T.output × Fin T.input) : Control ε (jointBound T.input)
      (choiProduct T ρ.matrix p q) (choiProduct T σ.matrix p q) := by
    simpa only [choiProduct, Matrix.of_apply, Fintype.card_fin, jointBound] using
      Control.sum fun b => (hchoi p.2 b p.1 q.1).mul (h q.2 b)
  have hr := polynomial_error hε hrecv r
  have hj := polynomial_error hε hjoint r
  simp only [Fintype.card_prod, Fintype.card_fin] at hr hj
  rw [price, price, sub_sub_sub_comm, totalBound, Nat.cast_add, add_mul]
  exact (abs_sub _ _).trans (add_le_add hr hj)

theorem price_error (ρ : DensityMatrix (Fin T.input)) :
    |coherent T.kraus ρ - price T ρ (trunc T.input T.output)| ≤ 1/2 := by
  let r := trunc T.input T.output
  have hr := entropySum_bounds (T.kraus.output ρ) r
  rw [Fintype.card_fin] at hr
  have hj := complementary_bounds T ρ r
  dsimp only at hj
  have hc : (T.output : ℝ) / ((r : ℝ)+1) +
      (↑(T.output*T.input) : ℝ) / ((r : ℝ)+1) ≤ 1/2 := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    unfold r trunc
    push_cast
    linarith
  change |coherent T.kraus ρ - price T ρ r| ≤ _
  rw [coherent, price, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hr.1, abs_of_nonneg hj.1]
  exact (add_le_add hr.2 hj.2).trans hc

end Noncomputability.Advances.Net
end
end

/- Advances.Net.Program -/
section
/-! The finite search procedure. Evaluate the entropy polynomials on each
normalized, nonzero Gram factor. A zero table contributes zero to the maximum,
which is admissible because pure inputs have zero coherent information. -/

noncomputable section
namespace Noncomputability.Advances.Net
open CapacityPositivity
open RationalMatrix (Table)

def objective (s : MatrixCode) (t : Table) : Fraction :=
  let r := trunc s.1 s.2.1
  (RationalMatrix.entropySum (s.2.1, Evaluate.receiver s t) r).plus
    (RationalMatrix.entropySum (s.2.1 * s.1, Evaluate.joint s t) r).flip

def blank : Fraction := (0,0,0)

@[simp] theorem val_blank : blank.val = 0 := by simp [blank, Fraction.val_eq]

def score (s : MatrixCode) (t : Table) : Fraction :=
  if blank.val < (Evaluate.mass (s.1,t)).val then objective s (Evaluate.normalize (s.1,t))
  else blank

def larger (x y : Fraction) : Fraction := if x.val < y.val then y else x

theorem val_larger (x y : Fraction) : (larger x y).val = max x.val y.val := by
  unfold larger
  split
  · exact (max_eq_right (by assumption : x.val < y.val).le).symm
  · exact (max_eq_left (le_of_not_gt (by assumption))).symm

def best (s : MatrixCode) (xs : List Table) : Fraction :=
  xs.foldr (fun t a => larger (score s t) a) blank

def solve (s : MatrixCode) : Fraction :=
  best s (tables s.1 (meshIndex s.1 s.2.1))

theorem best_le {s : MatrixCode} {xs : List Table} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ t ∈ xs, (score s t).val ≤ a) : (best s xs).val ≤ a := by
  induction xs with
  | nil => exact val_blank.le.trans ha
  | cons t ts ih =>
    change (larger (score s t) (best s ts)).val ≤ a
    rw [val_larger]
    exact max_le (h t (by simp)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem le_best {s : MatrixCode} {xs : List Table} {t : Table} (ht : t ∈ xs) :
    (score s t).val ≤ (best s xs).val := by
  induction xs with
  | nil => simp at ht
  | cons u us ih =>
    change (score s t).val ≤ (larger (score s u) (best s us)).val
    rw [val_larger]
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

section Recursion
open Primrec

private theorem pow_rec : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem gramBound_rec : Primrec gramBound := nat_mul.comp .id (const (2*3*3))

theorem massBound_rec : Primrec massBound := nat_mul.comp .id gramBound_rec

theorem stateBound_rec : Primrec stateBound :=
  nat_add.comp (nat_add.comp (const 2) gramBound_rec) (nat_mul.comp massBound_rec (const 2))

theorem receiverBound_rec : Primrec receiverBound :=
  nat_mul.comp .id (nat_mul.comp .id (nat_mul.comp
    (nat_mul.comp (const 2) stateBound_rec) (const 2)))

theorem jointBound_rec : Primrec jointBound :=
  nat_mul.comp .id (nat_mul.comp (const (2*2)) stateBound_rec)

theorem stepBound_rec : Primrec₂ stepBound :=
  (nat_add.comp (nat_mul.comp (nat_mul.comp fst (const 2))
    (nat_add.comp (const 1) snd)) (const 1)).to₂

theorem polyBound_rec {α : Type} [Primcodable α] {n b r : α → ℕ}
    (hn : Primrec n) (hb : Primrec b) (hr : Primrec r) :
    Primrec fun x => polyBound (n x) (b x) (r x) :=
  nat_mul.comp hr (nat_mul.comp hn (nat_mul.comp hb (pow_rec.comp
    (stepBound_rec.comp hn hb) hr)))

theorem trunc_rec : Primrec₂ trunc :=
  (nat_mul.comp (const 2) (nat_add.comp snd (nat_mul.comp snd fst))).to₂

theorem meshIndex_rec : Primrec₂ meshIndex := by
  have r : Primrec fun p : ℕ × ℕ => trunc p.1 p.2 := trunc_rec.comp fst snd
  exact (nat_add.comp (massBound_rec.comp fst) (nat_mul.comp (const 2) (nat_add.comp
    (polyBound_rec snd (receiverBound_rec.comp fst) r)
    (polyBound_rec (nat_mul.comp snd fst) (jointBound_rec.comp fst) r)))).to₂

theorem objective_rec : Primrec₂ objective := by
  have n : Primrec fun p : MatrixCode × Table => p.1.1 := fst.comp fst
  have d : Primrec fun p : MatrixCode × Table => p.1.2.1 := fst.comp (snd.comp fst)
  have r := trunc_rec.comp n d
  exact (Fraction.plus_rec.comp (RationalMatrix.entropySum_rec.comp
    (d.pair (Evaluate.receiver_rec.comp fst snd)) r)
    (Fraction.flip_rec.comp (RationalMatrix.entropySum_rec.comp
      ((nat_mul.comp d n).pair (Evaluate.joint_rec.comp fst snd)) r))).to₂

theorem score_rec : Primrec₂ score := by
  have input : Primrec fun p : MatrixCode × Table => (p.1.1,p.2) := (fst.comp fst).pair snd
  exact (Primrec.ite (Fraction.lt_rec.comp (const blank) (Evaluate.mass_rec.comp input))
    (objective_rec.comp fst (Evaluate.normalize_rec.comp input)) (const blank)).to₂

theorem larger_rec : Primrec₂ larger :=
  (Primrec.ite (Fraction.lt_rec.comp fst snd) snd fst).to₂

theorem solve_rec : Primrec solve :=
  list_foldr (h := fun s v => larger (score s v.1) v.2)
    (tables_rec.comp fst (meshIndex_rec.comp fst (fst.comp snd))) (const blank)
    (larger_rec.comp (score_rec.comp fst (fst.comp snd)) (snd.comp snd)).to₂

end Recursion

end Noncomputability.Advances.Net
end
end


