-- Prove2me | Definitions.hex_f0.hex_9a.Def_QPCWitness
-- name    : QPCWitness
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:41:08.543732+00:00
-- url     : https://prove2.me/theorems/f09a8be2-6f77-584f-972a-10cfda5ed8be
-- title:
--   Transferring a comparison violation to coherent information
-- statement:
--   A finite memory ensemble with positive Holevo advantage yields positive coherent information with a half-erasure register. Conversely, an early positive private information value yields a comparison violation with an explicit bound on the memory dimension.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.ErasurePair, Positivity.PureLabels, Positivity.ErasureLift, Positivity.OneWitness, Positivity.Key.

import Definitions.hex_82.hex_b4.Def_QPCLift
import Definitions.hex_42.hex_9c.Def_QPCMemory
import Mathlib.Algebra.Group.Fin.Basic

/- Positivity.ErasurePair -/
section
/-!
# Two independent encoded erasures

The two disjoint single-excitation blocks retain each of the four possible
subsets of the memory with probability one quarter. The formulas here allow
an arbitrary joint input, including correlations between the two blocks.
-/

noncomputable section
namespace CapacityPositivity.Erasure

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open Telescoping

variable {I O K L F B E D G : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
  [Fintype B] [DecidableEq B] [Fintype E] [Fintype D] [DecidableEq D] [Fintype G]

def swapLast (I L F : Type) : (I × L) × F ≃ (I × F) × L where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def swapChannels (N : KrausChannel I O K) (P : KrausChannel L B E)
    (Q : KrausChannel F D G) :
    Relabel ((N.tensor P).tensor Q) ((N.tensor Q).tensor P) where
  input := swapLast _ _ _
  output := swapLast _ _ _
  env := swapLast _ _ _
  eq k b i := mul_right_comm (N.kraus k.1.1 b.1.1 i.1.1) (P.kraus k.1.2 b.1.2 i.1.2)
    (Q.kraus k.2 b.2 i.2)

omit [DecidableEq K] in
theorem swap_entropy (N : KrausChannel I O K) (P : KrausChannel L B E)
    (Q : KrausChannel F D G) (ρ : DensityMatrix ((I × L) × F)) :
    (((N.tensor P).tensor Q).output ρ).vonNeumann =
      (((N.tensor Q).tensor P).output (ρ.reindex (swapLast I L F))).vonNeumann :=
  ((swapChannels N P Q).entropy ρ).symm

/-- Sum of the output entropies for retaining neither memory, just the first,
just the second, or both. -/
def four (N : KrausChannel I O K) (ρ : DensityMatrix ((I × L) × F)) : ℝ :=
  (N.output (discardRight (discardRight ρ))).vonNeumann +
  ((N.tensor (keep L)).output (discardRight ρ)).vonNeumann +
  ((N.tensor (keep F)).output (discardRight (ρ.reindex (swapLast I L F)))).vonNeumann +
  (((N.tensor (keep L)).tensor (keep F)).output ρ).vonNeumann

omit [DecidableEq K] in
theorem output_pair (N : KrausChannel I O K) (n m : ℕ)
    (ρ : DensityMatrix ((I × Fin (n+1)) × Fin (m+1))) :
    (((N.tensor (encode n)).tensor (encode m)).output ρ).vonNeumann =
      2 * Real.log 2 + four N ρ / 4 := by
  rw [output_entropy, output_entropy N,
    swap_entropy N (encode n) (keep (Fin (m+1))), output_entropy,
    ← swap_entropy N (keep (Fin (n+1))) (keep (Fin (m+1))) ρ, four]
  ring

/-- Two independent half-erasures produce an equal average of the receiver
minus environment entropy differences with the same memory on both sides. -/
theorem coherent_pair (N : KrausChannel I O K) (n m : ℕ)
    (ρ : DensityMatrix ((I × Fin (n+1)) × Fin (m+1))) :
    coherent ((N.tensor (encode n)).tensor (encode m)) ρ =
      (four N ρ - four N.complementary ρ) / 4 := by
  have h : ((N.tensor (encode n)).tensor (encode m)).complementary =
      (N.complementary.tensor (encode n).complementary).tensor (encode m).complementary := rfl
  rw [coherent, h, encode_symmetric, encode_symmetric, output_pair, output_pair]
  ring

end CapacityPositivity.Erasure
end
end

/- Positivity.PureLabels -/
section
/-!
# One flagged purification for the four erasure outcomes

For each signal, put the columns of its positive square root in a
purifying register. Add a classical copy of the signal label to this
register. Tracing out the entire register recovers the average input.
Tracing out only the original memory gives the dephased label state.
When both memories survive, every branch is a pure input.
-/

noncomputable section
namespace CapacityPositivity.PureLabels

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles
open Telescoping
open scoped Matrix

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

private def array (s : Signals I) : Matrix (I × Fin s.size × I) (Fin s.size) ℂ :=
  Matrix.of fun p y => if p.2.1 = y then Split.columns s p.1 p.2 else 0

private theorem product (s : Signals I) (a b : I) (x y : Fin s.size) (f g : I) :
    (array s * (array s)ᴴ) (a,x,f) (b,y,g) =
      if x = y then Split.columns s a (x,f) * star (Split.columns s b (y,g)) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · by_cases h : x = y
    · subst y
      simp [array, Matrix.conjTranspose_apply]
    · simp [array, Matrix.conjTranspose_apply, h, Ne.symm h]
  · intro z _ hz
    simp [array, hz.symm]

private theorem marginal (s : Signals I) (a b : I) :
    ∑ p : Fin s.size × I, (array s * (array s)ᴴ) (a,p) (b,p) = s.average.matrix a b := by
  rw [← Split.columns_gram s, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  rintro ⟨x,f⟩ _
  rw [product, if_pos rfl, Matrix.conjTranspose_apply]

private theorem normalized (s : Signals I) : (array s * (array s)ᴴ).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, marginal]
  exact s.average.normalized

/-- A mixture of purifications with the signal label in the second register. -/
def state (s : Signals I) : DensityMatrix (I × Fin s.size × I) :=
  bipartiteLeft (array s) (normalized s)

theorem discard_state (s : Signals I) : discardRight (state s) = s.average :=
  DensityMatrix.ext (Matrix.ext (marginal s))

theorem discard_swap (s : Signals (I × L)) :
    discardRight ((state s).reindex (Erasure.swapLast I L _)) = Mask.dephase (Split.source s) := by
  apply DensityMatrix.ext
  ext ⟨i,x,f⟩ ⟨j,y,g⟩ : 1
  rw [discardRight_entry, Mask.dephase_entry]
  change (∑ l, (array s * (array s)ᴴ) ((i,l),x,f) ((j,l),y,g)) = _
  by_cases h : x = y
  · subst y
    simp only [product, if_true]
    simp only [Split.source, Split.other, bipartiteLeft, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Split.flip, Matrix.of_apply]
  · simp only [product, if_neg h, Finset.sum_const_zero]

private theorem root_norm (ρ : DensityMatrix I) :
    ∑ p : I × I, Complex.normSq (Split.root ρ p.1 p.2) = 1 := by
  have ht : (Split.root ρ * (Split.root ρ)ᴴ).trace.re = 1 := by
    rw [Split.root_gram, ρ.normalized, Complex.one_re]
  rw [Fintype.sum_prod_type, ← ht, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply]
  exact (congrArg Complex.re (Complex.mul_conj (Split.root ρ i j))).symm

private def purified (ρ : DensityMatrix I) : DensityMatrix (I × I) :=
  pureState (fun p => Split.root ρ p.1 p.2) (root_norm ρ)

private theorem discard_purified (ρ : DensityMatrix I) : discardRight (purified ρ) = ρ := by
  apply DensityMatrix.ext
  ext i j : 1
  rw [discardRight_entry, ← Split.root_gram ρ, Matrix.mul_apply]
  rfl

private theorem keep_environment (T : KrausChannel I O K) (ρ : DensityMatrix (I × L)) :
    ((T.tensor (keep L)).complementary.output ρ).vonNeumann =
      (T.complementary.output (discardRight ρ)).vonNeumann := by
  have eq : ∀ X, (T.tensor (keep L)).map X = (dataChannel T.complementary L).map X :=
    fun X => (dataChannel_map T.complementary L X).symm
  rw [complement_entropy_eq _ _ eq]
  exact congrArg DensityMatrix.vonNeumann
    (DensityMatrix.ext (dataChannel_complementary T.complementary L ρ.matrix))

private theorem branch_entropy (T : KrausChannel I O K) (ρ : DensityMatrix I) :
    ((T.tensor (keep I)).output (purified ρ)).vonNeumann =
      (T.complementary.output ρ).vonNeumann := by
  have hp : ((T.tensor (keep I)).output (purified ρ)).vonNeumann =
      ((T.tensor (keep I)).complementary.output (purified ρ)).vonNeumann :=
    (T.tensor (keep I)).pure_output_complementary_entropy_eq _ _
  rw [hp, keep_environment, discard_purified]

private theorem block (s : Signals I) (x : Fin s.size) (a b f g : I) :
    (state s).matrix (a,x,f) (b,x,g) =
      (s.weight x : ℂ) * (purified (s.state x)).matrix (a,f) (b,g) := by
  change (array s * (array s)ᴴ) _ _ = _
  rw [product, if_pos rfl]
  exact Split.scale_weight s x _ _

private theorem output_entropy (N : KrausChannel I O K) (s : Signals I) :
    ((N.tensor (keep (Fin s.size × I))).output (state s)).vonNeumann =
      shannon s.weight + ∑ x, s.weight x * (N.complementary.output (s.state x)).vonNeumann := by
  let e : O × (Fin s.size × I) ≃ Fin s.size × (O × I) :=
    ⟨fun p => (p.2.1,p.1,p.2.2), fun p => (p.2.1,p.1,p.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [← DensityMatrix.reindex_entropy _ e]
  simp_rw [← branch_entropy N]
  apply FlagEntropy.entropy_of_flags _ s.weight_nonneg s.weight_sum
    (fun x => (N.tensor (keep I)).output (purified (s.state x)))
  · rintro x ⟨b,f⟩ ⟨c,g⟩
    change (N.tensor (keep (Fin s.size × I))).map (state s).matrix (b,x,f) (c,x,g) =
      (s.weight x : ℂ) * (N.tensor (keep I)).map (purified (s.state x)).matrix (b,f) (c,g)
    have he : (state s).matrix.submatrix (fun a => (a,x,f)) (fun a => (a,x,g)) =
        (s.weight x : ℂ) • (purified (s.state x)).matrix.submatrix (fun a => (a,f)) (fun a => (a,g)) :=
      Matrix.ext fun a d => block s x a d f g
    rw [Split.map_entry, he, KrausChannel.map_smul, Matrix.smul_apply, smul_eq_mul,
      Split.map_entry]
  · rintro x y h ⟨b,f⟩ ⟨c,g⟩
    change (N.tensor (keep (Fin s.size × I))).map (state s).matrix (b,x,f) (c,y,g) = 0
    have he : (state s).matrix.submatrix (fun a => (a,x,f)) (fun a => (a,y,g)) = 0 := by
      ext a d : 1
      change (array s * (array s)ᴴ) (a,x,f) (d,y,g) = 0
      rw [product, if_neg h]
    rw [Split.map_entry, he, KrausChannel.map_zero, Matrix.zero_apply]

/-- Keeping both registers exposes the label and a pure signal. -/
theorem entropy (T : KrausChannel I O K) (s : Signals (I × L)) :
    (((T.tensor (keep L)).tensor (keep (Fin s.size × I × L))).output (state s)).vonNeumann =
      shannon s.weight + ∑ x, s.weight x *
        (T.complementary.output (discardRight (s.state x))).vonNeumann := by
  rw [output_entropy]
  simp_rw [keep_environment]

end CapacityPositivity.PureLabels
end
end

/- Positivity.ErasureLift -/
section
/-!
# From the four entropy terms to a block of the physical product channel

An input isometry changes the input state but leaves both channel outputs
unchanged. We apply this fact to the two disjoint codes, pad the unused
first-channel inputs with a pure state, and regroup the resulting powers.
-/

noncomputable section
namespace CapacityPositivity.Erasure

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels RegularizedHolevo
open Helper Telescoping
open scoped Matrix Kronecker

variable {I J O K L F B E D G : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]

/-- The channel on the smaller input is the restriction of the other
channel along the specified isometry, with identical Kraus labels. -/
structure Restriction (M : KrausChannel I O K) (N : KrausChannel J O K) where
  V : Matrix J I ℂ
  isometry : Vᴴ * V = 1
  eq : ∀ k, M.kraus k = N.kraus k * V

namespace Restriction
variable {M : KrausChannel I O K} {N : KrausChannel J O K}

def refl (M : KrausChannel I O K) : Restriction M M where
  V := 1
  isometry := by simp
  eq k := (Matrix.mul_one _).symm

def code (n : ℕ) : Restriction (encode n) (positiveTensorPower helper n) where
  V := encoder n
  isometry := encoder_isometry n
  eq _ := rfl

def tensor {P : KrausChannel L B E} {Q : KrausChannel F B E}
    (r : Restriction M N) (s : Restriction P Q) :
    Restriction (M.tensor P) (N.tensor Q) where
  V := r.V ⊗ₖ s.V
  isometry := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, r.isometry, s.isometry,
      Matrix.one_kronecker_one]
  eq k := by
    change M.kraus k.1 ⊗ₖ P.kraus k.2 =
      (N.kraus k.1 ⊗ₖ Q.kraus k.2) * (r.V ⊗ₖ s.V)
    rw [← Matrix.mul_kronecker_mul, r.eq, s.eq]

def compl (r : Restriction M N) : Restriction M.complementary N.complementary where
  V := r.V
  isometry := r.isometry
  eq b := by
    ext k i : 1
    change M.kraus k b i = _
    rw [r.eq, Matrix.mul_apply, Matrix.mul_apply]
    rfl

omit [DecidableEq K] in
theorem output_eq (r : Restriction M N) (ρ : DensityMatrix I) :
    N.output ((KrausChannel.isometryChannel r.V r.isometry).output ρ) = M.output ρ := by
  apply DensityMatrix.ext
  simp only [KrausChannel.output_matrix, KrausChannel.map, KrausChannel.isometryChannel,
    Fintype.sum_unique, r.eq, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem coherent_eq (r : Restriction M N) (ρ : DensityMatrix I) :
    coherent N ((KrausChannel.isometryChannel r.V r.isometry).output ρ) = coherent M ρ :=
  congrArg₂ (· - ·) (congrArg DensityMatrix.vonNeumann (r.output_eq ρ))
    (congrArg DensityMatrix.vonNeumann (r.compl.output_eq ρ))

end Restriction

private def same (N : KrausChannel I O K) : Relabel N N where
  input := Equiv.refl _
  output := Equiv.refl _
  env := Equiv.refl _
  eq _ _ _ := rfl

private def assoc (N : KrausChannel I O K) (P : KrausChannel L B E)
    (Q : KrausChannel F D G) :
    Relabel ((N.tensor P).tensor Q) (N.tensor (P.tensor Q)) where
  input := Equiv.prodAssoc _ _ _
  output := Equiv.prodAssoc _ _ _
  env := Equiv.prodAssoc _ _ _
  eq k b i := mul_assoc (N.kraus k.1.1 b.1.1 i.1.1) (P.kraus k.1.2 b.1.2 i.1.2)
    (Q.kraus k.2 b.2 i.2)

private def regroup (T : Channel) (n m : ℕ) :
    Relabel ((positiveTensorPower T.kraus (n+m)).tensor
      ((T.kraus.tensor (positiveTensorPower helper n)).tensor (positiveTensorPower helper m)))
      (positiveTensorPower (parallel T (asChannel helper)).kraus (n+m+1)) := by
  let t := positiveTensorPower T.kraus (n+m)
  let hs := ((assoc T.kraus (positiveTensorPower helper n) (positiveTensorPower helper m)).trans
    ((same T.kraus).tensor (Channel.split helper n m).symm))
  exact (((same t).tensor hs).trans (assoc t T.kraus (positiveTensorPower helper (n+m+1))).symm).trans
    (regroupParallel T (asChannel helper) (n+m+1)).symm

/-- A concrete physical witness for the two codes. Index `n+m+1` denotes
`n+m+2` uses, of which all but one first-channel inputs are pure padding. -/
theorem block_finite (T : Channel) (n m : ℕ)
    (ρ : DensityMatrix ((Fin T.input × Fin (n+1)) × Fin (m+1))) :
    ∃ σ, coherent (positiveTensorPower (parallel T (asChannel helper)).kraus (n+m+1)) σ =
      (four T.kraus ρ - four T.kraus.complementary ρ) / 4 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let P := positiveTensorPower T.kraus (n+m)
  let A := PositiveTensorIndex (Fin T.input) (n+m)
  let τ := eigenstate (maximallyMixed A) (Classical.arbitrary A)
  have hp : coherent P τ = 0 := sub_eq_zero.mpr (P.pure_output_complementary_entropy_eq _ _)
  let r := ((Restriction.refl T.kraus).tensor (Restriction.code n)).tensor (Restriction.code m)
  let ψ := (KrausChannel.isometryChannel r.V r.isometry).output ρ
  let e := regroup T n m
  refine ⟨(τ.tensor ψ).reindex e.input, ?_⟩
  rw [e.coherent_eq, coherent_product, hp, zero_add, r.coherent_eq, coherent_pair]

private def changeKeep (e : L ≃ B) : Relabel (keep L) (keep B) where
  input := e
  output := e
  env := Equiv.refl _
  eq k b i := by
    change (1 : Matrix L L ℂ) b i = (1 : Matrix B B ℂ) (e b) (e i)
    simp only [Matrix.one_apply, e.injective.eq_iff]

private theorem discard_reindex (ρ : DensityMatrix (I × L)) (e : I ≃ J) (u : L ≃ B) :
    discardRight (ρ.reindex (e.prodCongr u)) = (discardRight ρ).reindex e := by
  apply DensityMatrix.ext
  ext i j : 1
  exact u.symm.sum_comp (fun x => ρ.matrix (e.symm i, x) (e.symm j, x))

omit [DecidableEq K] in
theorem four_reindex (N : KrausChannel I O K) (ρ : DensityMatrix ((I × L) × F))
    (u : L ≃ B) (v : F ≃ D) :
    four N (ρ.reindex (((Equiv.refl I).prodCongr u).prodCongr v)) = four N ρ := by
  have swap :
      (ρ.reindex (((Equiv.refl I).prodCongr u).prodCongr v)).reindex (swapLast I B D) =
        (ρ.reindex (swapLast I L F)).reindex (((Equiv.refl I).prodCongr v).prodCongr u) :=
    DensityMatrix.ext rfl
  rw [four, four, swap, discard_reindex, discard_reindex, discard_reindex]
  let s := (same N).tensor (changeKeep u)
  let t := (same N).tensor (changeKeep v)
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ((same N).entropy _) (s.entropy _)) (t.entropy _))
    ((s.tensor (changeKeep v)).entropy ρ)

/-- Every input to the four-term formula is realized exactly on a physical
block whose length is the sum of the two memory dimensions. -/
theorem block_of_four (T : Channel) (ρ : DensityMatrix ((Fin T.input × L) × F)) :
    ∃ σ, coherent (positiveTensorPower (parallel T (asChannel helper)).kraus
      (Fintype.card L + Fintype.card F - 1)) σ =
      (four T.kraus ρ - four T.kraus.complementary ρ) / 4 := by
  obtain ⟨⟨⟨_,l⟩,f⟩⟩ := (FlagEntropy.toState ρ).nonempty
  have hl : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨l⟩
  have hf : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨f⟩
  let n := Fintype.card L - 1
  let m := Fintype.card F - 1
  let u : L ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by omega)
  let v : F ≃ Fin (m+1) := Fintype.equivFinOfCardEq (by omega)
  have h := block_finite T n m (ρ.reindex (((Equiv.refl _).prodCongr u).prodCongr v))
  rw [four_reindex, four_reindex,
    show n + m + 1 = Fintype.card L + Fintype.card F - 1 by omega] at h
  exact h

theorem positive_of_four (T : Channel) (ρ : DensityMatrix ((Fin T.input × L) × F))
    (h : four T.kraus.complementary ρ < four T.kraus ρ) :
    0 < (parallel T (asChannel helper)).Q := by
  obtain ⟨σ,hσ⟩ := block_of_four T ρ
  refine ((simultaneous_positive_iff _).mpr ⟨_, σ, ?_⟩).1
  rw [hσ]
  exact div_pos (sub_pos.mpr h) (by norm_num)

end CapacityPositivity.Erasure
end
end

/- Positivity.OneWitness -/
section
/-!
# The coherent information of the two encoded memory registers

For any ensemble on the input and a memory, the four-subset difference
is the sum of the conditional difference and the private difference of
the input marginal. If the latter input is independent of the label,
only the conditional term remains.
-/

noncomputable section
namespace CapacityPositivity.OneWitness
open Noncomputability Noncomputability.Channel
open Nonadditivity Channels Entropy StateEnsembles RegularizedHolevo
open Telescoping PureLabels ClassicalCopy Erasure
open CapacityPositivity.Helper

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

private theorem expand_four (N : KrausChannel I O K) (s : Signals (I × L)) :
    four N (state s) =
      (N.output (discardRight s.average)).vonNeumann +
      ((N.tensor (keep L)).output s.average).vonNeumann +
      (shannon s.weight + ∑ i, s.weight i *
        ((N.complementary.tensor (keep L)).output (s.state i)).vonNeumann) +
      (shannon s.weight + ∑ i, s.weight i *
        (N.complementary.output (discardRight (s.state i))).vonNeumann) := by
  rw [four, discard_state, discard_swap, PureLabels.entropy, Split.dephased_entropy]
  simp_rw [Split.side_entropy]

omit [DecidableEq K] in
private theorem held_info (N : KrausChannel I O K) (s : Signals (I × L)) :
    info (N.tensor (keep L)) s = ((N.tensor (keep L)).output s.average).vonNeumann -
      ∑ i, s.weight i * ((N.tensor (keep L)).output (s.state i)).vonNeumann := by
  rw [info, Ensemble.information, average_image]
  rfl

theorem four_identity (N : KrausChannel I O K) (s : Signals (I × L)) :
    four N (state s) - four N.complementary (state s) =
      difference N s + privateDifference N (discard s) := by
  rw [expand_four, expand_four, difference, held_info, held_info, privateDifference_eq,
    discard_average, show N.complementary.complementary = N from rfl]
  simp only [coherent, ClassicalCopy.discard, mul_sub, Finset.sum_sub_distrib]
  ring!

theorem private_zero (N : KrausChannel I O K) (s : Signals (I × L))
    (h : ∀ i, discardRight (s.state i) = discardRight s.average) :
    privateDifference N (discard s) = 0 := by
  rw [privateDifference_eq, discard_average]
  change _ - (∑ i, s.weight i * coherent N (discardRight (s.state i))) = 0
  simp_rw [h, ← Finset.sum_mul, s.weight_sum, one_mul, sub_self]

/-- One block suffices. Its length is the sum of the memory sizes. -/
theorem exact_block (T : Channel) (s : Signals (Fin T.input × L))
    (h : ∀ i, discardRight (s.state i) = discardRight s.average) :
    ∃ σ, coherent (positiveTensorPower (parallel T (asChannel helper)).kraus
      (Fintype.card L + Fintype.card (Fin s.size × Fin T.input × L) - 1)) σ =
        difference T.kraus s / 4 := by
  obtain ⟨σ, hσ⟩ := block_of_four T (state s)
  rw [four_identity, private_zero T.kraus s h, add_zero] at hσ
  exact ⟨σ, hσ⟩

theorem positive (T : Channel) (s : Signals (Fin T.input × L))
    (h : ∀ i, discardRight (s.state i) = discardRight s.average)
    (hp : 0 < difference T.kraus s) : 0 < (parallel T (asChannel helper)).Q := by
  obtain ⟨σ, hσ⟩ := exact_block T s h
  exact ((simultaneous_positive_iff _).mpr ⟨_, σ, hσ.symm ▸ div_pos hp (by norm_num)⟩).1

end CapacityPositivity.OneWitness
end
end

/- Positivity.Key -/
section
/-!
# Independent classical reference by a uniform key

For a signal label `x`, append a uniform key `k` to the memory and use
`r = x + k` as the new label. Conditional on `r`, the key is `r - x`.
The resulting marginal on the old input is independent of `r`.
Each Holevo information increases by the same classical entropy deficit,
so the comparison gap is unchanged.
-/

noncomputable section
namespace CapacityPositivity.Key

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open Telescoping ClassicalCopy Comparison
open scoped Matrix Kronecker

variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

private theorem size_ne (s : Signals I) : NeZero s.size := by
  constructor
  intro h
  have he : IsEmpty (Fin s.size) := ⟨fun x => by have := x.isLt; omega⟩
  have hs := s.weight_sum
  simp at hs

private def reflect {n : ℕ} [NeZero n] (r : Fin n) : Fin n ≃ Fin n where
  toFun x := r - x
  invFun x := r - x
  left_inv x := sub_sub_cancel r x
  right_inv x := sub_sub_cancel r x

private def translate {n : ℕ} [NeZero n] (k : Fin n) : Fin n ≃ Fin n where
  toFun r := r - k
  invFun x := x + k
  left_inv r := sub_add_cancel r k
  right_inv x := add_sub_cancel_right x k

/-- The joint key and old input conditioned on the new reference label. -/
def payload (s : Signals I) (r : Fin s.size) : DensityMatrix (Fin s.size × I) :=
  DensityMatrix.mixture s.weight s.weight_nonneg s.weight_sum
    (fun x => (basis (r - x)).tensor (s.state x))

theorem payload_entry (s : Signals I) (r k k' : Fin s.size) (i j : I) :
    (payload s r).matrix (k,i) (k',j) = if k = k' then
      (s.weight (r-k) : ℂ) * (s.state (r-k)).matrix i j else 0 := by
  let _ := size_ne s
  rw [payload, DensityMatrix.mixture_matrix, Matrix.sum_apply,
    Finset.sum_eq_single_of_mem (r-k) (Finset.mem_univ _)]
  · by_cases h : k = k' <;>
      simp [Matrix.smul_apply, DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply,
        basis_matrix, sub_sub_cancel, h]
  · intro x _ hx
    have ne : r - x ≠ k := by
      intro he
      rw [← he, sub_sub_cancel] at hx
      exact hx rfl
    simp [Matrix.smul_apply, DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply,
      basis_matrix, ne]

theorem payload_entropy (s : Signals I) (r : Fin s.size) :
    (payload s r).vonNeumann = shannon s.weight + ∑ x, s.weight x * (s.state x).vonNeumann := by
  let _ := size_ne s
  rw [← DensityMatrix.reindex_entropy _ ((reflect r).prodCongr (Equiv.refl I))]
  apply FlagEntropy.entropy_of_flags s.weight s.weight_nonneg s.weight_sum s.state
  · intro x i j
    change (payload s r).matrix (r-x,i) (r-x,j) = _
    rw [payload_entry, if_pos rfl, sub_sub_cancel]
  · intro x y h i j
    change (payload s r).matrix (r-x,i) (r-y,j) = _
    rw [payload_entry, if_neg (show r - x ≠ r - y from (reflect r).injective.ne h)]

/-- The new reference label is uniform even if the old label was biased. -/
def spread (s : Signals I) : Signals (Fin s.size × I) where
  size := s.size
  weight _ := 1 / (s.size : ℝ)
  weight_nonneg _ := by positivity
  weight_sum := by
    let _ := size_ne s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (s.size : ℝ) ≠ 0 := by exact_mod_cast (size_ne s).out
    field_simp
  state := payload s
  state_mem _ := Set.mem_univ _

theorem spread_average (s : Signals I) [NeZero s.size] :
    (spread s).average = (maximallyMixed (Fin s.size)).tensor s.average := by
  apply DensityMatrix.ext
  ext ⟨k,i⟩ ⟨u,j⟩ : 1
  change (∑ r : Fin s.size, (Complex.ofReal (1 / (s.size : ℝ)) • (payload s r).matrix)) (k,i) (u,j) = _
  rw [Matrix.sum_apply, DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply]
  by_cases h : k = u
  · subst u
    simp only [payload_entry, if_true, Matrix.smul_apply, smul_eq_mul, maximallyMixed,
      Matrix.one_apply, Fintype.card_fin, mul_one, ← Finset.mul_sum, Ensemble.average,
      DensityMatrix.mixture_matrix, Matrix.sum_apply]
    exact congrArg (_ * ·) ((translate k).sum_comp (fun x =>
      (s.weight x : ℂ) * (s.state x).matrix i j))
  · simp [Matrix.smul_apply, payload_entry, h, maximallyMixed]

omit [DecidableEq K] in
private theorem payload_output (N : KrausChannel I O K) (s : Signals I) (r : Fin s.size) :
    ((keep (Fin s.size)).tensor N).output (payload s r) = payload (post N s) r := by
  apply DensityMatrix.ext
  let P := (keep (Fin s.size)).tensor N
  change P.linearMap (payload s r).matrix = _
  simp only [payload, DensityMatrix.mixture_matrix]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul]
  have h : P.linearMap ((basis (r-x)).tensor (s.state x)).matrix =
      ((basis (r-x)).tensor (N.output (s.state x))).matrix := by
    change P.map _ = _
    unfold P
    rw [DensityMatrix.tensor_matrix, DensityMatrix.tensor_matrix, KrausChannel.tensor_map,
      keep, KrausChannel.identity_map, KrausChannel.output_matrix]
  rw [h]
  rfl

omit [DecidableEq K] in
theorem spread_info (N : KrausChannel I O K) (s : Signals I) :
    info ((keep (Fin s.size)).tensor N) (spread s) =
      Real.log s.size - shannon s.weight + info N s := by
  let _ := size_ne s
  have hs (r : Fin (spread s).size) :
      (((keep (Fin s.size)).tensor N).output ((spread s).state r)).vonNeumann =
        shannon s.weight + ∑ x, s.weight x * (N.output (s.state x)).vonNeumann :=
    (congrArg DensityMatrix.vonNeumann (payload_output N s r)).trans
      (payload_entropy (post N s) r)
  have h : (keep (Fin s.size)).output (maximallyMixed (Fin s.size)) =
      maximallyMixed (Fin s.size) := DensityMatrix.ext (KrausChannel.identity_map _)
  rw [info, info, Ensemble.information, Ensemble.information, average_image, average_image,
    spread_average, KrausChannel.tensor_output, h, DensityMatrix.tensor_entropy,
    maximallyMixed_entropy, Fintype.card_fin]
  change Real.log s.size + (N.output s.average).vonNeumann -
    (∑ r, (spread s).weight r *
      (((keep (Fin s.size)).tensor N).output ((spread s).state r)).vonNeumann) =
    Real.log s.size - shannon s.weight + ((N.output s.average).vonNeumann -
      ∑ x, s.weight x * (N.output (s.state x)).vonNeumann)
  simp_rw [hs]
  rw [← Finset.sum_mul, (spread s).weight_sum, one_mul]
  ring

private def exchange (A I L : Type) : A × I × L ≃ I × A × L where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def exchangeChannels (N : KrausChannel I O K) (A L : Type) [Fintype A] [DecidableEq A]
    [Fintype L] [DecidableEq L] :
    Relabel ((keep A).tensor (N.tensor (keep L))) (N.tensor (keep (A × L))) where
  input := exchange _ _ _
  output := exchange _ _ _
  env := {
    toFun := fun p => (p.2.1,())
    invFun := fun p => ((),p.1,())
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  eq k b i := by
    change (1 : Matrix A A ℂ) b.1 i.1 *
        (N.kraus k.2.1 b.2.1 i.2.1 * (1 : Matrix L L ℂ) b.2.2 i.2.2) =
      N.kraus k.2.1 b.2.1 i.2.1 * (1 : Matrix (A × L) (A × L) ℂ) (b.1,b.2.2) (i.1,i.2.2)
    by_cases ha : b.1 = i.1 <;> simp [Matrix.one_apply, ha]

/-- Put the key into the memory, leaving the channel input on the left. -/
def keyed (s : Signals (I × L)) : Signals (I × Fin s.size × L) :=
  move (exchange _ _ _) (spread s)

omit [DecidableEq K] in
theorem keyed_info (N : KrausChannel I O K) (s : Signals (I × L)) :
    info (N.tensor (keep (Fin s.size × L))) (keyed s) =
      Real.log s.size - shannon s.weight + info (N.tensor (keep L)) s :=
  (info_relabel (exchangeChannels N (Fin s.size) L) (spread s)).symm.trans
    (spread_info (N.tensor (keep L)) s)

theorem keyed_gap (M : KrausChannel I O K) (N : KrausChannel I K O) (s : Signals (I × L)) :
    gap M N (keyed s) = gap M N s := by
  rw [gap, keyed_info, keyed_info, gap]
  ring

theorem keyed_diag (s : Signals (I × L)) (hs : ∀ x, Diag (s.state x)) :
    ∀ r, Diag ((keyed s).state r) := by
  rintro r i j h ⟨k,l⟩ ⟨u,v⟩
  change Fin s.size at r
  change (payload s r).matrix (k,i,l) (u,j,v) = 0
  simp [payload_entry, hs (r-k) i j h]

theorem keyed_marginal (s : Signals (I × L)) (r : Fin (keyed s).size) :
    discardRight ((keyed s).state r) = discardRight s.average := by
  let _ := size_ne s
  change Fin s.size at r
  apply DensityMatrix.ext
  ext i j : 1
  change (∑ p : Fin s.size × L, (payload s r).matrix (p.1,i,p.2) (p.1,j,p.2)) =
    ∑ l, s.average.matrix (i,l) (j,l)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [payload_entry, if_true, Ensemble.average, DensityMatrix.mixture_matrix,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (reflect r).sum_comp (fun x => (s.weight x : ℂ) * (s.state x).matrix (i,l) (j,l))

theorem independent (s : Signals (I × L)) :
    ∀ r, discardRight ((keyed s).state r) = discardRight (keyed s).average := by
  intro r
  rw [keyed_marginal]
  apply DensityMatrix.ext
  ext i j : 1
  conv_rhs => rw [discardRight_entry, Ensemble.average, DensityMatrix.mixture_matrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hx (x : Fin (keyed s).size) :
      (∑ u, ((keyed s).state x).matrix (i,u) (j,u)) = (discardRight s.average).matrix i j :=
    congrArg (fun ρ => ρ.matrix i j) (keyed_marginal s x)
  simp_rw [← Finset.mul_sum, hx]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, (keyed s).weight_sum, Complex.ofReal_one, one_mul]

def classicalInput (s : Signals (I × L)) : Signals (I × L) :=
  post ((copyBasis I).tensor (keep L)) s

theorem classical_diag (s : Signals (I × L)) (j : Fin (classicalInput s).size) :
    Diag ((classicalInput s).state j) := by
  intro i k h l u
  change ((copyBasis I).tensor (keep L)).map (s.state j).matrix (i,l) (k,u) = 0
  rw [Split.map_entry, copyBasis_map, Matrix.diagonal_apply_ne _ h]

omit [DecidableEq K] in
private theorem classical_output (N : KrausChannel I O K) (hN : Kills N)
    (ρ : DensityMatrix (I × L)) :
    (N.tensor (keep L)).output (((copyBasis I).tensor (keep L)).output ρ) =
      (N.tensor (keep L)).output ρ := by
  apply DensityMatrix.ext
  ext ⟨b,l⟩ ⟨c,u⟩ : 1
  have he : (((copyBasis I).tensor (keep L)).output ρ).matrix.submatrix
      (fun i => (i,l)) (fun i => (i,u)) =
      (copyBasis I).map (ρ.matrix.submatrix (fun i => (i,l)) (fun i => (i,u))) := by
    ext i j : 1
    exact Split.map_entry _ _ _ _ _ _
  rw [KrausChannel.output_matrix, Split.map_entry, he, ← KrausChannel.comp_map,
    copied_map N hN, KrausChannel.output_matrix, Split.map_entry]

omit [DecidableEq K] in
theorem classical_info (N : KrausChannel I O K) (hN : Kills N) (s : Signals (I × L)) :
    info (N.tensor (keep L)) (classicalInput s) = info (N.tensor (keep L)) s := by
  have he : (classicalInput s).average = ((copyBasis I).tensor (keep L)).output s.average :=
    average_image _ _
  rw [info, info, Ensemble.information, Ensemble.information, average_image, average_image, he,
    classical_output N hN]
  simp only [imageEnsemble, classicalInput, post, classical_output N hN]
  rfl

theorem keyed_classical_gap (M : KrausChannel I O K) (N : KrausChannel I K O)
    (hM : Kills M) (hN : Kills N) (s : Signals (I × L)) :
    gap M N (keyed (classicalInput s)) = gap M N s := by
  rw [keyed_gap, gap, classical_info M hM, classical_info N hN, gap]

/-- Every violation admits a classical input label independent of the
reference. The original input to this construction may have coherences. -/
theorem exists_independent (M : KrausChannel I O K) (N : KrausChannel I K O)
    (hM : Kills M) (hN : Kills N) (s : Signals (I × L)) (h : 0 < gap M N s) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (t : Signals (I × J)),
      (∀ j, Diag (t.state j)) ∧ 0 < gap M N t ∧
        ∀ j, discardRight (t.state j) = discardRight t.average :=
  ⟨Fin s.size × L, inferInstance, inferInstance, keyed (classicalInput s),
    keyed_diag _ (classical_diag s), (keyed_classical_gap M N hM hN s).symm ▸ h,
    independent _⟩

end CapacityPositivity.Key
end
end

/- Positivity.Lifting -/
section
/-!
# Lemma 2 and the size of the first comparison witness

The construction is uniform in the input code of a family. The answer
depends on the existence of a finite memory of any dimension. An early
private witness gives a separate explicit bound on that dimension.
-/

namespace CapacityPositivity
open Noncomputability Noncomputability.Channel
open Nonadditivity Channels Entropy
open CapacityPositivity.Balanced Comparison Production

theorem Production.Realizes.positive {p : Pair} {t : ℕ} {T : Channel}
    (h : Realizes p t T) (hp : p.Violated) : 0 < T.Q := by
  obtain ⟨M,N,hM,hN,eq,rfl⟩ := h
  obtain ⟨b,L,fl,dl,_,s,hs⟩ := hp
  rw [← eq L s] at hs
  obtain ⟨J,fj,dj,u,hu,hgap,hi⟩ := Key.exists_independent M N hM hN s hs
  let a := (Compiler.weight t (Production.size p)).val
  have ha : a ∈ Set.Icc (0:ℝ) 1 := Compiler.weight_mem t
  have hpos : 0 < a := Compiler.weight_pos t
  refine OneWitness.positive (Candidate.physical M N p.input_pos (wide p) a ha) (L := J) u hi ?_
  rw [Candidate.scale M N p.input_pos (wide p) a ha u, difference_mix,
    ClassicalCopy.info_eq M N hM hN u hu, sub_self, sub_zero]
  exact mul_pos hpos (div_pos hgap (by norm_num))

/-- A single total computable map, for any prescribed positive rational cap. -/
theorem lift_family {α : Type} [Primcodable α] (p : α → Pair) (x y : α → MatrixCode)
    (hx : Computable x) (hy : Computable y)
    (h : ∀ a, (p a).ClassicalInput ∧ Encodes (x a) (p a).first ∧ Encodes (y a) (p a).second)
    (ε : ℚ) (hε : 0 < ε) :
    ∃ g : α → MatrixCode, Computable g ∧
      ∀ a, ∃ T, Encodes (g a) T ∧ T.P ≤ (ε : ℝ) ∧
        ((p a).Violated → 0 < T.Q ∧ T.Q ≤ T.P) ∧
        (¬(p a).Violated → T.P = 0 ∧ T.Q = 0) ∧
        ∀ n, 0 < T.p n → (p a).Witness ((p a).bound n) := by
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨t, ht⟩ := exists_nat_gt (4 / ((ε : ℝ) * Real.log 2))
  have large : 4 ≤ (ε : ℝ) * Real.log 2 * t :=
    (div_lt_iff₀' (mul_pos he Scalar.log_two_pos)).mp ht |>.le
  obtain ⟨g,hg,hf⟩ := compile_family p x y hx hy h t
  refine ⟨g,hg,fun a => ?_⟩
  obtain ⟨T,hT,hr⟩ := hf a
  exact ⟨T,hT,hr.small _ he large, fun hp => ⟨hr.positive hp, T.Q_le_P⟩, hr.zero, hr.early⟩

theorem lift_single (p : Pair) (hc : p.ClassicalInput)
    (hm : p.first.realRationalChoi) (hn : p.second.realRationalChoi) :
    ∃ T : Channel, T.realRationalChoi ∧
      (0 < T.Q ↔ p.Violated) ∧ (0 < T.P ↔ p.Violated) ∧
      ∀ n, 0 < T.p n → (∃ L : Type, ∃ (_ : Fintype L) (_ : DecidableEq L),
        Fintype.card L ≤ 2 * (16 * p.input * p.output) ^ (2 * (n+1)) ∧
        ∃ s : Signals (Fin p.input × L), 0 < p.advantage s) := by
  obtain ⟨x,hx⟩ := (realRationalChoi_iff _).mp hm
  obtain ⟨y,hy⟩ := (realRationalChoi_iff _).mp hn
  obtain ⟨g,_,hf⟩ := lift_family (fun _ : ℕ => p) _ _ (Computable.const x) (Computable.const y)
    (fun _ => ⟨hc,hx,hy⟩) 1 zero_lt_one
  obtain ⟨T,hT,_,yes,no,early⟩ := hf 0
  have hP : 0 < T.P → p.Violated := by
    intro hpos
    by_contra h
    exact hpos.ne (no h).1.symm
  refine ⟨T,(realRationalChoi_iff T).mpr ⟨_,hT⟩,
    ⟨fun h => hP (h.trans_le T.Q_le_P), fun h => (yes h).1⟩,
    ⟨hP, fun h => (yes h).1.trans_le T.Q_le_P⟩, fun n hn => ?_⟩
  rw [show 16 * p.input * p.output = 2 * (2 * (p.input * p.output * 4)) by ring]
  exact early n hn

end CapacityPositivity
end


