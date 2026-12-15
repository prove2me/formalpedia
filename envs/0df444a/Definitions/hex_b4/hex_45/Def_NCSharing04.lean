-- Prove2me | Definitions.hex_b4.hex_45.Def_NCSharing04
-- name    : NCSharing04
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:16:33.772152+00:00
-- url     : https://prove2.me/theorems/b4456f4d-6906-53ed-b8d3-dd7921fe1ac7
-- title:
--   Uniform construction of rational sharing channels
-- statement:
--   Given a computably described channel family and a positive rational tolerance, a uniform procedure constructs the sharing channels. The coherent and Holevo information rates of each block are bounded using the minimum output entropy of the corresponding block of the original family.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.FlagConverse, Noncomputability.BlockConverse, Noncomputability.SharingRealize, Noncomputability.PropositionTwo.

import Definitions.hex_44.hex_7d.Def_NCSharing03
import Definitions.hex_8f.hex_e2.Def_NCReduction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Star.Rat
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Pi

/- Noncomputability.FlagConverse -/
section
/-!
# From entropy on individual branches to Holevo information

The flag is part of the receiver's quantum output. Its entropy cancels
between the average state and the signal states. It suffices to bound
the conditional entropy for pure inputs on the entire block.
-/

noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles
open Finset

section Flags

variable {F I B E : Type} [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
  (p : FlagLaw F) (T : F → KrausChannel I B E)

theorem entropy_flagged_output (ρ : DensityMatrix I) :
    ((flagged p T).output ρ).vonNeumann =
      shannon p.weight + ∑ f, p.weight f * ((T f).output ρ).vonNeumann := by
  apply FlagEntropy.entropy_of_flags p.weight p.nonneg p.sum_one (fun f => (T f).output ρ)
  · intro f i j
    simp only [KrausChannel.output_matrix, flagged_entry, if_true]
  · intro f g h i j
    simp only [KrausChannel.output_matrix, flagged_entry, if_neg h]

theorem flagged_holevo_le [Nonempty I] [Nonempty B] (a : ℝ)
    (hp : ∀ v : I → ℂ, ∀ hv : ∑ i, Complex.normSq (v i) = 1,
      a ≤ ∑ f, p.weight f * ((T f).output (pureState v hv)).vonNeumann) :
    (flagged p T).holevo ≤ Real.log (Fintype.card B) - a := by
  have lo (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
      shannon p.weight + a ≤ ((flagged p T).output (pureState v hv)).vonNeumann := by
    rw [entropy_flagged_output]
    exact add_le_add le_rfl (hp v hv)
  have hi (ρ : DensityMatrix I) : ((flagged p T).output ρ).vonNeumann ≤
      shannon p.weight + Real.log (Fintype.card B) := by
    rw [entropy_flagged_output]
    apply add_le_add le_rfl
    have up := Finset.sum_le_sum (s := Finset.univ) (fun f _ =>
      mul_le_mul_of_nonneg_left (((T f).output ρ).vonNeumann_le_log_dim) (p.nonneg f))
    rwa [← Finset.sum_mul, p.sum_one, one_mul] at up
  have bound := FlagEntropy.range_holevo (flagged p T) _ _
    (fun ρ => ⟨Channel.output_entropy_of_pure _ lo ρ, hi ρ⟩)
  linarith only [bound]

end Flags

open Cyclic

/-- Independent choice of the omitted index at each use, averaged
over all omission strings. The public U flag may itself be a tuple. -/
def withOmissions {U : Type} [Fintype U] (n L : ℕ) (p : FlagLaw U) :
    FlagLaw (Omission n L × U) where
  weight f := p.weight f.2 / Fintype.card (Omission n L)
  nonneg f := div_nonneg (p.nonneg _) (by positivity)
  sum_one := by
    have hc : (Fintype.card (Omission n L) : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, p.sum_one, Finset.sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- The entropy hypotheses are imposed on joint pure inputs independently
of the omitted indices. The conclusion concerns the actual flagged channel,
optimized over all finite mixed-state ensembles. -/
theorem flagged_cyclic_bound {n L b : ℕ} {I E U D F : Type}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype E]
    [Fintype U] [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D]
    (p : FlagLaw U) (q : FlagLaw F) (idx : Omission n L × U ≃ F)
    (law : ∀ j u, q.weight (idx (j,u)) = p.weight u / Fintype.card (Omission n L))
    (T : F → KrausChannel I (Keys b n L) E)
    (hL : 1 ≤ L) (h : ℝ)
    (states : ∀ v : I → ℂ, ∀ hv : ∑ i, Complex.normSq (v i) = 1,
      ∃ ρ : U → QIT.State (Share n L → D),
        (∀ u, n * h ≤ Cyclic.entropy (ρ u) univ) ∧
        (∀ A, Balanced A → (n : ℝ) * L * b - n ≤
          flagMean p.weight (fun u => Cyclic.entropy (ρ u)) A) ∧
        ∀ j u, ((T (idx (j,u))).output (pureState v hv)).vonNeumann =
          Cyclic.entropy (ρ u) (lost j)ᶜ * Real.log 2) :
    (flagged q T).holevo ≤
      n * ((2 * L - 1 : ℝ) * b - h + (h + 1) / L) * Real.log 2 := by
  let a := (n : ℝ) * b + (1 - 1 / (L : ℝ)) * n * h - n / (L : ℝ)
  apply le_trans (flagged_holevo_le _ _ (a * Real.log 2) ?_)
  · simp only [Keys, Key, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    unfold a
    exact le_of_eq (by ring)
  · intro v hv
    obtain ⟨ρ,full,bal,output⟩ := states v hv
    have bound := receiver_entropy hL b h p.weight p.nonneg p.sum_one
      (fun u => Cyclic.entropy (ρ u)) (fun u => entropy_submodular _) full bal
    apply le_trans (mul_le_mul_of_nonneg_right bound Scalar.log_two_pos.le)
    rw [← Equiv.sum_comp idx (fun f => q.weight f *
      ((T f).output (pureState v hv)).vonNeumann), Fintype.sum_prod_type,
      receiverMean, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    apply le_of_eq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [flagMean, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [output, law]
    ring

end Noncomputability.Sharing
end
end

/- Noncomputability.BlockConverse -/
section
/-!
# Upper endpoint of Proposition 2 on a fixed physical channel

A recipe is chosen once, before the block length. Conditional entropies
are evaluated after grouping the flags. All vectors in the test act on
the joint input and the entire auxiliary register.
-/

noncomputable section
namespace Noncomputability.Sharing.Recipe
open Nonadditivity Entropy Channels RegularizedHolevo
open Cyclic Finset
set_option synthInstance.maxSize 4096

variable {I E F K U : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype K] [Fintype U] {b n L : ℕ}

omit [DecidableEq E] in
theorem block_upper [Nonempty I] (s : Recipe b n L F K) (T : KrausChannel I E K)
    (h : ℝ) (p : FlagLaw U) (idx : Omission n L × U ≃ F)
    (hL : 1 ≤ L) (data : s.BranchBounds T h p idx) :
    (s.channel T).holevoBits ≤ n * ((2 * L - 1 : ℝ) * b - h + (h + 1) / L) := by
  apply (div_le_iff₀ Scalar.log_two_pos).mpr
  exact flagged_cyclic_bound (D := Word b) p s.law idx data.1 (s.component T) hL h data.2

private def power_coordinates {A B C J O R : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O] [Fintype R]
    {M : KrausChannel A B C} {N : KrausChannel J O R} (e : Channel.Relabel M N) :
    (r : ℕ) → Channel.Relabel (positiveTensorPower M r) (positiveTensorPower N r)
  | 0 => e
  | r+1 => (power_coordinates e r).tensor e

set_option maxHeartbeats 600000 in
theorem c_upper (T M : Channel) (s : Recipe b 1 L F (Fin T.env))
    (d : Channel.Relabel M.kraus (s.channel T.kraus)) (hL : 1 ≤ L) (r : ℕ)
    (p : FlagLaw U) (idx : Omission (r+1) L × U ≃ PositiveTensorIndex F r)
    (data : (s.power r).BranchBounds (positiveTensorPower T.kraus r) (T.h r) p idx) :
    M.c r ≤ (((2*L-1)*b : ℕ) : ℝ) - T.h r + (T.h r + 1) / L := by
  letI : NeZero T.input := ⟨T.input_pos.ne'⟩
  letI : NeZero M.input := ⟨M.input_pos.ne'⟩
  letI : NeZero M.output := ⟨M.output_pos.ne'⟩
  haveI : Nonempty (PositiveTensorIndex F r) := (s.power r).law.nonempty
  have e := (power_coordinates d r).trans (s.powerRelabel T.kraus r)
  rw [Channel.c, normalizedPowerHolevo, e.holevo_eq,
    div_le_iff₀ (show (0 : ℝ) < ((r+1 : ℕ) : ℝ) by positivity),
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*L), Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat, mul_comm _ ((r+1 : ℕ) : ℝ)]
  exact (s.power r).block_upper (positiveTensorPower T.kraus r) (T.h r) p idx hL data

end Noncomputability.Sharing.Recipe
end
end

/- Noncomputability.SharingRealize -/
section
/-!
# Realization on finite numbered bases

Fixing any numbering of the three bases gives an ordinary channel.
Here we use `Fintype.equivFin` for existence. This choice makes no claim
about the computability of a uniform family of numberings.
-/

namespace Noncomputability.Sharing.Recipe

noncomputable section

variable {b L : ℕ} {F : Type} [Fintype F] [DecidableEq F]
  (T : Channel) (s : Recipe b 1 L F (Fin T.env))

/-- The finite-dimensional flagged channel associated with a one-use recipe. -/
def realize : Channel where
  input := Fintype.card (Fin T.input × Keys b 1 L)
  output := Fintype.card (F × Keys b 1 L)
  env := Fintype.card (F × Fin T.output × Words b 1)
  input_pos := by
    letI : NeZero T.input := ⟨T.input_pos.ne'⟩
    exact Fintype.card_pos
  output_pos := by
    haveI : Nonempty F := s.law.nonempty
    exact Fintype.card_pos
  kraus := ((s.channel T.kraus).reindex (Fintype.equivFin _) (Fintype.equivFin _)).reindexKraus
    (Fintype.equivFin _)

/-- All entries agree on relabeling, including the complementary system. -/
def realizeRelabel : Channel.Relabel (realize T s).kraus (s.channel T.kraus) where
  input := (Fintype.equivFin (Fin T.input × Keys b 1 L)).symm
  output := (Fintype.equivFin (F × Keys b 1 L)).symm
  env := (Fintype.equivFin (F × Fin T.output × Words b 1)).symm
  eq _ _ _ := rfl

theorem key_dimension (b L : ℕ) : Fintype.card (Keys b 1 L) = 2^(2*L*b) := by
  simp only [Keys, Key, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one]
  rw [← pow_mul, Nat.mul_comm b]

theorem realize_input : (realize T s).input = T.input * 2^(2*L*b) := by
  change Fintype.card (Fin T.input × Keys b 1 L) = _
  rw [Fintype.card_prod, Fintype.card_fin, key_dimension]

theorem realize_output : (realize T s).output = Fintype.card F * 2^(2*L*b) := by
  change Fintype.card (F × Keys b 1 L) = _
  rw [Fintype.card_prod, key_dimension]

theorem realize_env : (realize T s).env = Fintype.card F * (T.output * 2^b) := by
  change Fintype.card (F × Fin T.output × Words b 1) = _
  simp only [Fintype.card_prod, Words, Word, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, pow_one]

theorem realize_q_lower (hL : 0 < L) (r : ℕ) :
    (((2 * L - 1) * b : ℕ) : ℝ) - T.h r ≤ (realize T s).q r :=
  q_lower T (realize T s) s (realizeRelabel T s) hL r

theorem realize_Q_lower (hL : 0 < L) :
    (((2 * L - 1) * b : ℕ) : ℝ) - T.hInf ≤ (realize T s).Q :=
  Q_lower T (realize T s) s (realizeRelabel T s) hL

end
end Noncomputability.Sharing.Recipe
end

/- Noncomputability.PropositionTwo -/
section
/-!
# Finite-block sharing inequalities and their algorithmic use

The implementation supplies numbered coordinates and an omission-independent
entropy representation on pure inputs. It has no rate inequalities as fields.
-/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Channels RegularizedHolevo Cyclic
set_option synthInstance.maxSize 4096

variable {b L : ℕ} {F : Type} [Fintype F] [DecidableEq F]

/-- The two endpoint inequalities apply to an ordinary numbered channel
and to all tensor powers of that same channel. -/
theorem proposition_two (T M : Channel) (s : Recipe b 1 L F (Fin T.env))
    (coord : Channel.Relabel M.kraus (s.channel T.kraus)) (hL : 1 ≤ L)
    (data : ∀ r, Nonempty (BranchData T s r)) :
    let a : ℝ := (((2*L-1)*b : ℕ) : ℝ)
    (∀ r, a - T.h r ≤ M.q r ∧ M.q r ≤ M.p r ∧ M.p r ≤ M.c r ∧
      M.c r ≤ a - T.h r + (T.h r + 1) / L) ∧
    (a - T.hInf ≤ M.Q ∧ M.Q ≤ M.P ∧ M.P ≤ M.C ∧
      M.C ≤ a - T.hInf + (T.hInf + 1) / L) := by
  let a : ℝ := (((2*L-1)*b : ℕ) : ℝ)
  have lo := s.q_lower T M coord hL
  have hi (r : ℕ) : M.c r ≤ a - T.h r + (T.h r + 1) / L := by
    obtain ⟨w⟩ := data r
    letI := w.finite
    exact s.c_upper T M coord hL r w.weights w.indices w.states
  exact ⟨fun r => ⟨lo r, M.q_le_p r, M.p_le_c r, hi r⟩,
    T.regularize_transfer M a L (by exact_mod_cast hL) lo hi⟩

theorem Implementation.sizes {T M : Channel} (w : Implementation T M b L) :
    M.input = T.input * 2^(2*L*b) ∧
    M.output ≤ (16^(2*L*b) + 1) * (2*L + 1) * 2^(2*L*b) := by
  letI := w.finite
  letI := w.decidable
  have hi : M.input = Fintype.card (Fin T.input × Keys b 1 L) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr w.coordinates.input
  have ho : M.output = Fintype.card (w.flags × Keys b 1 L) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr w.coordinates.output
  rw [hi, ho, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Recipe.key_dimension]
  exact ⟨rfl, Nat.mul_le_mul_right _ w.support⟩

/-- The numerical promise and growth conditions of the algorithmic reduction
follow from actual channel implementations with short flags. -/
theorem sharing_of_implementations (N : Stage → Channel) (M : Trial → Channel)
    (desc : Described M) (δ : ℝ) (hd : 0 < δ) (s : ℕ) (hs : 1 ≤ δ * s)
    (b : Stage → ℕ) (hb : Computable b) (out : ∀ i, Scalar.log2 (N i).output ≤ b i)
    (build : ∀ t, Nonempty (Implementation ((N t.1).power t.2) (M t)
      (copies t * b t.1) (count s (b t.1) (copies t)))) :
    HasSharing N δ := by
  let w := fun t => Classical.choice (build t)
  have rates (t : Trial) (n : ℕ) :
      (offset s (b t.1) (copies t) : ℝ) - ((N t.1).power t.2).h n ≤ (M t).q n ∧
      (M t).q n ≤ (M t).p n ∧ (M t).p n ≤ (M t).c n ∧
      (M t).c n ≤ (offset s (b t.1) (copies t) : ℝ) - ((N t.1).power t.2).h n +
        (((N t.1).power t.2).h n + 1) / count s (b t.1) (copies t) := by
    letI := (w t).finite
    letI := (w t).decidable
    have hL : 1 ≤ count s (b t.1) (copies t) := by unfold count; omega
    exact (proposition_two _ _ (w t).recipe (w t).coordinates hL (w t).branches).1 n
  apply sharing_of_sizes N M desc δ hd s hs b hb out
  · exact fun t => (w t).sizes.1.le
  · exact fun t => (w t).sizes.2
  · exact fun t n => (rates t n).1
  · exact fun t n => (rates t n).2.2.2

theorem sharing_construction_of_implementations (build : UniformImplementations) :
    SharingConstruction := by
  intro N hN δ hδ
  have hd : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨s,hs⟩ := exists_nat_gt (1 / (δ : ℝ))
  have hs' : 1 ≤ (δ : ℝ) * s := by linarith [(div_lt_iff₀ hd).mp hs]
  obtain ⟨M,b,desc,hb,out,impl⟩ := build N hN s
  exact sharing_of_implementations N M desc δ hd s hs' b hb out impl

end Noncomputability.Sharing
end
end

/- Noncomputability.Fixed -/
section
/-! # The fixed sharing channel

We choose the finite flag law before the blocklength. The whole state
before the omission is computed on the data and the key of every use.
Its entropy is the entropy of the original output, and the transmitted
register is its marginal on the retained shares.
-/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Channels Entropy RegularizedHolevo Cyclic Purity
set_option synthInstance.maxSize 4096

variable {b n L k : ℕ}

theorem receiver_entropy_eq {I E K : Type} [Fintype I] [DecidableEq I]
    [Fintype E] [DecidableEq E] [Fintype K] (T : KrausChannel I E K)
    (embed : K ↪ Words b n) (j : Omission n L)
    (V : KeyUnitary b n L) (U : Fin n → LocalGate b L)
    (hV : V.val = Moment.blockTensor (fun i => (U i).val))
    (v : I × Keys b n L → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    ((receiver (padEnvironment T embed) j V).output (pureState v hv)).vonNeumann =
      Cyclic.entropy (shareState (dataKey T embed v hv) U) (lost j)ᶜ * Real.log 2 := by
  rw [← routed_entropy, ← FlagEntropy.toState_entropy]
  have eq : FlagEntropy.toState ((receiver (padEnvironment T embed) j V).output (pureState v hv)) =
      ((shareState (dataKey T embed v hv) U).reindex (route b j)).marginalB := by
    apply QIT.State.ext
    exact receiver_state (padEnvironment T embed) j V (pureState v hv).matrix
      _ (dataKey_matrix T embed v hv) U hV
  rw [eq]

set_option maxHeartbeats 1200000 in
theorem physical_branches (T : Channel) (embed : Fin T.env ↪ Words b 1)
    (p : FlagLaw (Fin k)) (U : Fin k → LocalGate b L)
    (bound : ∀ (n : ℕ) (ρ : QIT.State (Fin n → Word b × Key b L))
      (A : Finset (Share n L)), Balanced A →
      (n : ℝ) * L * b - n ≤
        flagMean (productLaw (fun _ : Fin n => p.weight))
          (fun u => Cyclic.entropy (shareState ρ (fun j => U (u j)))) A)
    (r : ℕ) : Nonempty (BranchData T (singleRecipe embed p U) r) := by
  refine ⟨{ U := Fin (r+1) → Fin k
            weights := p.block (r+1)
            indices := flagIndices L k r
            states := ?_ }⟩
  refine ⟨power_weight embed p U r, ?_⟩
  intro v hv
  let N := positiveTensorPower T.kraus r
  let s := (singleRecipe embed p U).power r
  let ρ := dataKey N s.embed v hv
  refine ⟨fun u => shareState ρ (fun j => U (u j)), ?_, bound (r+1) ρ, ?_⟩
  · intro u
    rw [shareState_entropy, Channel.h, mul_div_cancel₀ _ (by positivity : ((r+1 : ℕ) : ℝ) ≠ 0)]
    exact dataKey_entropy_le N s.embed v hv
  · intro j u
    rw [Recipe.component, power_omitAt]
    exact receiver_entropy_eq N s.embed j _ (fun i => U (u i))
      (power_unitaryAt embed p U r j u) v hv

/-- Only enough room to embed the chosen Stinespring environment is needed. -/
theorem fixed_implementation (T : Channel) (hb : 1 ≤ b) (hL : 2 ≤ L)
    (fit : T.env ≤ 2^b) : ∃ M : Channel, Nonempty (Implementation T M b L) := by
  have size : Fintype.card (Fin T.env) ≤ Fintype.card (Words b 1) := by
    simpa [Words, Word, Fintype.card_fun, ZMod.card] using fit
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨k,q,U,hk,hq,total,_,_,bound⟩ := physical_shares hb hL
  let p : FlagLaw (Fin k) := ⟨fun i => q i, fun i => by
    change 0 ≤ (q i : ℝ)
    exact_mod_cast (hq i).le, by
    change ∑ i, (q i : ℝ) = 1
    exact_mod_cast total⟩
  let s := singleRecipe embed p U
  refine ⟨s.realize T, ?_⟩
  refine ⟨{ flags := Fin (2*L+1) × Fin k
            recipe := s
            coordinates := s.realizeRelabel T
            support := ?_
            branches := physical_branches T embed p U bound }⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm,
    Nat.mul_comm (2*L) b]
  exact Nat.mul_le_mul_right _ hk

/-- The same numbered channel works at every block length. -/
theorem fixed_transfer (T : Channel) {b L : ℕ} (hb : 1 ≤ b) (hL : 2 ≤ L)
    (fit : T.env ≤ 2^b) :
    ∃ M : Channel,
      M.input = T.input * 2^(2*L*b) ∧
      M.output ≤ (16^(2*L*b) + 1) * (2*L + 1) * 2^(2*L*b) ∧
      let a : ℝ := (((2*L-1)*b : ℕ) : ℝ)
      (∀ r, a - T.h r ≤ M.q r ∧ M.q r ≤ M.p r ∧ M.p r ≤ M.c r ∧
        M.c r ≤ a - T.h r + (T.h r + 1) / L) ∧
      (a - T.hInf ≤ M.Q ∧ M.Q ≤ M.P ∧ M.P ≤ M.C ∧
        M.C ≤ a - T.hInf + (T.hInf + 1) / L) := by
  obtain ⟨M,⟨w⟩⟩ := fixed_implementation T hb hL fit
  letI := w.finite
  letI := w.decidable
  exact ⟨M,w.sizes.1,w.sizes.2,proposition_two T M w.recipe w.coordinates (by omega) w.branches⟩

end Noncomputability.Sharing
end
end

/- Noncomputability.Compiler -/
section
/-! # The remaining effectivity problem for sharing

A Choi code does not specify a dilation. The compiler may pick another
realization of the same matrix before it pads the environment. The checks
on the flags below are finite matrix and permutation identities. In
particular, they require no optimization of an entropy or a capacity.
-/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Cyclic Survival RealPauli
open scoped Matrix
set_option synthInstance.maxSize 4096

/-- A finite witness identifying the channel produced by the compiler.
Only its Choi matrix has to be produced by the program. -/
structure RecipeCertificate (T M : Channel) (b L : ℕ) where
  embed : Fin T.env ↪ Words b 1
  k : ℕ
  bound : k ≤ 16 ^ (b * (2*L)) + 1
  p : FlagLaw (Fin k)
  U : Fin k → LocalGate b L
  g : Fin k → LabelGroup b (2*L)
  signs : Fin k → Label b (2*L) → ZMod 2
  law : OrbitLaw p.weight (fun i => (g i).val)
  action : ∀ i x, (U i).val * W x * (U i).valᴴ = sign (signs i x) • W ((g i).val x)
  coordinates : Channel.Relabel M.kraus ((singleRecipe embed p U).channel T.kraus)

theorem RecipeCertificate.implements {b L : ℕ} {T M : Channel}
    (w : RecipeCertificate T M b L) (hb : 1 ≤ b) (hL : 2 ≤ L) :
    Nonempty (Implementation T M b L) := by
  refine ⟨{ flags := Fin (2*L+1) × Fin w.k
            recipe := singleRecipe w.embed w.p w.U
            coordinates := w.coordinates
            support := ?_
            branches := physical_branches T w.embed w.p w.U ?_ }⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm, Nat.mul_comm (2*L) b]
    exact Nat.mul_le_mul_right _ w.bound
  · intro n ρ A hA
    exact balanced_of_orbit hb hL (fun _ => w.p.weight) (fun _ i => (w.g i).val)
      (fun _ => w.law) inputW input_basis input_zero A hA (selectedBasis hA)
      (selectedBasis_traceBasis hA) (balancedPositions hA) ρ
      (fun u => shareState ρ (fun j => w.U (u j))) (share_coeff ρ w.g w.signs w.U w.action hA)

/-- Uniformly compute a width and the output matrix codes. S is free
to realize the given input codes with a different number of Kraus operators. -/
def SharingCompiler : Prop :=
  ∀ (N : Stage → Channel) (z : Stage → MatrixCode), Computable z →
    (∀ i, Encodes (z i) (N i)) → ∀ s : ℕ,
    ∃ (S : Stage → Channel) (M : Trial → Channel) (b : Stage → ℕ),
      (∀ i, Encodes (z i) (S i)) ∧ Described M ∧ Computable b ∧
      (∀ i, 1 ≤ b i) ∧ (∀ i, Scalar.log2 (N i).output ≤ b i) ∧
      ∀ t, Nonempty (RecipeCertificate ((S t.1).power t.2) (M t)
        (copies t * b t.1) (count s (b t.1) (copies t)))

/-- The finite checks and effectivity imply all of the sharing rates,
the promise at every block length, and the quadratic dimension bound. -/
theorem sharing_of_compiler (compile : SharingCompiler) : SharingConstruction := by
  intro N hN δ hδ
  obtain ⟨z,hz,hn⟩ := hN
  have hd : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨s,hs⟩ := exists_nat_gt (1 / (δ : ℝ))
  have hs' : 1 ≤ (δ : ℝ) * s := by linarith [(div_lt_iff₀ hd).mp hs]
  obtain ⟨S,M,b,hS,hM,hb,hpos,out,cert⟩ := compile N z hz hn s
  have dim (i) : (S i).output = (N i).output := (hS i).dims.2.symm.trans (hn i).dims.2
  have trans : HasSharing S (δ : ℝ) := by
    refine sharing_of_implementations S M hM _ hd s hs' b hb (fun i => ?_) (fun t => ?_)
    · rw [dim]
      exact out i
    · exact (Classical.choice (cert t)).implements (Nat.mul_pos (Nat.succ_pos _) (hpos _))
        (by unfold count; omega)
  obtain ⟨R,a,L,hR,ha,hL,width,lo,hi,size⟩ := trans
  have eq (t : Trial) (n : ℕ) : ((N t.1).power t.2).h n = ((S t.1).power t.2).h n :=
    ((hn t.1).power t.2).h_eq ((hS t.1).power t.2) n
  refine ⟨R,a,L,hR,ha,hL,?_,?_,?_,size⟩
  · intro t
    have he : ((N t.1).power t.2).output = ((S t.1).power t.2).output :=
      ((hn t.1).power t.2).dims.2.symm.trans ((hS t.1).power t.2).dims.2
    rw [he]
    exact width t
  · intro t n
    rw [eq t n]
    exact lo t n
  · intro t n
    rw [eq t n]
    exact hi t n

end Noncomputability.Sharing
end
end

/- Noncomputability.RationalGram -/
section
/-!
# Rational Gram matrices

A positive pivot leaves a rational positive semidefinite remainder with one
fewer possible nonzero row. Lagrange's theorem expresses the inverse pivot
as four rational squares. Thus four rows per input coordinate suffice,
including for singular matrices and independently of all denominators.
-/

namespace Noncomputability
open Finset
open scoped Matrix ComplexOrder

namespace RationalGram

/-- Clear the denominator before applying the integer four-square theorem. -/
theorem four_squares (q : ℚ) (hq : 0 ≤ q) :
    ∃ u : Fin 4 → ℚ, ∑ k, u k * u k = q := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  let v : Fin 4 → ℚ := ![a,b,c,d]
  have habs : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hv : ∑ k, v k * v k = (q.num : ℚ) * q.den := by
    rw [← habs, Fin.sum_univ_four]
    change (a : ℚ) * a + (b : ℚ) * b + (c : ℚ) * c + (d : ℚ) * d = _
    simp only [← sq]
    exact_mod_cast h
  refine ⟨fun k ↦ v k / q.den, ?_⟩
  simp_rw [div_mul_div_comm]
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← Finset.sum_div, hv, mul_div_mul_right _ _ hd, Rat.num_div_den]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Eliminate the column at p by a congruence. In the resulting product
the right-hand correction vanishes because that column is already zero. -/
theorem pivot (X : Matrix I I ℂ) (hpos : X.PosSemidef) (p : I) (d : ℂ)
    (hd : d * X p p = 1) :
    (Matrix.of fun i j ↦ X i j - d * X i p * X p j).PosSemidef := by
  let B : Matrix I I ℂ := Matrix.of fun i j ↦ if p = j then d * X i p else 0
  let Y : Matrix I I ℂ := Matrix.of fun i j ↦ X i j - d * X i p * X p j
  have hl : (1 - B) * X = Y := by
    rw [sub_mul, one_mul]
    ext i j : 1
    simp [B, Y, Matrix.mul_apply, ite_mul]
  have col (i : I) : Y i p = 0 := by
    change X i p - d * X i p * X p p = 0
    rw [mul_comm d, mul_assoc, hd, mul_one, sub_self]
  have hr : Y * Bᴴ = 0 := by
    ext i j : 1
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : p = k
    · rw [← e, col, zero_mul]
    · simp [B, e]
  have hy := hpos.mul_mul_conjTranspose_same (1 - B)
  rw [hl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mul_sub, mul_one, hr, sub_zero] at hy
  exact hy

/-- Induct over a set containing the possible nonzero rows. Each pivot
is assigned its own four slots. Rows that need no pivot may use zeros. -/
theorem on_rows (s : Finset I) (X : Matrix I I ℂ) (hpos : X.PosSemidef)
    (h : ∀ i j, ∃ q : ℚ, X i j = (q : ℂ)) (hs : ∀ i ∉ s, ∀ j, X i j = 0) :
    ∃ A : I → Fin 4 → I → ℚ, ∀ i j,
      X i j = ∑ p ∈ s, ∑ k, (A p k i : ℂ) * (A p k j : ℂ) := by
  induction s using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    by_cases h0 : X = 0
    · exact ⟨fun _ _ _ ↦ 0, by simp [h0]⟩
    have ex : ∃ p, X p p ≠ 0 := by
      by_contra! hz
      exact h0 (hpos.trace_eq_zero_iff.mp (by simp [Matrix.trace, hz]))
    obtain ⟨p,hp⟩ := ex
    have hmem : p ∈ s := by
      by_contra hn
      exact hp (hs p hn p)
    choose q hq using h
    have sym (j : I) : X p j = X j p := by
      rw [← hpos.isHermitian.apply p j, hq j p, star_ratCast]
    have hnonneg : 0 ≤ q p p := by
      have hC : (0 : ℂ) ≤ (q p p : ℂ) := by rw [← hq]; exact hpos.diag_nonneg
      have hR : (0 : ℝ) ≤ (q p p : ℝ) := (Complex.nonneg_iff.mp hC).1
      exact_mod_cast hR
    let d := (q p p)⁻¹
    have hd : (d : ℂ) * X p p = 1 := by
      unfold d
      rw [Rat.cast_inv, ← hq]
      exact inv_mul_cancel₀ hp
    let Y := Matrix.of fun i j ↦ X i j - (d : ℂ) * X i p * X p j
    have hy (i j : I) : Y i j = X i j - (d : ℂ) * X i p * X p j := rfl
    have hrat (i j : I) : ∃ r : ℚ, Y i j = (r : ℂ) :=
      ⟨q i j - d * q i p * q p j, by simp only [hy, hq, Rat.cast_sub, Rat.cast_mul]⟩
    have hrows (i : I) (hi : i ∉ s.erase p) (j : I) : Y i j = 0 := by
      rw [hy]
      by_cases e : i = p
      · rw [e, hd, one_mul, sub_self]
      · have hn : i ∉ s := fun h' ↦ hi (Finset.mem_erase.mpr ⟨e,h'⟩)
        rw [hs i hn, hs i hn, mul_zero, zero_mul, sub_self]
    obtain ⟨W,hW⟩ := ih (s.erase p) (Finset.erase_ssubset hmem) Y
      (pivot X hpos p d hd) hrat hrows
    obtain ⟨u,hu⟩ := four_squares d (inv_nonneg.mpr hnonneg)
    let A (r : I) (k : Fin 4) (i : I) := if r = p then u k * q i p else W r k i
    refine ⟨A, ?_⟩
    intro i j
    have first : ∑ k, (A p k i : ℂ) * (A p k j : ℂ) =
        (d : ℂ) * X i p * X p j := by
      calc
        _ = ∑ k, ((u k * u k : ℚ) : ℂ) * X i p * X p j := by
          apply sum_congr rfl
          intro k _
          rw [sym j]
          simp only [A, if_true, Rat.cast_mul, hq]
          ring
        _ = _ := by rw [← sum_mul, ← sum_mul, ← Rat.cast_sum, hu]
    have rest : ∑ r ∈ s.erase p, ∑ k, (A r k i : ℂ) * (A r k j : ℂ) = Y i j := by
      rw [hW]
      exact sum_congr rfl fun r hr ↦ by simp [A, (Finset.mem_erase.mp hr).1]
    rw [← add_sum_erase _ _ hmem, first, rest, hy]
    ring

end RationalGram

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A uniform row count for searches over rational Gram factors. -/
theorem rational_gram_fixed (X : Matrix I I ℂ) (hpos : X.PosSemidef)
    (h : ∀ i j, ∃ q : ℚ, X i j = (q : ℂ)) :
    ∃ A : Fin (Fintype.card I * 4) → I → ℚ, ∀ i j,
      X i j = ∑ k, (A k i : ℂ) * (A k j : ℂ) := by
  obtain ⟨B,hB⟩ := RationalGram.on_rows univ X hpos h (by simp)
  let e : (I × Fin 4) ≃ Fin (Fintype.card I * 4) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun k ↦ B (e.symm k).1 (e.symm k).2, ?_⟩
  intro i j
  refine (hB i j).trans ?_
  exact (Equiv.sum_comp e.symm
    (fun z ↦ (B z.1 z.2 i : ℂ) * (B z.1 z.2 j : ℂ))).trans
      (Fintype.sum_prod_type _) |>.symm

/-- Every positive semidefinite matrix with rational entries has a
finite rational Gram decomposition. -/
theorem rational_gram (X : Matrix I I ℂ) (hpos : X.PosSemidef)
    (h : ∀ i j, ∃ q : ℚ, X i j = (q : ℂ)) :
    ∃ (n : ℕ) (A : Fin n → I → ℚ), ∀ i j,
      X i j = ∑ k, (A k i : ℂ) * (A k j : ℂ) :=
  ⟨Fintype.card I * 4, rational_gram_fixed X hpos h⟩

end Noncomputability
end

/- Noncomputability.RationalDilation -/
section
/-!
# Rational Kraus representatives of Choi descriptions

The Choi matrix is a sum of outer products of vectorized Kraus operators.
Conversely its partial trace gives the completeness relation for any real
Gram factorization. The number of rows of the factor is retained exactly
as the size of the new environment.
-/

namespace Noncomputability
open Nonadditivity Channels Finset
open scoped Matrix ComplexOrder

namespace Channel

variable (T : Channel)

/-- The input index comes before the output index in the Choi convention. -/
theorem choi_entry (i j : Fin T.input) (x y : Fin T.output) :
    T.choi (i,x) (j,y) =
      ∑ k, T.kraus.kraus k x i * star (T.kraus.kraus k y j) := by
  change T.kraus.map (Matrix.single i j 1) x y = _
  rw [KrausChannel.map, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ j)]
  · simp
  · intro a _ ha
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ha, zero_mul]

theorem choi_posSemidef : T.choi.PosSemidef := by
  let v (k : Fin T.env) (a : Fin T.input × Fin T.output) := T.kraus.kraus k a.2 a.1
  have he : T.choi = ∑ k, Matrix.vecMulVec (v k) (star (v k)) := by
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    rw [choi_entry, Matrix.sum_apply]
    rfl
  rw [he]
  exact Matrix.posSemidef_sum univ fun k _ => Matrix.posSemidef_vecMulVec_self_star (v k)

/-- Tracing out the output register gives the input identity. -/
theorem choi_trace (i j : Fin T.input) :
    ∑ x, T.choi (i,x) (j,x) = (1 : Matrix (Fin T.input) (Fin T.input) ℂ) i j := by
  change (T.kraus.map (Matrix.single i j 1)).trace = _
  rw [T.kraus.trace_map, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.trace_single_eq_same, if_pos rfl]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, if_neg h]

variable (n : ℕ) (A : Fin n → (Fin T.input × Fin T.output) → ℚ)
  (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ))

include hA in
theorem gram_complete :
    let K : Fin n → Matrix (Fin T.output) (Fin T.input) ℂ := fun k => Matrix.of fun x i => (A k (i,x) : ℂ)
    ∑ k, (K k)ᴴ * K k = 1 := by
  ext i j : 1
  rw [← T.choi_trace i j]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_ratCast, hA]
  rw [sum_comm]

/-- A particular realization, retaining the row order of the rational factor. -/
def ofGram : Channel where
  input := T.input
  output := T.output
  env := n
  input_pos := T.input_pos
  output_pos := T.output_pos
  kraus :=
    { kraus := fun k x i => (A k (i,x) : ℂ)
      complete := T.gram_complete n A hA }

theorem ofGram_kraus (k : Fin n) (x : Fin T.output) (i : Fin T.input) :
    (T.ofGram n A hA).kraus.kraus k x i = (A k (i,x) : ℂ) := rfl

theorem ofGram_choi : (T.ofGram n A hA).choi = T.choi := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  erw [choi_entry, hA (i,x) (j,y)]
  change (∑ k : Fin n, (A k (i,x) : ℂ) * star (A k (j,y) : ℂ)) =
    ∑ k : Fin n, (A k (i,x) : ℂ) * (A k (j,y) : ℂ)
  exact sum_congr rfl fun k _ =>
    congrArg (fun a : ℂ => (A k (i,x) : ℂ) * a) (star_ratCast (A k (j,y)))

end Channel

variable {T : Channel} {z : MatrixCode} (h : Encodes z T)

include h

theorem Encodes.ofGram (n : ℕ) (A : Fin n → (Fin T.input × Fin T.output) → ℚ)
    (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ)) :
    Encodes z (T.ofGram n A hA) := by
  obtain ⟨f, he, hf⟩ := h
  refine ⟨f, he, ?_⟩
  intro i x j y
  rw [T.ofGram_choi n A hA]
  exact hf i x j y

theorem dilation_of_gram (n : ℕ) (A : Fin n → (Fin T.input × Fin T.output) → ℚ)
    (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ)) :
    ∃ S : Channel, Encodes z S ∧ S.env = n :=
  ⟨T.ofGram n A hA, h.ofGram n A hA, rfl⟩

theorem Encodes.ofGram_h (n : ℕ) (A : Fin n → (Fin T.input × Fin T.output) → ℚ)
    (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ)) :
    (T.ofGram n A hA).h = T.h :=
  funext ((h.ofGram n A hA).h_eq h)

theorem Encodes.choi_rational (u v : Fin T.input × Fin T.output) :
    ∃ q : ℚ, T.choi u v = (q : ℂ) :=
  ⟨(z.entry u.1 u.2 v.1 v.2).rat, h.entry u.1 v.1 u.2 v.2⟩

/-- The same code admits a rational Kraus list with four entries per Choi row.
This gives a bound on the environment size independent of any supplied dilation. -/
theorem Encodes.rational_dilation_fixed :
    ∃ S : Channel, Encodes z S ∧ S.env = T.input * T.output * 4 ∧
      ∀ k x i, ∃ q : ℚ, S.kraus.kraus k x i = (q : ℂ) := by
  obtain ⟨A, hA⟩ := rational_gram_fixed T.choi T.choi_posSemidef h.choi_rational
  refine ⟨T.ofGram _ A hA, h.ofGram _ A hA, ?_, ?_⟩
  · change Fintype.card (Fin T.input × Fin T.output) * 4 = _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · intro k x i
    exact ⟨A k (i,x), rfl⟩

theorem Encodes.rational_dilation :
    ∃ S : Channel, Encodes z S ∧ ∀ k x i, ∃ q : ℚ, S.kraus.kraus k x i = (q : ℂ) := by
  obtain ⟨S, hS, _, hK⟩ := h.rational_dilation_fixed
  exact ⟨S, hS, hK⟩

end Noncomputability
end

/- Noncomputability.GramEncoding -/
section
/-! # Soundness and completeness of the finite Gram table check -/
namespace Noncomputability.GramCode
variable {T : Channel} {z : MatrixCode}

/-- The array of rational entries selected by the table. -/
def factor (T : Channel) (w : GramCode) :
    Fin w.1 → Fin T.input × Fin T.output → ℚ :=
  fun k i => (value w k i.1 i.2).rat

theorem fits_iff (h : Encodes z T) (w : GramCode) :
    Fits z w ↔ ∀ i j, T.choi i j =
      ∑ k, (factor T w k i : ℂ) * (factor T w k j : ℂ) := by
  have he (i j : Fin T.input) (x y : Fin T.output) :
      T.choi (i,x) (j,y) = ((z.entry i x j y).rat : ℂ) := h.entry i j x y
  unfold Fits
  rw [h.dims.1, h.dims.2]
  constructor
  · intro ok
    rintro ⟨i,x⟩ ⟨j,y⟩
    rw [he, ok i i.isLt x x.isLt j j.isLt y y.isLt, dot_rat]
    simp only [factor, Rat.cast_sum, Rat.cast_mul]
  · intro eq i hi x hx j hj y hy
    have e := eq (⟨i,hi⟩,⟨x,hx⟩) (⟨j,hj⟩,⟨y,hy⟩)
    rw [he] at e
    rw [dot_rat]
    apply Rat.cast_injective (α := ℂ)
    simpa only [factor, Rat.cast_sum, Rat.cast_mul] using e

/-- Every finite rational factor can be represented by a table that passes
the check, including matrices with zero rows. -/
theorem of_factor (h : Encodes z T) (n : ℕ)
    (A : Fin n → Fin T.input × Fin T.output → ℚ)
    (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ)) :
    ∃ w : GramCode, w.1 = n ∧ Fits z w := by
  choose q hq using Fraction.rat_surjective
  let w : GramCode := (n, List.ofFn fun k => List.ofFn fun i => List.ofFn fun x => q (A k (i,x)))
  have eq : factor T w = A := by
    funext k i
    change (value w (k : Fin n) i.1 i.2).rat = _
    simp [value, w, List.getD_eq_getElem?_getD, k.isLt, i.1.isLt, i.2.isLt, hq]
  refine ⟨w, rfl, (fits_iff h w).mpr ?_⟩
  rw [eq]
  exact hA

end Noncomputability.GramCode
end

/- Noncomputability.EffectiveDilation -/
section
/-! # Effective rational Stinespring dilation from a Choi description -/

namespace Noncomputability
open GramCode

/-- The table has a prescribed number of rows. Its entries can have
arbitrarily large numerators and denominators. -/
def DilationTable (z : MatrixCode) (w : GramCode) : Prop :=
  w.1 = z.1 * z.2.1 * 4 ∧ Fits z w

open Primrec in
theorem dilation_check : PrimrecRel DilationTable :=
  PrimrecPred.and (Primrec.eq.comp (fst.comp snd)
    (nat_mul.comp (nat_mul.comp (fst.comp fst) (fst.comp (snd.comp fst))) (const 4)))
    (fits_rec.comp fst snd)

theorem Encodes.has_dilation_table {z : MatrixCode} {T : Channel} (h : Encodes z T) :
    ∃ w, DilationTable z w := by
  have rat : T.realRationalChoi := (realRationalChoi_iff T).mpr ⟨z,h⟩
  obtain ⟨A,hA⟩ := rational_gram_fixed T.choi T.choi_posSemidef
    (fun i j => rat i.1 j.1 i.2 j.2)
  obtain ⟨w,hw,hf⟩ := of_factor h _ A hA
  exact ⟨w, by rw [hw,h.dims.1,h.dims.2,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin], hf⟩

/-- On any computable family of valid inputs, exhaustive exact search
computes the Kraus array itself. The search receives only the Choi codes. -/
theorem effective_dilation {α : Type} [Primcodable α] (N : α → Channel)
    (z : α → MatrixCode) (hz : Computable z) (h : ∀ a, Encodes (z a) (N a)) :
    ∃ w : α → GramCode, Computable w ∧ ∀ a,
      (w a).1 = (N a).input * (N a).output * 4 ∧
      ∀ i j, (N a).choi i j = ∑ k, (factor (N a) (w a) k i : ℂ) *
        (factor (N a) (w a) k j : ℂ) := by
  have test : ComputablePred (fun x : α × GramCode => DilationTable (z x.1) x.2) :=
    comp_pred (PrimrecPred.computablePred dilation_check)
      ((hz.comp Computable.fst).pair Computable.snd)
  obtain ⟨w,hw,ok⟩ := computable_witness (fun a => DilationTable (z a)) test
    (fun a => (h a).has_dilation_table)
  refine ⟨w,hw,fun a => ⟨?_,(fits_iff (h a) _).mp (ok a).2⟩⟩
  rw [(ok a).1,(h a).dims.1,(h a).dims.2]

end Noncomputability
end

/- Noncomputability.FamilyCompiler -/
section
/-!
# Uniform assembly of the sharing reduction

Two finite interfaces suffice. A Choi table can be written from a
computable function of its four indices. Conversely, for a described
family the rational Kraus arrays of its positive tensor powers can be
computed before compiling the sharing gates and flags.
-/

namespace Noncomputability.Sharing
open Nonadditivity
noncomputable section
set_option synthInstance.maxSize 4096

section Tables
open Computable
variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Evaluate a computable function at every index below a computable bound. -/
theorem tabulate {d : α → ℕ} {f : α → ℕ → β}
    (hd : Computable d) (hf : Computable₂ f) :
    Computable fun a => (List.range (d a)).map (f a) := by
  let step := fun a (p : ℕ × List β) => p.2 ++ [f a p.1]
  have hs : Computable₂ step :=
    (list_concat.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂
  refine (nat_rec hd (const []) hs).of_eq ?_
  intro a
  induction d a with
  | zero => rfl
  | succ n ih => simp [step, List.range_succ, ih]

private theorem pack_computable {d e : α → ℕ} {f : α → ℕ → ℕ → ℕ → ℕ → Fraction}
    (hd : Computable d) (he : Computable e)
    (hf : Computable fun a : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      f a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2 a.2) :
    Computable fun a => MatrixCode.pack (d a) (e a) (f a) := by
  unfold MatrixCode.pack
  exact hd.pair (he.pair (tabulate hd (to₂
    (tabulate (he.comp fst) (to₂
      (tabulate (hd.comp (fst.comp fst)) (to₂
        (tabulate (he.comp (fst.comp (fst.comp fst))) hf.to₂))))))))

/-- Uniformly encode a family from its dimensions and exact Choi entries.
Only entries within the stated input and output ranges are used. -/
theorem described_of_entries (M : α → Channel) (E : α × ℕ × ℕ × ℕ × ℕ → Fraction)
    (hi : Computable fun a => (M a).input) (ho : Computable fun a => (M a).output)
    (he : Computable E)
    (ok : ∀ a i x j y, (M a).choi (i,x) (j,y) = ((E (a,i,x,j,y)).rat : ℂ)) :
    Described M := by
  let f (a : α) (i x j y : ℕ) := E (a,i,x,j,y)
  refine ⟨fun a => MatrixCode.pack (M a).input (M a).output (f a), ?_, ?_⟩
  · apply pack_computable (f := f) hi ho
    exact he.comp ((fst.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))
  · intro a
    exact ⟨fun i x j y => f a i x j y, MatrixCode.pack_eq _ _ (f a), ok a⟩

end Tables

/-- Compile a family presented directly by computable rational Kraus arrays. -/
def FamilyCompiler : Prop :=
  ∀ (T : Trial → Channel) (A : Trial × ℕ × ℕ × ℕ → Fraction) (b L : Trial → ℕ),
    Computable (fun t => (T t).input) → Computable (fun t => (T t).output) →
    Computable (fun t => (T t).env) → Computable A →
    (∀ t k x i, (T t).kraus.kraus k x i = ((A (t,k,x,i)).rat : ℂ)) →
    Computable b → Computable L → (∀ t, (T t).env ≤ 2^(b t)) →
    ∃ M : Trial → Channel, Described M ∧
      ∀ t, Nonempty (RecipeCertificate (T t) (M t) (b t) (L t))

set_option maxHeartbeats 1200000 in
/-- Search for the rational Gram table, then read each row as a Kraus
operator. The compiler may therefore act on a new realization of each
input Choi matrix, with a known environment dimension. -/
theorem FamilyCompiler.from_codes (compile : FamilyCompiler)
    (N : Trial → Channel) (z : Trial → MatrixCode) (hz : Computable z)
    (hn : ∀ t, Encodes (z t) (N t)) (b L : Trial → ℕ)
    (hb : Computable b) (hL : Computable L)
    (fit : ∀ t, (N t).input * (N t).output * 4 ≤ 2^(b t)) :
    ∃ T M : Trial → Channel, (∀ t, Encodes (z t) (T t)) ∧ Described M ∧
      ∀ t, Nonempty (RecipeCertificate (T t) (M t) (b t) (L t)) := by
  obtain ⟨w,hw,hwit⟩ := effective_dilation N z hz hn
  let T := fun t => (N t).ofGram (w t).1 (GramCode.factor (N t) (w t)) (hwit t).2
  let A := fun p : Trial × ℕ × ℕ × ℕ => GramCode.value (w p.1) p.2.1 p.2.2.2 p.2.2.1
  have hT (t) : Encodes (z t) (T t) := (hn t).ofGram _ _ (hwit t).2
  have hi : Computable fun t => (T t).input :=
    (Computable.fst.comp hz).of_eq fun t => (hT t).dims.1
  have ho : Computable fun t => (T t).output :=
    (Computable.fst.comp (Computable.snd.comp hz)).of_eq fun t => (hT t).dims.2
  have ha : Computable A := by
    have hv : Primrec (fun p : GramCode × ℕ × ℕ × ℕ =>
        GramCode.value p.1 p.2.1 p.2.2.2 p.2.2.1) :=
      GramCode.value_rec Primrec.fst (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hp : Computable (fun p : Trial × ℕ × ℕ × ℕ => (w p.1, p.2)) :=
      (hw.comp Computable.fst).pair Computable.snd
    have get := hv.to_comp.comp hp
    exact get.of_eq fun _ => rfl
  obtain ⟨M,hM,hc⟩ := compile T A b L hi ho (Computable.fst.comp hw) ha
    (fun _ _ _ _ => rfl) hb hL (fun t => (hwit t).1.trans_le (fit t))
  exact ⟨T,M,hT,hM,hc⟩

/-- A single width per base channel controls all powers. -/
private def baseWidth (z : MatrixCode) := z.1 * z.2.1 * 4

private theorem width_rec : Computable baseWidth :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.const 4)).to_comp

private theorem width_spec {z : MatrixCode} {T : Channel} (hz : Encodes z T) :
    1 ≤ baseWidth z ∧ Scalar.log2 T.output ≤ baseWidth z ∧
    ∀ r : ℕ, (T.power r).input * (T.power r).output * 4 ≤ 2^((r+1) * baseWidth z) := by
  have head : T.output ≤ baseWidth z := by
    rw [baseWidth, hz.dims.1, hz.dims.2]
    have h := Nat.mul_le_mul_right T.output T.input_pos
    change 1 * T.output ≤ T.input * T.output at h
    rw [one_mul] at h
    omega
  have big : T.input * T.output * 4 ≤ 2 ^ baseWidth z := by
    rw [baseWidth, hz.dims.1, hz.dims.2]
    exact (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
  refine ⟨T.output_pos.trans_le head, ?_, ?_⟩
  · have h : (T.output : ℝ) ≤ (2 : ℝ)^baseWidth z := by
      exact_mod_cast head.trans (Nat.lt_pow_self (by decide : 1 < (2:ℕ))).le
    rw [Scalar.log2, div_le_iff₀ Scalar.log_two_pos]
    have log := Real.log_le_log (by exact_mod_cast T.output_pos) h
    rwa [Real.log_pow] at log
  · intro r
    change T.input^(r+1) * T.output^(r+1) * 4 ≤ _
    rw [Nat.mul_comm (r+1), pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left big (r+1))
    rw [mul_pow, mul_pow]
    apply Nat.mul_le_mul_left
    simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ r+1 by omega)

set_option maxHeartbeats 1200000 in
/-- The compiler only receives rational arrays, dimensions and parameters.
The surrounding construction handles Choi input, powers and rate normalization. -/
theorem sharing_of_family (compile : FamilyCompiler) : SharingConstruction := by
  intro N hN δ hδ
  obtain ⟨z,hz,hN⟩ := hN
  have hd : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨s,hs⟩ := exists_nat_gt (1 / (δ : ℝ))
  have hs' : 1 ≤ (δ : ℝ) * s := by linarith [(div_lt_iff₀ hd).mp hs]
  let b := fun i => baseWidth (z i)
  let r := fun t : Trial => copies t * b t.1
  let L := fun t : Trial => count s (b t.1) (copies t)
  let code := fun t : Trial => ((z t.1).power t.2).rebuild
  have hb : Computable b := width_rec.comp hz
  have hr : Computable r := Primrec.nat_mul.to_comp.comp copies_computable (hb.comp Computable.fst)
  have hL : Computable L := Primrec.nat_add.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const s) (Computable.succ.comp hr))
  have hcode : Computable code := MatrixCode.rebuild_rec.to_comp.comp
    (MatrixCode.power_rec.to_comp.comp (hz.comp Computable.fst) Computable.snd)
  obtain ⟨T,M,hT,hM,cert⟩ := compile.from_codes (fun t => (N t.1).power t.2) code hcode
    (fun t => (hN t.1).power t.2) r L hr hL (fun t => (width_spec (hN t.1)).2.2 t.2)
  have room (t : Trial) : 1 ≤ r t := Nat.mul_pos (Nat.succ_pos _) (width_spec (hN t.1)).1
  have valid (t) : Nonempty (Implementation (T t) (M t) (r t) (L t)) :=
    (Classical.choice (cert t)).implements (room t) (by unfold L count; omega)
  let imp := fun t => Classical.choice (valid t)
  have rates (t : Trial) (n : ℕ) :
      (offset s (b t.1) (copies t) : ℝ) - ((N t.1).power t.2).h n ≤ (M t).q n ∧
      (M t).c n ≤ (offset s (b t.1) (copies t) : ℝ) - ((N t.1).power t.2).h n +
      (((N t.1).power t.2).h n + 1) / count s (b t.1) (copies t) := by
    letI := (imp t).finite
    letI := (imp t).decidable
    have a := (proposition_two _ _ (imp t).recipe (imp t).coordinates
      (by unfold L count; omega) (imp t).branches).1 n
    rw [((hN t.1).power t.2).h_eq (hT t)]
    exact ⟨a.1,a.2.2.2⟩
  refine sharing_of_sizes N M hM _ hd s hs' b hb (fun i => (width_spec (hN i)).2.1)
    ?_ (fun t => (imp t).sizes.2) (fun t n => (rates t n).1) (fun t n => (rates t n).2)
  intro t
  have hi : (T t).input = ((N t.1).power t.2).input :=
    (hT t).dims.1.symm.trans ((hN t.1).power t.2).dims.1
  rw [(imp t).sizes.1, hi]
  exact le_rfl

end
end Noncomputability.Sharing
end

/- Noncomputability.NumberedRecipe -/
section
/-! # Lexicographic coordinates for a one-use sharing channel

The key is the least significant part of each index. On the output the
next digit selects the gate and the last digit selects the omission.
Only the traced-out environment uses an arbitrary enumeration.

The Choi formula uses rational entries of the source Kraus matrices
and rational conjugation coefficients of the gates. It neither evaluates
square roots nor requires rational gate matrices.
-/
noncomputable section
namespace Noncomputability.Sharing

open Nonadditivity Channels Finset
set_option synthInstance.maxSize 4096

variable {b L k d : ℕ}

/-- Use precisely the first T.env words in the given enumeration. -/
def wordEmbed (T : Channel) (w : Word b ≃ Fin (2^b)) (fit : T.env ≤ 2^b) :
    Fin T.env ↪ Words b 1 :=
  (Fin.castLEEmb fit).trans (w.symm.trans (oneCoordinate _).symm).toEmbedding

theorem wordEmbed_val (T : Channel) (w : Word b ≃ Fin (2^b)) (fit : T.env ≤ 2^b)
    (i : Fin T.env) : (w (wordEmbed T w fit i 0)).val = i.val := by
  change (w (w.symm (Fin.castLE fit i))).val = _
  rw [w.apply_symm_apply]
  rfl

/-- Input is a data digit followed by a key digit. -/
def inputNumber (d : ℕ) (e : Key b L ≃ Fin (2^(b*(2*L)))) :
    Fin d × Keys b 1 L ≃ Fin (d * 2^(b*(2*L))) :=
  ((Equiv.refl _).prodCongr ((oneCoordinate _).trans e)).trans finProdFinEquiv

/-- Output is an omission digit, a gate digit, then a retained key digit. -/
def outputNumber (k : ℕ) (e : Key b L ≃ Fin (2^(b*(2*L)))) :
    (Fin (2*L+1) × Fin k) × Keys b 1 L ≃ Fin ((2*L+1)*k * 2^(b*(2*L))) :=
  (finProdFinEquiv.prodCongr ((oneCoordinate _).trans e)).trans finProdFinEquiv

theorem inputNumber_val (e : Key b L ≃ Fin (2^(b*(2*L))))
    (i : Fin d) (a : Keys b 1 L) :
    (inputNumber d e (i,a)).val = (e (a 0)).val + 2^(b*(2*L)) * i.val := rfl

theorem outputNumber_val (e : Key b L ≃ Fin (2^(b*(2*L))))
    (j : Fin (2*L+1)) (f : Fin k) (a : Keys b 1 L) :
    (outputNumber k e ((j,f),a)).val =
      (e (a 0)).val + 2^(b*(2*L)) * (f.val + k * j.val) := rfl

section Numbering
variable (T : Channel) (w : Word b ≃ Fin (2^b)) (e : Key b L ≃ Fin (2^(b*(2*L))))
    (fit : T.env ≤ 2^b) (p : FlagLaw (Fin k)) (U : Fin k → LocalGate b L)

/-- The ordinary finite channel in the prescribed input and output orders. -/
def numberedRecipe : Channel where
  input := T.input * 2^(b*(2*L))
  output := (2*L+1)*k * 2^(b*(2*L))
  env := Fintype.card ((Fin (2*L+1) × Fin k) × Fin T.output × Words b 1)
  input_pos := Nat.mul_pos T.input_pos (by positivity)
  output_pos := by
    haveI : Nonempty (Fin k) := p.nonempty
    have hk : 0 < k := by simpa using Fintype.card_pos (α := Fin k)
    positivity
  kraus := (((singleRecipe (wordEmbed T w fit) p U).channel T.kraus).reindex
    (inputNumber T.input e) (outputNumber k e)).reindexKraus (Fintype.equivFin _)

/-- Forget the numbering to recover the sharing recipe on its three registers. -/
def numberedRelabel :
    Channel.Relabel (numberedRecipe T w e fit p U).kraus
      ((singleRecipe (wordEmbed T w fit) p U).channel T.kraus) where
  input := (inputNumber T.input e).symm
  output := (outputNumber k e).symm
  env := (Fintype.equivFin _).symm
  eq _ _ _ := rfl

end Numbering

/-- Zero-pad the finite rational Kraus array in the chosen word order. -/
def paddedA (w : Word b ≃ Fin (2^b)) (env : ℕ) (A : ℕ → ℕ → ℕ → ℚ)
    (z : Word b) (t i : ℕ) : ℚ :=
  if (w z).val < env then A (w z).val t i else 0

/-- The unweighted matrix-unit entry for a fixed omission and gate.
The sum traces the omitted word and the old receiver register.
The same omitted word must occur on both sides of the matrix unit. -/
def branchEntry (w : Word b ≃ Fin (2^b)) (e : Key b L ≃ Fin (2^(b*(2*L))))
    (env output : ℕ) (A : ℕ → ℕ → ℕ → ℚ) (C : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (j : Fin (2*L+1)) (f i i' : ℕ) (a c u v : Fin (2^(b*(2*L)))) : ℚ :=
  ∑ x : Word b, ∑ t : Fin output,
    let lhs := (branch b j).symm (x, e.symm u)
    let rhs := (branch b j).symm (x, e.symm v)
    paddedA w env A lhs.1 t.val i * paddedA w env A rhs.1 t.val i' *
      C f a.val c.val (e lhs.2).val (e rhs.2).val

/-- Matrix-unit entry at the flattened indices (i,x), (i',y). Distinct
flag digits force a zero entry before either Kraus sum is evaluated. -/
def numberedEntry (w : Word b ≃ Fin (2^b)) (e : Key b L ≃ Fin (2^(b*(2*L))))
    (env output : ℕ) (A : ℕ → ℕ → ℕ → ℚ) (P : ℕ → ℚ) (C : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (i : Fin (d * 2^(b*(2*L)))) (x : Fin ((2*L+1)*k * 2^(b*(2*L))))
    (i' : Fin (d * 2^(b*(2*L)))) (y : Fin ((2*L+1)*k * 2^(b*(2*L)))) : ℚ :=
  if x.divNat = y.divNat then
    P x.divNat.modNat.val / ((2*L+1 : ℕ) : ℚ) *
      branchEntry w e env output A C x.divNat.divNat x.divNat.modNat.val
        i.divNat.val i'.divNat.val i.modNat i'.modNat x.modNat y.modNat
  else 0

private theorem unit_sum {I O E : Type} [Fintype I] [DecidableEq I] [Fintype O] [Fintype E]
    (N : KrausChannel I O E) (i j : I) (x y : O) :
    N.map (Matrix.single i j 1) x y = ∑ a, N.kraus a x i * star (N.kraus a y j) := by
  rw [KrausChannel.map, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

section Entries
variable (T : Channel) (w : Word b ≃ Fin (2^b)) (e : Key b L ≃ Fin (2^(b*(2*L))))
    (fit : T.env ≤ 2^b) (p : FlagLaw (Fin k)) (U : Fin k → LocalGate b L)
    (A : ℕ → ℕ → ℕ → ℚ) (P : ℕ → ℚ) (C : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (hA : ∀ r x i, T.kraus.kraus r x i = (A r.val x.val i.val : ℂ))
    (hP : ∀ f, p.weight f = (P f.val : ℝ))
    (hC : ∀ f a c x y, (U f).val x a * star ((U f).val y c) =
      (C f.val (e a).val (e c).val (e x).val (e y).val : ℂ))

include hA in
theorem paddedA_entry (z : Word b) (t : Fin T.output) (i : Fin T.input) :
    (padEnvironment T.kraus (wordEmbed T w fit)).kraus ((oneCoordinate _).symm z) t i =
      (paddedA w T.env A z t.val i.val : ℂ) := by
  by_cases hz : (w z).val < T.env
  · let r : Fin T.env := ⟨(w z).val,hz⟩
    have hr : wordEmbed T w fit r = (oneCoordinate _).symm z := by
      change (oneCoordinate _).symm (w.symm (Fin.castLE fit r)) = _
      rw [show Fin.castLE fit r = w z from rfl, w.symm_apply_apply]
    rw [← hr]
    simp only [padEnvironment, (wordEmbed T w fit).injective.extend_apply, paddedA, if_pos hz]
    exact hA r t i
  · have hn : (oneCoordinate _).symm z ∉ Set.range (wordEmbed T w fit) := by
      rintro ⟨r,hr⟩
      have eq : (w z).val = r.val :=
        (congrArg (fun v : Words b 1 => (w (v 0)).val) hr.symm).trans (wordEmbed_val T w fit r)
      exact hz (eq.trans_lt r.isLt)
    simp [padEnvironment, Function.extend_apply' _ _ _ hn, paddedA, hz]

include hA hC in
theorem numbered_branch (j : Fin (2*L+1)) (f : Fin k)
    (i i' : Fin T.input) (a c u v : Fin (2^(b*(2*L)))) :
    (receiver (padEnvironment T.kraus (wordEmbed T w fit))
      (fun _ => j) (singleGate (U f))).map
      (Matrix.single (i,(oneCoordinate _).symm (e.symm a))
        (i',(oneCoordinate _).symm (e.symm c)) 1)
      ((oneCoordinate _).symm (e.symm u)) ((oneCoordinate _).symm (e.symm v)) =
    (branchEntry w e T.env T.output A C j f.val i.val i'.val a c u v : ℂ) := by
  rw [unit_sum, Fintype.sum_prod_type, sum_comm, branchEntry, Rat.cast_sum]
  refine Fintype.sum_equiv (oneCoordinate (Word b)) _ _ ?_
  intro z
  obtain ⟨x,rfl⟩ := (oneCoordinate (Word b)).symm.surjective z
  rw [Equiv.apply_symm_apply, Rat.cast_sum]
  apply sum_congr rfl
  intro t _
  let lhs := (branch b j).symm (x, e.symm u)
  let rhs := (branch b j).symm (x, e.symm v)
  let N := padEnvironment T.kraus (wordEmbed T w fit)
  change (N.kraus ((oneCoordinate _).symm lhs.1) t i * (U f).val lhs.2 (e.symm a)) *
    star (N.kraus ((oneCoordinate _).symm rhs.1) t i' * (U f).val rhs.2 (e.symm c)) =
      ((paddedA w T.env A lhs.1 t.val i.val * paddedA w T.env A rhs.1 t.val i'.val *
        C f.val a.val c.val (e lhs.2).val (e rhs.2).val : ℚ) : ℂ)
  have gate := hC f (e.symm a) (e.symm c) lhs.2 rhs.2
  rw [e.apply_symm_apply, e.apply_symm_apply] at gate
  unfold N
  rw [paddedA_entry T w fit A hA, paddedA_entry T w fit A hA, star_mul,
    star_ratCast, Rat.cast_mul, Rat.cast_mul, ← gate]
  ac_rfl

theorem numbered_unflatten (i : Fin (T.input * 2^(b*(2*L))))
    (x : Fin ((2*L+1)*k * 2^(b*(2*L))))
    (i' : Fin (T.input * 2^(b*(2*L))))
    (y : Fin ((2*L+1)*k * 2^(b*(2*L)))) :
    (numberedRecipe T w e fit p U).choi (i,x) (i',y) =
    ((singleRecipe (wordEmbed T w fit) p U).channel T.kraus).map
      (Matrix.single ((inputNumber T.input e).symm i) ((inputNumber T.input e).symm i') 1)
      ((outputNumber k e).symm x) ((outputNumber k e).symm y) := by
  let q := numberedRelabel T w e fit p U
  let N := (singleRecipe (wordEmbed T w fit) p U).channel T.kraus
  change (numberedRecipe T w e fit p U).kraus.map (Matrix.single i i' 1) x y = _
  erw [unit_sum, unit_sum]
  exact q.env.sum_comp (fun a => N.kraus a (q.output x) (q.input i) *
    star (N.kraus a (q.output y) (q.input i')))

include hA hP hC in
/-- Choi entries in integer coordinates, with only rational operations
on the three supplied tables. No index of the traced-out flag occurs. -/
theorem numbered_choi (i : Fin (T.input * 2^(b*(2*L))))
    (x : Fin ((2*L+1)*k * 2^(b*(2*L))))
    (i' : Fin (T.input * 2^(b*(2*L))))
    (y : Fin ((2*L+1)*k * 2^(b*(2*L)))) :
    (numberedRecipe T w e fit p U).choi (i,x) (i',y) =
      (numberedEntry w e T.env T.output A P C i x i' y : ℂ) := by
  let s := singleRecipe (wordEmbed T w fit) p U
  let flag : Fin ((2*L+1)*k) ≃ Fin (2*L+1) × Fin k := finProdFinEquiv.symm
  let key : Fin (2^(b*(2*L))) → Keys b 1 L := fun z => (oneCoordinate _).symm (e.symm z)
  rw [numbered_unflatten]
  change (s.channel T.kraus).map
    (Matrix.single (i.divNat,key i.modNat) (i'.divNat,key i'.modNat) 1)
    (flag x.divNat,key x.modNat) (flag y.divNat,key y.modNat) = _
  rw [Recipe.channel, sharing, flagged_entry, numberedEntry]
  by_cases h : x.divNat = y.divNat
  · rw [if_pos (congrArg flag h), if_pos h, Rat.cast_mul]
    have wt : (s.law.weight (flag x.divNat) : ℂ) =
        ((P x.divNat.modNat.val / ((2*L+1 : ℕ) : ℚ) : ℚ) : ℂ) := by
      change ((p.weight x.divNat.modNat / (Fintype.card (Fin (2*L+1)) : ℝ) : ℝ) : ℂ) = _
      rw [Fintype.card_fin, hP]
      push_cast
      rfl
    rw [wt]
    exact congrArg (_ * ·) (numbered_branch T w e fit U A C hA hC
      x.divNat.divNat x.divNat.modNat i.divNat i'.divNat i.modNat i'.modNat x.modNat y.modNat)
  · rw [if_neg (flag.injective.ne h), if_neg h, Rat.cast_zero]

end Entries
end Noncomputability.Sharing
end
end

/- Noncomputability.BinaryOps -/
section
/-!
# Decoding a branch of the binary sharing permutation

The omitted word and the retained rows determine the original data word
by their sum in characteristic two. Inserting the omitted word restores
the full list. The first 2L entries, translated by the data word, give
the original key register.
-/

namespace Noncomputability.Binary
open Sharing Survival

/-- Add the m rows coordinatewise in the binary field. -/
def rowSum (b m k : ℕ) : ℕ :=
  pack 2 b fun j ↦ (∑ i : Fin m, rowBit b k i j) % 2

/-- Read position i of the list obtained by inserting x at j. -/
def inserted (b j x k i : ℕ) : ℕ :=
  if i = j then x else if i < j then row b k i else row b k (i - 1)

def branchData (b L x k : ℕ) : ℕ := wordAdd b x (rowSum b (2 * L) k)

def branchKey (b L j x k : ℕ) : ℕ :=
  pack (2 ^ b) (2 * L) fun i ↦ wordAdd b (inserted b j x k i) (branchData b L x k)

section Correctness

variable {b m L : ℕ}

theorem rowSum_eq (k : Rows b m) :
    rowSum b m (rowsEquiv b m k).val = (wordEquiv b (∑ i, k i)).val := by
  apply pack_word
  intro j
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp [Finset.sum_apply]

theorem inserted_eq (j : Fin (m + 1)) (x : Word b) (k : Rows b m) (i : Fin (m + 1)) :
    inserted b j (wordEquiv b x) (rowsEquiv b m k) i =
      (wordEquiv b (Fin.insertNth (α := fun _ ↦ Word b) j x k i)).val := by
  by_cases e : i = j
  · subst i
    simp [inserted]
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq e
  rw [Fin.insertNth_apply_succAbove, inserted, if_neg (fun h ↦ e (Fin.ext h))]
  by_cases h : r.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (show r.castSucc.val < j.val from h),
      Fin.val_castSucc, row_eq]
  · have hle : j.val ≤ r.val := not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h), Fin.val_succ,
      if_neg (show ¬r.val + 1 < j.val by omega), Nat.add_sub_cancel, row_eq]

theorem branchData_eq (j : Fin (2*L+1)) (x : Word b) (k : Key b L) :
    branchData b L (wordEquiv b x).val (rowsEquiv b (2*L) k).val =
      (wordEquiv b ((branch b j).symm (x,k)).1).val := by
  rw [branchData, rowSum_eq, wordAdd_eq, branch_decode]

theorem branchKey_eq (j : Fin (2*L+1)) (x : Word b) (k : Key b L) :
    branchKey b L j.val (wordEquiv b x).val (rowsEquiv b (2*L) k).val =
      (rowsEquiv b (2*L) ((branch b j).symm (x,k)).2).val := by
  apply pack_rows
  intro i
  have hi := inserted_eq j x k i.castSucc
  rw [Fin.val_castSucc] at hi
  rw [hi, branchData_eq j x k, wordAdd_eq]
  rfl

end Correctness

section Recursive
open Primrec

variable {α : Type} [Primcodable α] {b m L j x k i : α → ℕ}

private theorem column_comp (hb : Primrec b) (hm : Primrec m)
    (hk : Primrec k) (hj : Primrec j) :
    Primrec fun a ↦ (∑ r : Fin (m a), rowBit (b a) (k a) r (j a)) % 2 :=
  nat_mod.comp (sum_rec (f := fun a r ↦ rowBit (b a) (k a) r (j a)) hm
    (rowBit_rec (hb.comp fst) (hk.comp fst) snd (hj.comp fst)).to₂) (const 2)

theorem rowSum_comp (hb : Primrec b) (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a ↦ rowSum (b a) (m a) (k a) :=
  pack_rec (f := fun a t ↦ (∑ r : Fin (m a), rowBit (b a) (k a) r t) % 2)
    (const 2) hb (column_comp (hb.comp fst) (hm.comp fst) (hk.comp fst) snd).to₂

theorem inserted_comp (hb : Primrec b) (hj : Primrec j) (hx : Primrec x)
    (hk : Primrec k) (hi : Primrec i) :
    Primrec fun a ↦ inserted (b a) (j a) (x a) (k a) (i a) :=
  Primrec.ite (Primrec.eq.comp hi hj) hx (Primrec.ite (nat_lt.comp hi hj)
    (row_rec hb hk hi) (row_rec hb hk (nat_sub.comp hi (const 1))))

theorem branchData_comp (hb : Primrec b) (hL : Primrec L) (hx : Primrec x) (hk : Primrec k) :
    Primrec fun a ↦ branchData (b a) (L a) (x a) (k a) :=
  wordAdd_rec hb hx (rowSum_comp hb (nat_mul.comp (const 2) hL) hk)

theorem branchKey_comp (hb : Primrec b) (hL : Primrec L) (hj : Primrec j)
    (hx : Primrec x) (hk : Primrec k) :
    Primrec fun a ↦ branchKey (b a) (L a) (j a) (x a) (k a) :=
  pack_rec (f := fun a i ↦ wordAdd (b a) (inserted (b a) (j a) (x a) (k a) i)
    (branchData (b a) (L a) (x a) (k a))) (pow_rec.comp (const 2) hb)
    (nat_mul.comp (const 2) hL)
    (wordAdd_rec (hb.comp fst)
      (inserted_comp (hb.comp fst) (hj.comp fst) (hx.comp fst) (hk.comp fst) snd)
      ((branchData_comp hb hL hx hk).comp fst)).to₂

theorem branchData_rec : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ branchData p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  branchData_comp fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))

theorem branchKey_rec : Primrec fun p : ℕ × ℕ × ℕ × ℕ × ℕ ↦
    branchKey p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  branchKey_comp fst (fst.comp snd) (fst.comp (snd.comp snd))
    (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd)))

end Recursive
end Noncomputability.Binary
end

/- Noncomputability.EntryCompiler -/
section
/-!
# Computing the Choi table of the numbered sharing channel

Split each index into its data, key and flag digits. Within one branch
use binary decoding on both sides of the matrix unit and trace the same
omitted word on each side. All arithmetic is on signed fractions.
-/

namespace Noncomputability.Sharing
open Binary
set_option synthInstance.maxSize 4096

namespace Entry

abbrev KrausTable := Trial × ℕ × ℕ × ℕ → Fraction
abbrev ProbTable := Trial × ℕ → Fraction
abbrev GateTable := Trial × ℕ × ℕ × ℕ × ℕ × ℕ → Fraction

private def padValue (r env : ℕ) (a : Fraction) : Fraction :=
  if r < env then a else (0,0,0)

private def sameFlag (u v : ℕ) (a : Fraction) : Fraction :=
  if u = v then a else (0,0,0)

private theorem pad_rat (r env : ℕ) (a : Fraction) :
    (padValue r env a).rat = if r < env then a.rat else 0 := by
  by_cases h : r < env <;> simp [padValue, h, Fraction.rat]

variable (A : KrausTable) (P : ProbTable) (C : GateTable)

/-- One summand of the partial trace in a fixed branch. -/
def term (t : Trial) (b L env j f i i' a c u v x o : ℕ) : Fraction :=
  let r := branchData b L x u
  let s := branchData b L x v
  let w := branchKey b L j x u
  let z := branchKey b L j x v
  ((padValue r env (A (t,r,o,i))).times (padValue s env (A (t,s,o,i')))).times
    (C (t,f,a,c,w,z))

def traced (t : Trial) (b L env output j f i i' a c u v : ℕ) : Fraction :=
  Fraction.sum (2^b) fun x => Fraction.sum output fun o =>
    term A C t b L env j f i i' a c u v x o

/-- Total function on natural indices, including indices outside the matrix. -/
def value (t : Trial) (b L k env output i x i' y : ℕ) : Fraction :=
  let d := 2^(b*(2*L))
  let f := x / d % k
  sameFlag (x / d) (y / d) (((P (t,f)).over (2*L+1)).times
    (traced A C t b L env output (x / d / k) f (i / d) (i' / d)
      (i % d) (i' % d) (x % d) (y % d)))

section Correctness
variable {b L k d : ℕ} (t : Trial) (env output : ℕ)

theorem traced_eq (j : Fin (2*L+1)) (f i i' : ℕ) (a c u v : Fin (2^(b*(2*L)))) :
    (traced A C t b L env output j f i i' a c u v).rat =
    branchEntry (wordEquiv b) (rowsEquiv b (2*L)) env output
      (fun r o z => (A (t,r,o,z)).rat) (fun g r s w z => (C (t,g,r,s,w,z)).rat)
      j f i i' a c u v := by
  rw [traced, Fraction.rat_sum, branchEntry]
  symm
  refine Fintype.sum_equiv (wordEquiv b) _ _ ?_
  intro x
  rw [Fraction.rat_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  have hd (y : Fin (2^(b*(2*L)))) :
      branchData b L (wordEquiv b x) y =
      (wordEquiv b ((branch b j).symm (x,(rowsEquiv b (2*L)).symm y)).1).val := by
    simpa only [Equiv.apply_symm_apply] using
      branchData_eq j x ((rowsEquiv b (2*L)).symm y)
  have hk (y : Fin (2^(b*(2*L)))) :
      branchKey b L j (wordEquiv b x) y =
      (rowsEquiv b (2*L) ((branch b j).symm (x,(rowsEquiv b (2*L)).symm y)).2).val := by
    simpa only [Equiv.apply_symm_apply] using
      branchKey_eq j x ((rowsEquiv b (2*L)).symm y)
  simp only [term, Fraction.rat_times, pad_rat, hd, hk, paddedA]

theorem value_eq (i : Fin (d * 2^(b*(2*L)))) (x : Fin ((2*L+1)*k * 2^(b*(2*L))))
    (i' : Fin (d * 2^(b*(2*L)))) (y : Fin ((2*L+1)*k * 2^(b*(2*L)))) :
    (value A P C t b L k env output i x i' y).rat =
    numberedEntry (wordEquiv b) (rowsEquiv b (2*L)) env output
      (fun r o z => (A (t,r,o,z)).rat) (fun g => (P (t,g)).rat)
      (fun g r s w z => (C (t,g,r,s,w,z)).rat) i x i' y := by
  rw [numberedEntry]
  change (sameFlag x.divNat.val y.divNat.val
    (((P (t,x.divNat.modNat)).over (2*L+1)).times
      (traced A C t b L env output x.divNat.divNat x.divNat.modNat i.divNat i'.divNat
        i.modNat i'.modNat x.modNat y.modNat))).rat = _
  rw [sameFlag]
  by_cases h : x.divNat = y.divNat
  · rw [if_pos (congrArg Fin.val h), if_pos h, Fraction.rat_times,
      Fraction.rat_over _ _ (Nat.succ_pos _), traced_eq]
  · rw [if_neg (fun he => h (Fin.ext he)), if_neg h]
    simp [Fraction.rat]

end Correctness

section Computation
open Computable
variable {α : Type} [Primcodable α] {t : α → Trial}
  {b L k env output j f i i' a c u v x y o : α → ℕ}

open Primrec in
private theorem pad_rec : Primrec (fun r : ℕ × ℕ × Fraction => padValue r.1 r.2.1 r.2.2) :=
  Primrec.ite (nat_lt.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd) (Primrec.const (0,0,0))

open Primrec in
private theorem same_rec : Primrec (fun r : ℕ × ℕ × Fraction => sameFlag r.1 r.2.1 r.2.2) :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd) (Primrec.const (0,0,0))

variable {A : KrausTable} {P : ProbTable} {C : GateTable}

private theorem term_comp (hA : Computable A) (hC : Computable C) (ht : Computable t)
    (hb : Computable b) (hL : Computable L) (he : Computable env)
    (hj : Computable j) (hf : Computable f) (hi : Computable i) (hi' : Computable i')
    (ha : Computable a) (hc : Computable c) (hu : Computable u) (hv : Computable v)
    (hx : Computable x) (ho : Computable o) :
    Computable fun r => term A C (t r) (b r) (L r) (env r) (j r) (f r) (i r) (i' r)
      (a r) (c r) (u r) (v r) (x r) (o r) := by
  have hr := branchData_rec.to_comp.comp (hb.pair (hL.pair (hx.pair hu)))
  have hs := branchData_rec.to_comp.comp (hb.pair (hL.pair (hx.pair hv)))
  have hw := branchKey_rec.to_comp.comp (hb.pair (hL.pair (hj.pair (hx.pair hu))))
  have hz := branchKey_rec.to_comp.comp (hb.pair (hL.pair (hj.pair (hx.pair hv))))
  have h0 := hA.comp (ht.pair (hr.pair (ho.pair hi)))
  have h1 := hA.comp (ht.pair (hs.pair (ho.pair hi')))
  have h2 := hC.comp (ht.pair (hf.pair (ha.pair (hc.pair (hw.pair hz)))))
  have h3 := Fraction.times_rec.to_comp.comp (pad_rec.to_comp.comp (hr.pair (he.pair h0)))
    (pad_rec.to_comp.comp (hs.pair (he.pair h1)))
  exact (Fraction.times_rec.to_comp.comp h3 h2).of_eq fun _ => rfl

private theorem traced_comp (hA : Computable A) (hC : Computable C) (ht : Computable t)
    (hb : Computable b) (hL : Computable L) (he : Computable env) (ho : Computable output)
    (hj : Computable j) (hf : Computable f) (hi : Computable i) (hi' : Computable i')
    (ha : Computable a) (hc : Computable c) (hu : Computable u) (hv : Computable v) :
    Computable fun r => traced A C (t r) (b r) (L r) (env r) (output r) (j r) (f r)
      (i r) (i' r) (a r) (c r) (u r) (v r) := by
  have h := term_comp hA hC (ht.comp (fst.comp fst)) (hb.comp (fst.comp fst))
    (hL.comp (fst.comp fst)) (he.comp (fst.comp fst)) (hj.comp (fst.comp fst))
    (hf.comp (fst.comp fst)) (hi.comp (fst.comp fst)) (hi'.comp (fst.comp fst))
    (ha.comp (fst.comp fst)) (hc.comp (fst.comp fst)) (hu.comp (fst.comp fst))
    (hv.comp (fst.comp fst)) (snd.comp fst) snd
  have inner := Fraction.sum_comp (ho.comp fst) h.to₂
  exact Fraction.sum_comp (pow_rec.to_comp.comp (const 2) hb) inner.to₂

theorem value_comp (hA : Computable A) (hP : Computable P) (hC : Computable C)
    (ht : Computable t) (hb : Computable b) (hL : Computable L) (hk : Computable k)
    (he : Computable env) (ho : Computable output)
    (hi : Computable i) (hx : Computable x) (hi' : Computable i') (hy : Computable y) :
    Computable fun r => value A P C (t r) (b r) (L r) (k r) (env r) (output r)
      (i r) (x r) (i' r) (y r) := by
  have h2 := Primrec.nat_mul.to_comp.comp (const 2) hL
  have hd := pow_rec.to_comp.comp (const 2) (Primrec.nat_mul.to_comp.comp hb h2)
  have hX := Primrec.nat_div.to_comp.comp hx hd
  have hY := Primrec.nat_div.to_comp.comp hy hd
  have hj := Primrec.nat_div.to_comp.comp hX hk
  have hf := Primrec.nat_mod.to_comp.comp hX hk
  have hp := Fraction.over_rec.to_comp.comp (hP.comp (ht.pair hf)) (succ.comp h2)
  have hm := traced_comp hA hC ht hb hL he ho hj hf
    (Primrec.nat_div.to_comp.comp hi hd) (Primrec.nat_div.to_comp.comp hi' hd)
    (Primrec.nat_mod.to_comp.comp hi hd) (Primrec.nat_mod.to_comp.comp hi' hd)
    (Primrec.nat_mod.to_comp.comp hx hd) (Primrec.nat_mod.to_comp.comp hy hd)
  have h := same_rec.to_comp.comp (hX.pair (hY.pair (Fraction.times_rec.to_comp.comp hp hm)))
  exact h.of_eq fun _ => rfl

end Computation
end Entry

set_option maxHeartbeats 1000000 in
/-- The Choi description is uniformly computable from exact entries of
the Kraus array, flag probabilities and gate conjugations. In particular
neither the entries of a gate nor square roots of probabilities are inputs. -/
theorem described_numbered (T : Trial → Channel) (b L k : Trial → ℕ)
    (fit : ∀ t, (T t).env ≤ 2^(b t)) (p : ∀ t, FlagLaw (Fin (k t)))
    (U : ∀ t, Fin (k t) → LocalGate (b t) (L t))
    (A : Entry.KrausTable) (P : Entry.ProbTable) (C : Entry.GateTable)
    (hi : Computable fun t => (T t).input) (ho : Computable fun t => (T t).output)
    (he : Computable fun t => (T t).env)
    (hb : Computable b) (hL : Computable L) (hk : Computable k)
    (ha : Computable A) (hp : Computable P) (hc : Computable C)
    (hA : ∀ t r x i, (T t).kraus.kraus r x i = ((A (t,r,x,i)).rat : ℂ))
    (hP : ∀ t f, (p t).weight f = ((P (t,f)).rat : ℝ))
    (hC : ∀ t f a c x y, (U t f).val x a * star ((U t f).val y c) =
      ((C (t,f,rowsEquiv (b t) (2*L t) a, rowsEquiv (b t) (2*L t) c,
        rowsEquiv (b t) (2*L t) x, rowsEquiv (b t) (2*L t) y)).rat : ℂ)) :
    Described (fun t => numberedRecipe (T t) (wordEquiv (b t)) (rowsEquiv (b t) (2*L t))
      (fit t) (p t) (U t)) := by
  let M := fun t => numberedRecipe (T t) (wordEquiv (b t)) (rowsEquiv (b t) (2*L t))
    (fit t) (p t) (U t)
  let E := fun z : Trial × ℕ × ℕ × ℕ × ℕ =>
    Entry.value A P C z.1 (b z.1) (L z.1) (k z.1) (T z.1).env (T z.1).output
      z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have h2 := Primrec.nat_mul.to_comp.comp (Computable.const 2) hL
  have hd := pow_rec.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp hb h2)
  have hI : Computable (fun t => (M t).input) :=
    (Primrec.nat_mul.to_comp.comp hi hd).of_eq fun _ => rfl
  have hO : Computable (fun t => (M t).output) :=
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.succ.comp h2) hk) hd).of_eq fun _ => rfl
  have hE : Computable E := by
    exact Entry.value_comp ha hp hc Computable.fst (hb.comp Computable.fst)
      (hL.comp Computable.fst) (hk.comp Computable.fst) (he.comp Computable.fst)
      (ho.comp Computable.fst) (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  refine described_of_entries M E hI hO hE ?_
  intro t i x j y
  refine (numbered_choi (T t) (wordEquiv (b t)) (rowsEquiv (b t) (2*L t))
    (fit t) (p t) (U t) (fun r o a => (A (t,r,o,a)).rat) (fun f => (P (t,f)).rat)
    (fun f a c u v => (C (t,f,a,c,u,v)).rat) (hA t) (hP t) (hC t) i x j y).trans ?_
  exact congrArg (fun q : ℚ => (q : ℂ))
    (Entry.value_eq A P C t (T t).env (T t).output i x j y).symm

end Noncomputability.Sharing
end

/- Noncomputability.Uniform -/
section
/-!
# Uniform sharing from the input Choi table

The search chooses rational probabilities and signed permutations of Pauli
labels. Their action determines every entry of the conjugation map. The
unitaries implementing this action are used only to prove correctness.
-/

namespace Noncomputability
namespace Sharing
open Binary FlagTables Survival RealPauli
set_option synthInstance.maxSize 4096

private theorem gate_table_rec :
    Primrec fun z : ℕ × ℕ × Table × ℕ × ℕ × ℕ × ℕ × ℕ =>
      coeff z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
        z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2 := by
  open Primrec in
    exact coeff_rec fst (fst.comp snd) (fst.comp (snd.comp snd))
      (fst.comp (snd.comp (snd.comp snd))) (fst.comp (snd.comp (snd.comp (snd.comp snd))))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
      (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))

set_option maxHeartbeats 400000 in
theorem family_compiler : FamilyCompiler := by
  intro T A b L hi ho he ha hA hb hL fit
  obtain ⟨tables,ht,valid⟩ := select_tables
  let m := fun t => 2*L t
  let w := fun t => tables (b t,m t)
  let k := fun t => (w t).1
  let e := fun t => labelEquiv (b t) (m t)
  have hw : ∀ t, Valid (e t) (w t) := fun t => valid (b t,m t)
  choose g U hg law action using fun t => Valid.realize (e t) (w t) (hw t)
  let p : ∀ t, FlagLaw (Fin (k t)) := fun t =>
    ⟨fun i => ((weight (w t) i).rat : ℝ),(law t).nonneg,(law t).sum⟩
  let P : Entry.ProbTable := fun z => weight (w z.1) z.2
  let C : Entry.GateTable := fun z => coeff (b z.1) (m z.1) (w z.1)
    z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
  have hm : Computable m := Primrec.nat_mul.to_comp.comp (Computable.const 2) hL
  have comp : Computable w := ht.comp (hb.pair hm)
  have hk : Computable k := Computable.fst.comp comp
  have hp : Computable P := ((weight_rec Primrec.fst Primrec.snd).to_comp.comp
    ((comp.comp Computable.fst).pair Computable.snd)).of_eq fun _ => rfl
  have hc : Computable C := (gate_table_rec.to_comp.comp
    ((hb.comp Computable.fst).pair ((hm.comp Computable.fst).pair
      ((comp.comp Computable.fst).pair Computable.snd)))).of_eq fun _ => rfl
  let M := fun t => numberedRecipe (T t) (wordEquiv (b t)) (rowsEquiv (b t) (m t))
    (fit t) (p t) (U t)
  refine ⟨M,described_numbered T b L k fit p U A P C hi ho he hb hL hk ha hp hc hA
    (fun _ _ => rfl) ?_,?_⟩
  · intro t f a c x y
    have heq : (g t f).val.toFun = move (labelEquiv (b t) (2*L t)) (w t) f := hg t f
    dsimp only [C,m]
    rw [coeff_eq, ← heq]
    exact entry_product _ _ _ (action t f) a c x y
  · intro t
    exact ⟨{ embed := wordEmbed (T t) (wordEquiv (b t)) (fit t)
             k := k t
             bound := (hw t).1
             p := p t
             U := U t
             g := g t
             signs := fun i => phase (e t) (w t) i
             law := law t
             action := action t
             coordinates := numberedRelabel (T t) (wordEquiv (b t)) (rowsEquiv (b t) (m t))
               (fit t) (p t) (U t) }⟩

end Sharing
end Noncomputability
end


