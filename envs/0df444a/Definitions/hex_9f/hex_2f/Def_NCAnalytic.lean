-- Prove2me | Definitions.hex_9f.hex_2f.Def_NCAnalytic
-- name    : NCAnalytic
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:58:16.134481+00:00
-- url     : https://prove2.me/theorems/9f2f3c8a-85c0-54e1-84a2-045c9c39438e
-- title:
--   Products of ensembles and convergence of the Holevo rate
-- statement:
--   The product of two finite input ensembles yields an achievable information equal to the sum of the two component informations. Superadditivity then identifies the limit of the normalized Holevo informations with their supremum.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, Section I. Supporting results from the Nonadditivity project, HolevoTensorSuperadditivity, HolevoRateLimit and related modules.

import Definitions.hex_c4.hex_70.Def_QPCProblem
import Mathlib.Analysis.Subadditive

/- Nonadditivity.ConditionalStates -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem positive_trace_real (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A.trace.re : ℂ) = A.trace := by
  exact (Complex.eq_re_of_ofReal_le hA.trace_nonneg).symm

omit [DecidableEq ι] [Nonempty ι] in
theorem positive_trace_re_nonneg (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1

/-- Conditional state of a positive matrix, with an arbitrary fixed state on
the zero-probability branch. -/
def normalizePositive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : DensityMatrix ι :=
  if h : A.trace.re = 0 then maximallyMixed ι else
    { matrix := (((A.trace.re)⁻¹ : ℝ) : ℂ) • A
      positive := hA.smul (by exact_mod_cast inv_nonneg.mpr (positive_trace_re_nonneg A hA))
      normalized := by
        rw [Matrix.trace_smul, smul_eq_mul, ← positive_trace_real A hA]
        simp only [Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
          Complex.ofReal_one] }

/-- Renormalization exactly recovers the original positive matrix, including
the zero-trace case. -/
theorem trace_smul_normalizePositive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A.trace.re : ℂ) • (normalizePositive A hA).matrix = A := by
  by_cases h : A.trace.re = 0
  · have hz : A.trace = 0 := by rw [← positive_trace_real A hA, h]; simp
    have hzero := hA.trace_eq_zero_iff.mp hz
    simp [hzero]
  · simp only [normalizePositive, dif_neg h, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]
end Nonadditivity.Entropy
end
end

/- Nonadditivity.ConjugateChannel -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open scoped Matrix ComplexOrder
open Nonadditivity.Entropy

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ο] [DecidableEq ο] [Fintype κ]

omit [DecidableEq ο] in
@[ext] theorem ext {T S : KrausChannel ι ο κ} (h : T.kraus = S.kraus) : T = S := by
  cases T
  cases S
  cases h
  rfl
end Nonadditivity.Channels.KrausChannel
end
end

/- Nonadditivity.ActualConsequences -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.ActualConsequences

open Filter Topology
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped BigOperators Matrix ComplexOrder

attribute [instance] FiniteQuantumChannel.inputFinite FiniteQuantumChannel.inputDecidable

namespace FiniteQuantumChannel

theorem chi_nonneg (T : FiniteQuantumChannel) : 0 ≤ T.chi := T.channel.holevoBits_nonneg
end FiniteQuantumChannel
end Nonadditivity.ActualConsequences
end
end

/- Nonadditivity.RegularizedHolevo -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.ActualConsequences
open scoped Matrix ComplexOrder BigOperators

universe u

end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo

theorem chi_le_regularizedHolevo (T : FiniteQuantumChannel) : T.chi ≤ T.regularizedHolevo := by
  simpa only [normalizedPowerHolevo_zero, chi] using T.normalizedPowerHolevo_le_regularized 0

theorem regularizedHolevo_nonneg (T : FiniteQuantumChannel) : 0 ≤ T.regularizedHolevo :=
  T.chi_nonneg.trans T.chi_le_regularizedHolevo
end Nonadditivity.ActualConsequences.FiniteQuantumChannel
end
end

/- Nonadditivity.HolevoTensorSuperadditivity -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

/-- The independent product of two actual channel-output ensembles. -/
def productEnsemble (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    StateEnsembles.Ensemble (T.tensor S).outputs :=
  StateEnsembles.Ensemble.ofFinite (fun ab : Fin e.size × Fin f.size =>
    e.weight ab.1 * f.weight ab.2)
    (fun ab => mul_nonneg (e.weight_nonneg _) (f.weight_nonneg _))
    (by simp [Fintype.sum_prod_type, ← Finset.mul_sum,
      e.weight_sum, f.weight_sum])
    (fun ab => (e.state ab.1).tensor (f.state ab.2))
    (fun ab => by
      obtain ⟨ρ, hρ⟩ := e.state_mem ab.1
      obtain ⟨σ, hσ⟩ := f.state_mem ab.2
      exact ⟨ρ.tensor σ, by rw [tensor_output, hρ, hσ]⟩)

theorem productEnsemble_average (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).average = e.average.tensor f.average := by
  unfold productEnsemble
  rw [StateEnsembles.Ensemble.ofFinite_average]
  apply DensityMatrix.ext
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [DensityMatrix.mixture_matrix, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply,
    StateEnsembles.Ensemble.average, smul_eq_mul, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The information of the product ensemble is the sum of the two informations. -/
theorem productEnsemble_information (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (e : StateEnsembles.Ensemble T.outputs) (f : StateEnsembles.Ensemble S.outputs) :
    (T.productEnsemble S e f).information = e.information + f.information := by
  have hw : (∑ ab : Fin e.size × Fin f.size,
      (e.weight ab.1 * f.weight ab.2) *
        ((e.state ab.1).vonNeumann + (f.state ab.2).vonNeumann)) =
      (∑ a, e.weight a * (e.state a).vonNeumann) +
        (∑ b, f.weight b * (f.state b).vonNeumann) := by
    simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [show ∀ a b, (e.weight a * f.weight b) * (e.state a).vonNeumann =
          (e.weight a * (e.state a).vonNeumann) * f.weight b by intros; ring]
      simp [← Finset.mul_sum, f.weight_sum]
    · simp_rw [mul_assoc]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, e.weight_sum, one_mul]
  have ha := productEnsemble_average T S e f
  unfold productEnsemble at ha ⊢
  rw [StateEnsembles.Ensemble.ofFinite_average] at ha
  rw [StateEnsembles.Ensemble.ofFinite_information, ha, DensityMatrix.tensor_entropy]
  simp_rw [DensityMatrix.tensor_entropy]
  rw [hw]
  unfold StateEnsembles.Ensemble.information
  ring

/-- Holevo information is superadditive for arbitrary actual finite channels. -/
theorem holevo_tensor_superadditive [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) :
    T.holevo + S.holevo ≤ (T.tensor S).holevo := by
  have hT : (Set.range fun e : StateEnsembles.Ensemble T.outputs => e.information).Nonempty := by
    obtain ⟨ρ, hρ⟩ := T.outputs_nonempty
    exact ⟨_, StateEnsembles.singleton ρ hρ, rfl⟩
  have hS : (Set.range fun e : StateEnsembles.Ensemble S.outputs => e.information).Nonempty := by
    obtain ⟨ρ, hρ⟩ := S.outputs_nonempty
    exact ⟨_, StateEnsembles.singleton ρ hρ, rfl⟩
  apply (le_sub_iff_add_le).mp
  apply csSup_le hT
  rintro _ ⟨e, rfl⟩
  apply (le_sub_iff_add_le).mpr
  rw [add_comm]
  apply (le_sub_iff_add_le).mp
  apply csSup_le hS
  rintro _ ⟨f, rfl⟩
  apply (le_sub_iff_add_le).mpr
  rw [add_comm, ← productEnsemble_information T S e f]
  exact le_csSup (StateEnsembles.information_bddAbove _) ⟨_, rfl⟩

theorem holevoBits_tensor_superadditive
    [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η) :
    T.holevoBits + S.holevoBits ≤ (T.tensor S).holevoBits := by
  simpa only [holevoBits, add_div] using
    div_le_div_of_nonneg_right (T.holevo_tensor_superadditive S) Scalar.log_two_pos.le

@[simp] theorem holevoBits_reindex
    [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν) :
    (T.reindex ei eo).holevoBits = T.holevoBits := by rw [holevoBits, holevo_reindex]; rfl

theorem holevoBits_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevoBits = S.holevoBits := by
  rw [holevoBits, T.holevo_eq_of_map_eq S h]; rfl
end Channels.KrausChannel
end Nonadditivity
end
end

/- Nonadditivity.HolevoRateLimit -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Entropy Channels Channels.KrausChannel ActualConsequences
open Filter Topology
open scoped Kronecker Matrix

universe u

/-- Split a positive tensor chain into two positive blocks. -/
def positiveTensorSplit (ι : Type u) (m : ℕ) : (n : ℕ) →
    PositiveTensorIndex ι (m + n + 1) ≃
      PositiveTensorIndex ι m × PositiveTensorIndex ι n
  | 0 => Equiv.refl _
  | n + 1 => ((positiveTensorSplit ι m n).prodCongr (Equiv.refl ι)).trans
      (Equiv.prodAssoc _ _ _)

variable {ι ο κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- The concrete Kraus coefficients regroup under the tensor split. -/
theorem positiveTensorSplit_kraus (T : KrausChannel ι ο κ) (m n : ℕ)
    (k : PositiveTensorIndex κ (m + n + 1))
    (a : PositiveTensorIndex ο (m + n + 1))
    (b : PositiveTensorIndex ι (m + n + 1)) :
    (positiveTensorPower T (m + n + 1)).kraus k a b =
      ((positiveTensorPower T m).tensor (positiveTensorPower T n)).kraus
        (positiveTensorSplit κ m n k) (positiveTensorSplit ο m n a)
        (positiveTensorSplit ι m n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (positiveTensorPower T (m + n + 1)).kraus k.1 a.1 b.1 *
      T.kraus k.2 a.2 b.2 = _
    rw [ih]
    simp only [tensor, Matrix.kroneckerMap_apply, positiveTensorSplit,
      positiveTensorPower]
    exact mul_assoc _ _ _

/-- Regrouping tensor powers is equality of actual Kraus channels after basis
and environment relabeling. -/
theorem positiveTensorPower_split (T : KrausChannel ι ο κ) (m n : ℕ) :
    (((positiveTensorPower T (m + n + 1)).reindex
      (positiveTensorSplit ι m n) (positiveTensorSplit ο m n)).reindexKraus
        (positiveTensorSplit κ m n)) =
      (positiveTensorPower T m).tensor (positiveTensorPower T n) := by
  apply KrausChannel.ext
  funext k
  ext a b
  have h := positiveTensorSplit_kraus T m n
    ((positiveTensorSplit κ m n).symm k)
    ((positiveTensorSplit ο m n).symm a)
    ((positiveTensorSplit ι m n).symm b)
  simpa only [Equiv.apply_symm_apply] using! h

theorem positiveTensorPower_holevoBits_superadditive [Nonempty ι] [Nonempty ο]
    (T : KrausChannel ι ο κ) (m n : ℕ) :
    (positiveTensorPower T m).holevoBits + (positiveTensorPower T n).holevoBits ≤
      (positiveTensorPower T (m + n + 1)).holevoBits := by
  have h := (positiveTensorPower T m).holevoBits_tensor_superadditive (positiveTensorPower T n)
  rw [← positiveTensorPower_split] at h
  have he := holevoBits_eq_of_map_eq
    (((positiveTensorPower T (m + n + 1)).reindex
      (positiveTensorSplit ι m n) (positiveTensorSplit ο m n)).reindexKraus
        (positiveTensorSplit κ m n))
    ((positiveTensorPower T (m + n + 1)).reindex
      (positiveTensorSplit ι m n) (positiveTensorSplit ο m n))
    (fun X => reindexKraus_map _ _ X)
  rw [he, holevoBits_reindex] at h
  exact h

/-- Unnormalized actual tensor-power Holevo information, with the zero-use
value defined to be zero. Positive entries retain all actual channel data. -/
def powerHolevo (T : KrausChannel ι ο κ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (positiveTensorPower T n).holevoBits

@[simp] theorem powerHolevo_zero (T : KrausChannel ι ο κ) : powerHolevo T 0 = 0 := rfl
@[simp] theorem powerHolevo_succ (T : KrausChannel ι ο κ) (n : ℕ) :
    powerHolevo T (n + 1) = (positiveTensorPower T n).holevoBits := rfl

theorem powerHolevo_superadditive [Nonempty ι] [Nonempty ο]
    (T : KrausChannel ι ο κ) (m n : ℕ) :
    powerHolevo T m + powerHolevo T n ≤ powerHolevo T (m + n) := by
  cases m with
  | zero => simp
  | succ m =>
    cases n with
    | zero => simp
    | succ n =>
      simpa only [Nat.succ_add, Nat.add_succ, powerHolevo_succ] using
        positiveTensorPower_holevoBits_superadditive T m n

end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo
open Filter Topology

/-- The normalized Holevo informations of all positive tensor powers converge
to their supremum. This is the actual channel rate limit, proved without an
operational coding theorem or any additional analytic assumption. -/
theorem normalizedPowerHolevo_tendsto (T : FiniteQuantumChannel) :
    Tendsto (normalizedPowerHolevo T.channel) atTop (𝓝 T.regularizedHolevo) := by
  have hsub : Subadditive (fun n => -powerHolevo T.channel n) := by
    intro m n
    have h := powerHolevo_superadditive T.channel m n
    linarith
  have hb : BddBelow (Set.range fun n => -powerHolevo T.channel n / (n : ℝ)) := by
    refine ⟨-T.regularizedHolevo, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simpa using T.regularizedHolevo_nonneg
    | succ n =>
      have h := T.normalizedPowerHolevo_le_regularized n
      simpa only [powerHolevo_succ, normalizedPowerHolevo, neg_div] using neg_le_neg h
  have hlim : Tendsto (normalizedPowerHolevo T.channel) atTop (𝓝 (-hsub.lim)) := by
    have h := (hsub.tendsto_lim hb).neg.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, powerHolevo_succ, neg_div, neg_neg,
      normalizedPowerHolevo] using! h
  have he : -hsub.lim = T.regularizedHolevo := by
    apply le_antisymm
    · exact le_of_tendsto' hlim T.normalizedPowerHolevo_le_regularized
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨n, rfl⟩
      have h := hsub.lim_le_div hb (n := n + 1) (by omega)
      have h' := neg_le_neg h
      simpa only [powerHolevo_succ, neg_div, neg_neg, normalizedPowerHolevo] using h'
  rwa [he] at hlim
end Nonadditivity.ActualConsequences.FiniteQuantumChannel
end
end


