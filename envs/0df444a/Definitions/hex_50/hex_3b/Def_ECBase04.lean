-- Prove2me | Definitions.hex_50.hex_3b.Def_ECBase04
-- name    : ECBase04
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:16:20.106644+00:00
-- url     : https://prove2.me/theorems/503b10d1-efb6-559c-bf8c-f6887f2a3d79
-- title:
--   Entropy of classical flags
-- statement:
--   Let $S$ denote von Neumann entropy in nats. If a state has diagonal blocks $p_f\rho_f$ indexed by a classical register $f$ and vanishing off-diagonal blocks, its entropy is
--   $$
--   -\sum_f p_f\ln p_f+\sum_f p_f S(\rho_f).
--   $$
--   The proof converts the entropy identity in bits to nats. If a channel has all its output entropies in the interval $[\ell,u]$, its Holevo quantity is at most $u-\ell$ in the same units.
-- source:
--   Jinzhao Wang, Classical capacity of quantum channels is extensively superadditive, Lean sources at https://github.com/JWang226/Non-additivity-of-Classical-Capacities/tree/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap. Adapted for Lean 4.33.1 from QITState, FlagEntropy.

import Definitions.hex_ca.hex_a2.Def_ECBase02
import Definitions.hex_f7.hex_aa.Def_ECQit04

section

/- CapacityGap.QITState -/
/-! Entropy conversion between QIT states (bits) and the channel model (nats). -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy

theorem shannon_bits_to_nats {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    (-(∑ i, QIT.xlog2 (p i))) * Real.log 2 = shannon p := by
  rw [neg_mul, Finset.sum_mul, shannon]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i = 0 <;>
    simp [QIT.xlog2, QIT.log2, h, (Real.log_pos one_lt_two).ne', mul_assoc, div_eq_mul_inv]

variable {d : Type*} [Fintype d] [DecidableEq d]

def toState (ρ : DensityMatrix d) : QIT.State d := ⟨ρ.matrix, ρ.positive, ρ.normalized⟩

theorem toState_entropy (ρ : DensityMatrix d) :
    (toState ρ).vonNeumann * Real.log 2 = ρ.vonNeumann :=
  shannon_bits_to_nats ρ.weights

end Nonadditivity.FlagEntropy
end
end

section

/- CapacityGap.FlagEntropy -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy Channels StateEnsembles
open scoped Matrix NNReal
variable {d F : Type*} [Fintype d] [DecidableEq d] [Fintype F] [DecidableEq F]

theorem entropy_of_flags (w : F → ℝ) (hw : ∀ f, 0 ≤ w f) (hs : ∑ f, w f = 1)
    (s : F → DensityMatrix d) (τ : DensityMatrix (F × d))
    (diag : ∀ f i j, τ.matrix (f,i) (f,j) = (w f : ℂ) * (s f).matrix i j)
    (off : ∀ f g, f ≠ g → ∀ i j, τ.matrix (f,i) (g,j) = 0) :
    τ.vonNeumann = shannon w + ∑ f, w f * (s f).vonNeumann := by
  let pr (f : F) : ℝ≥0 := ⟨w f, hw f⟩
  have hpr : ∑ f, pr f = 1 := by
    apply Subtype.ext
    change ((∑ f, pr f : ℝ≥0) : ℝ) = 1
    rw [NNReal.coe_sum]
    exact hs
  let E : QIT.Ensemble F d := ⟨pr, hpr, fun f => toState (s f)⟩
  have eq : toState τ = E.cqState := by
    apply QIT.State.ext
    ext ⟨f,i⟩ ⟨g,j⟩ : 1
    change τ.matrix (f,i) (g,j) = QIT.Classical.block E.cqState.matrix f g i j
    by_cases h : f = g
    · subst g; rw [QIT.Classical.cqState_block_self, diag]; rfl
    · rw [QIT.Classical.cqState_block_ne E h, off f g h]; rfl
  rw [← toState_entropy, eq, QIT.cqState_vonNeumann, add_mul]
  change (-(∑ i, QIT.xlog2 (w i))) * Real.log 2 +
      (∑ i, w i * (toState (s i)).vonNeumann) * Real.log 2 = _
  rw [shannon_bits_to_nats, Finset.sum_mul]
  simp only [mul_assoc, toState_entropy]

theorem range_holevo {a c k : Type*} [Fintype a] [Nonempty a] [DecidableEq a]
    [Fintype c] [DecidableEq c] [Fintype k] (T : KrausChannel a c k) (l u : ℝ)
    (bound : ∀ ρ, l ≤ (T.output ρ).vonNeumann ∧ (T.output ρ).vonNeumann ≤ u) : T.holevo ≤ u-l := by
  obtain ⟨s, hs⟩ := T.outputs_nonempty
  have nonempty : (Set.range fun e : Ensemble T.outputs => e.information).Nonempty :=
    ⟨_, singleton s hs, rfl⟩
  apply csSup_le nonempty
  rintro _ ⟨e, rfl⟩
  have pre (i : Fin e.size) : ∃ a, T.output a = e.state i := e.state_mem i
  choose input hi using pre
  let τ := DensityMatrix.mixture e.weight e.weight_nonneg e.weight_sum input
  have eq : (T.output τ).matrix = e.average.matrix := by
    change T.linearMap (∑ i, (e.weight i : ℂ) • (input i).matrix) = ∑ i, (e.weight i : ℂ) • (e.state i).matrix
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg ((e.weight i : ℂ) • ·) (congrArg DensityMatrix.matrix (hi i))
  have upper := (bound τ).2
  rw [DensityMatrix.ext eq] at upper
  have lower : l ≤ ∑ i, e.weight i * (e.state i).vonNeumann := calc
    l = ∑ i, e.weight i * l := by rw [← Finset.sum_mul, e.weight_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hi i) ▸ (bound (input i)).1) (e.weight_nonneg i)
  exact sub_le_sub upper lower
end Nonadditivity.FlagEntropy
end
end


