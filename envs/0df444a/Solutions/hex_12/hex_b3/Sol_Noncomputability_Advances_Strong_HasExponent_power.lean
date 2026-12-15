-- Prove2me | solution 1 for Noncomputability.Advances.Strong.HasExponent.power
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:21:15.629515+00:00
-- url     : https://prove2.me/submissions/f9cbf6a6-2f0b-4dbd-9f53-bed7be6e454d

import Definitions.hex_89.hex_ac.Def_NCCode05
import Definitions.hex_b4.hex_45.Def_NCSharing04
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_ab.hex_3d.Def_NCOperators
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_e2.hex_6b.Def_NCModel
import Definitions.hex_28.hex_57.Def_NCChannels

/- Advances.Strong.Power -/
section
/-! # Relabeling a code and grouping channel uses -/

noncomputable section
namespace Noncomputability.Advances.Strong
open Nonadditivity Entropy Channels RegularizedHolevo Channel
open Filter Topology
open scoped ComplexOrder

section Relabel
variable {I O K J P L : Type}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype K]
  [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype L]
  {N : KrausChannel I O K} {M : KrausChannel J P L}

def Achievable (T : KrausChannel I O K) (m : ℕ) (p : ℝ) : Prop :=
  ∃ (ρ : Fin m → DensityMatrix I) (E : Fin m → Matrix O O ℂ),
    (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧
    p = (∑ i, ((T.output (ρ i)).matrix * E i).trace.re) / (m : ℝ)

theorem Achievable.relabel {m : ℕ} {p : ℝ} (h : Achievable N m p)
    (e : Relabel N M) : Achievable M m p := by
  obtain ⟨ρ,E,hE,hI,rfl⟩ := h
  let A := Matrix.reindexAlgEquiv ℂ ℂ e.output
  refine ⟨fun i => (ρ i).reindex e.input, fun i => A (E i),
    fun i => (hE i).submatrix _, ?_, ?_⟩
  · rw [← map_sum, hI, map_one]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.state]
    change _ = (A (N.output (ρ i)).matrix * A (E i)).trace.re
    rw [← map_mul]
    exact congrArg Complex.re (e.output.symm.sum_comp
      (fun j => ((N.output (ρ i)).matrix * E i) j j)).symm

theorem success_relabel (e : Relabel N M) (m : ℕ) : success N m = success M m := by
  change sSup {p | Achievable N m p} = sSup {p | Achievable M m p}
  exact congrArg sSup (Set.ext fun _ => ⟨fun h => Achievable.relabel h e,
    fun h => Achievable.relabel h e.symm⟩)

end Relabel

theorem block_power (T : Channel) (r : ℝ) (m n : ℕ) :
    block (T.power m) (↑(m + 1 : ℕ) * r) n = block T r (grouped m n) := by
  rw [block, block, success_relabel (T.regroup m n), count, count, grouped_succ,
    Nat.cast_mul, mul_left_comm, mul_assoc]

theorem HasExponent.power {T : Channel} {r e : ℝ} (h : HasExponent T r e) (m : ℕ) :
    HasExponent (T.power m) (↑(m + 1 : ℕ) * r) (↑(m + 1 : ℕ) * e) := by
  unfold HasExponent at *
  refine (tendsto_const_nhds.mul (h.comp (grouped_tendsto m))).congr fun n => ?_
  simp only [Function.comp_apply, block_power, grouped_succ, Nat.cast_mul]
  have hm : (↑(m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end Noncomputability.Advances.Strong
end
end

open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong

theorem solution : ∀ {T : Channel} {r e : ℝ} (h : HasExponent T r e) (m : ℕ),
    HasExponent (T.power m) (↑(m+1:ℕ)*r) (↑(m+1:ℕ)*e) :=
  @Noncomputability.Advances.Strong.HasExponent.power
