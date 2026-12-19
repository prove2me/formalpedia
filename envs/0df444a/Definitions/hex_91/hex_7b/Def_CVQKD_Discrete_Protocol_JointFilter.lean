-- Prove2me | Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
-- name    : CVQKD_Discrete_Protocol_JointFilter
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:12:25.789604+00:00
-- url     : https://prove2.me/theorems/917bca86-6672-5aca-9ca9-a8067d7f39c9
-- title:
--   CVQKD definitions for Discrete / Protocol / JointFilter
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.JointFilter` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Regularised joint filter. A variational order proof in arbitrary Hilbert spaces, without diagonalising either marginal. Specifically, it provides `jointAdjoint`, `jointAmplitude`, `joint_apply_limit`, `joint_limit`, `joint_quarter_form`, `regScale`, `regScale_pos`, `regScale_zero`, `regularized_limit` (9 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.JointFilter` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/JointFilter.lean#L22-L76

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_a4.hex_98.Def_CVQKD_Discrete_Protocol_Regularized
import Definitions.hex_6c.hex_3c.Def_CVQKD_Discrete_Protocol_Stability
import Definitions.hex_52.hex_97.Def_CVQKD_Discrete_Protocol_Sylvester

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
namespace CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal

open MeasureTheory Filter
open scoped Topology

def regScale (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)

theorem regScale_pos (k : ℕ) : 0 < regScale k := by unfold regScale; positivity

theorem regScale_zero : Tendsto regScale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem regularized_limit : ∃ V, Tendsto
    (fun k => regularizedAdjoint hS A (regScale_pos k)) atTop (𝓝 V) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have ht := regScale_zero.sqrt
  rw [Real.sqrt_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨N,?_⟩
  intro i hi j hj
  cases le_total (regScale j) (regScale i) with
  | inl h => rw [dist_eq_norm]; exact (regularized_distance hS A _ _ h).trans_lt (hN i hi)
  | inr h => rw [dist_comm,dist_eq_norm]; exact (regularized_distance hS A _ _ h).trans_lt (hN j hj)

/-- The adjoint of the filtered amplitude, as an operator-norm limit. -/
def jointAdjoint (hS : S.IsPositive) (A : G →L[ℂ] H) : H →L[ℂ] G := (regularized_limit hS A).choose

theorem joint_limit : Tendsto (fun k => regularizedAdjoint hS A (regScale_pos k))
    atTop (𝓝 (jointAdjoint hS A)) := (regularized_limit hS A).choose_spec

theorem joint_apply_limit (x : H) :
    Tendsto (fun k => regularizedAdjoint hS A (regScale_pos k) x) atTop
      (𝓝 (jointAdjoint hS A x)) :=
  ((continuous_id.clm_apply continuous_const : Continuous (fun w : H →L[ℂ] G => w x)).tendsto
    _).comp (joint_limit hS A)

theorem joint_quarter_form (x : H) :
    4 * ‖jointAdjoint hS A x‖^2 ≤ (inner ℂ (S x) x).re :=
  le_of_tendsto (tendsto_const_nhds.mul ((joint_apply_limit hS A x).norm.pow 2))
    (Eventually.of_forall fun k => filter_quarter_form S hS A _ (regScale_pos k)
      (regularized_equation hS A (regScale_pos k)) x)

def jointAmplitude (hS : S.IsPositive) (A : G →L[ℂ] H) : G →L[ℂ] H := adjoint (jointAdjoint hS A)

end CVQKD.Discrete


