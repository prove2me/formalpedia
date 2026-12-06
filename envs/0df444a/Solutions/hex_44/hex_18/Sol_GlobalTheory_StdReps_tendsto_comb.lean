-- Prove2me | solution 1 for GlobalTheory.StdReps.tendsto_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:23:57.290169+00:00
-- url     : https://prove2.me/submissions/0069edc1-ee3e-44d3-affa-b299c7387db8

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [StarRing E]
omit [StarRing E]
theorem solution {ST : Finset (HeightOneSpectrum (𝓞 E))} (e : ST → ℕ → E) (Q : ST)
    (h1 : Tendsto (fun k => abv Q.1 (e Q k - 1)) atTop (𝓝 0))
    (h0 : ∀ P : ST, P ≠ Q → Tendsto (fun k => abv Q.1 (e P k)) atTop (𝓝 0)) (c : ST → E) :
    Tendsto (fun k => abv Q.1 (∑ P, e P k * c P - c Q)) atTop (𝓝 0) := by
  classical
  let _ : NormedField E := (abv Q.1).toNormedField
  have t : Tendsto (fun k => ∑ P, e P k * c P) atTop (𝓝 (∑ P, (if P = Q then 1 else 0) * c P)) := by
    refine tendsto_finsetSum _ fun P _ => Tendsto.mul_const _ ?_
    split_ifs with h
    · subst h
      exact tendsto_iff_norm_sub_tendsto_zero.2 h1
    · exact tendsto_zero_iff_norm_tendsto_zero.2 (h0 P h)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at t
  exact tendsto_iff_norm_sub_tendsto_zero.1 t
