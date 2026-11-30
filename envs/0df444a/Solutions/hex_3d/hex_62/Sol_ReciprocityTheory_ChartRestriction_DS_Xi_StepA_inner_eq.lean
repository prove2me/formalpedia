-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.StepA.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:01:22.206257+00:00
-- url     : https://prove2.me/submissions/b727c93c-7794-435b-b559-b20360abe68d

import Definitions.hex_1f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergRankOneDecomposition
import Definitions.hex_25.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_RankOneLeviComm
import Definitions.hex_da.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HpkNegMp
import Definitions.hex_24.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_EIntBound
import Definitions.hex_8a.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HeisenbergFactsOfInductiveInput
import Theorems.hex_44.hex_ab.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heisenbergFacts_of_inductiveInput
import Theorems.hex_cb.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_FsE_meas
import Theorems.hex_fa.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_EInt_meas
import Theorems.hex_ce.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heis_left
import Theorems.hex_7c.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_EInt_K
import Theorems.hex_bb.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_gN_cont
import Theorems.hex_49.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_inv_mul
import Theorems.hex_6f.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_UH_mul_inv
import Theorems.hex_5b.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_gN_cont
import Theorems.hex_62.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_gN_unitary
import Theorems.hex_6e.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_heisenberg_rankOne_decomposition
import Theorems.hex_a1.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_mem
import Theorems.hex_55.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lev_mul
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
import Theorems.hex_d6.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_yx_ga
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Xi.StepA
theorem _root_.solution (hB2 : InductiveHeisenbergInputs) (hIW : IW) (hT : TLeft) (hk : 1 ≤ k) (A : ℝ) (s : Fin (1 + r' + 1) → ℝ)
    (μ₁ : Measure (Mt k r')) (hμ₁ : IsHaarOn (GV k r') μ₁) (x : HPar k r') (c : ℂ) (hc : c ≠ 0) :
    ∫⁻ g, (∫⁻ x', ENNReal.ofReal (gN (oneStep k r' x c (Matrix.of g) x') ^ (-A))) *
        FsE k r' (fun l => s (sc r' l)) (Matrix.of g) ∂μ₁ =
      ENNReal.ofReal (Psi k r' s x) * Qf k r' A (fun l => s (sc r' l)) μ₁ (c * (Dx k r' x : ℂ)) := by
  obtain ⟨-, -, hHCL, -, -, hHH, -, -, -, -, -⟩ := heisenbergFacts_of_inductiveInput hB2
  obtain ⟨κ, hκ, m, hm, z, hdec, hga⟩ := heisenberg_rankOne_decomposition hB2 hIW k r' hk x c hc
  have hG0 := (yx_ga hB2 hIW k r' hk x).1
  have hdec' : (heis0 k r' x)⁻¹ * w0 k r' c =
      κ * w0 k r' (c * (Dx k r' x : ℂ)) * ιLev k 1 r' m * heis0 k r' z := hdec
  have hpt : ∀ g : Mt k r', Matrix.of g ∈ GV k r' →
      ∫⁻ x', ENNReal.ofReal (gN (oneStep k r' x c (Matrix.of g) x') ^ (-A)) =
        EInt k r' A (c * (Dx k r' x : ℂ)) (m * Matrix.of g) := by
    intro g hg
    obtain ⟨z2, hz2⟩ : ∃ z2 : HPar k r', z2 = ((Matrix.of g)⁻¹ *ᵥ z.1, z.2) := ⟨_, rfl⟩
    have hcomm : heis0 k r' z * ιLev k 1 r' (Matrix.of g) = ιLev k 1 r' (Matrix.of g) * heis0 k r' z2 := by
      have h1 := hHCL k r' (Matrix.of g) hg z2
      have h2 : ((Matrix.of g *ᵥ z2.1, z2.2) : HPar k r') = z := by
        rw [hz2]; dsimp only; rw [mulVec_mulVec, UH_mul_inv k r' hg, one_mulVec]
      rw [h2] at h1
      rw [← h1, Matrix.mul_assoc, UH_inv_mul k (1 + r') (lev_mem k r' hg), Matrix.mul_one]
    have hmat : ∀ x', oneStep k r' x c (Matrix.of g) x' =
        κ * (w0 k r' (c * (Dx k r' x : ℂ)) * ιLev k 1 r' (m * Matrix.of g) * (heis0 k r' z2 * heis0 k r' x')) := by
      intro x'
      unfold oneStep
      rw [hdec', Matrix.mul_assoc (κ * w0 k r' (c * (Dx k r' x : ℂ)) * ιLev k 1 r' m) (heis0 k r' z)
        (ιLev k 1 r' (Matrix.of g)), hcomm, lev_mul]
      simp only [Matrix.mul_assoc]
    simp only [hmat, gN_unitary k (1 + r') hκ.2]
    have h3 := gN_cont k (1 + r')
    have hF : Measurable fun n : Mt k (1 + r') =>
        ENNReal.ofReal (gN (w0 k r' (c * (Dx k r' x : ℂ)) * ιLev k 1 r' (m * Matrix.of g) * Matrix.of n) ^ (-A)) :=
      ((by fun_prop : Continuous fun n : Mt k (1 + r') =>
        gN (w0 k r' (c * (Dx k r' x : ℂ)) * ιLev k 1 r' (m * Matrix.of g) * Matrix.of n)).measurable.pow_const
          _).ennreal_ofReal
    exact heis_left k r' hHH _ hF z2
  have hconc : ∀ᵐ g ∂μ₁, Matrix.of g ∈ GV k r' := by
    rw [ae_iff]; exact hμ₁.conc
  have hl : Measurable (lmulM m : Mt k r' → Mt k r') :=
    (by unfold lmulM; fun_prop : Continuous (lmulM m : Mt k r' → Mt k r')).measurable
  have hli : Measurable (lmulM m⁻¹ : Mt k r' → Mt k r') :=
    (by unfold lmulM; fun_prop : Continuous (lmulM m⁻¹ : Mt k r' → Mt k r')).measurable
  have hG : Measurable (fun g : Mt k r' => EInt k r' A (c * (Dx k r' x : ℂ)) (Matrix.of g) *
      FsE k r' (fun l => s (sc r' l)) (m⁻¹ * Matrix.of g)) :=
    (EInt_meas k r' A _).mul ((FsE_meas k r' (fun l => s (sc r' l))).comp hli)
  have e : ∀ g : Mt k r', m⁻¹ * (m * Matrix.of g) = Matrix.of g := fun g => by
    rw [← Matrix.mul_assoc, UH_inv_mul k r' hm, Matrix.one_mul]
  calc ∫⁻ g, (∫⁻ x', ENNReal.ofReal (gN (oneStep k r' x c (Matrix.of g) x') ^ (-A))) *
        FsE k r' (fun l => s (sc r' l)) (Matrix.of g) ∂μ₁
      = ∫⁻ g, EInt k r' A (c * (Dx k r' x : ℂ)) (Matrix.of (lmulM m g)) *
          FsE k r' (fun l => s (sc r' l)) (m⁻¹ * Matrix.of (lmulM m g)) ∂μ₁ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hconc] with g hg
        rw [hpt g hg]
        show _ = EInt k r' A (c * (Dx k r' x : ℂ)) (m * Matrix.of g) *
          FsE k r' (fun l => s (sc r' l)) (m⁻¹ * (m * Matrix.of g))
        rw [e]
    _ = ∫⁻ g, EInt k r' A (c * (Dx k r' x : ℂ)) (Matrix.of g) *
          FsE k r' (fun l => s (sc r' l)) (m⁻¹ * Matrix.of g) ∂(μ₁.map (lmulM m)) := (lintegral_map hG hl).symm
    _ = ∫⁻ g, EInt k r' A (c * (Dx k r' x : ℂ)) (Matrix.of g) *
          FsE k r' (fun l => s (sc r' l)) (m⁻¹ * Matrix.of g) ∂μ₁ := by rw [hμ₁.left m hm]
    _ = ENNReal.ofReal (fsR k r' (fun l => s (sc r' l)) m) *
          Qf k r' A (fun l => s (sc r' l)) μ₁ (c * (Dx k r' x : ℂ)) :=
        hT k r' (fun l => s (sc r' l)) μ₁ (fun g => EInt k r' A (c * (Dx k r' x : ℂ)) (Matrix.of g)) hk hμ₁
          (EInt_meas k r' A _) (fun κ' hκ' g => EInt_K k r' A _ hκ' (Matrix.of g)) m hm
    _ = ENNReal.ofReal (Psi k r' s x) * Qf k r' A (fun l => s (sc r' l)) μ₁ (c * (Dx k r' x : ℂ)) := by
        congr 1; congr 1
        unfold fsR Psi
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [eq_div_of_mul_eq hG0.ne' (hga l)]
end ReciprocityTheory.ChartRestriction.DS.Xi.StepA
