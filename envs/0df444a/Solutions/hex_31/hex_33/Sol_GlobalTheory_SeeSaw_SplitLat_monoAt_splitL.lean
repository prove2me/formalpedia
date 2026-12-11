-- Prove2me | solution 1 for GlobalTheory.SeeSaw.SplitLat.monoAt_splitL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:46:50.120658+00:00
-- url     : https://prove2.me/submissions/62ba38da-c1cd-4815-9235-459b77700424

import Mathlib
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_5c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevAtZ
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionCoreProjMulCoreEqOne
import Theorems.hex_f6.hex_36.Thm_GlobalTheory_SeeSaw_SplitLat_mem_splitL
import Theorems.hex_5a.hex_49.Thm_GlobalTheory_SeeSaw_SplitLat_rat_mulVec_mem_latV
import Theorems.hex_42.hex_f8.Thm_GlobalTheory_SeeSaw_SplitLat_e_mem
import Theorems.hex_7d.hex_ac.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_i__mem_cce4b0ebb6aa
import Theorems.hex_58.hex_ff.Thm_P2M_GlobalTheory_SeeSaw_SplitLat_e__mem_d31f08f5b9e7
import Theorems.hex_36.hex_71.Thm_GlobalTheory_SeeSaw_SplitLat_single_mem_of_mem
import Theorems.hex_eb.hex_63.Thm_GlobalTheory_SeeSaw_SplitLat_colProj_mulVec
import Theorems.hex_a0.hex_64.Thm_GlobalTheory_SeeSaw_SplitLat_colMul_rat
import Theorems.hex_ea.hex_f0.Thm_GlobalTheory_SeeSaw_SplitLat_mulVec_eq_sum_colMul
import Theorems.hex_1e.hex_c0.Thm_Formalism_FourierDecayAlt_P_A6x6_e_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_42.hex_0b.Thm_P2M_Formalism_MainNotions_S_Lem_Comparison__e_mem_1442a80150cc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.LatPair GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.SplitLat
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
variable (d : HypDec S S₀ ρ)
variable {d} {L₀ : Lat S₀} {𝔟 : ℕ → FI D}
variable (d L₀ 𝔟)
namespace GlobalTheory.SeeSaw.SplitLat
theorem _root_.solution (v : Pl D) : MonoAt d (splitL d L₀ 𝔟) L₀ v := by
  have hX : ∀ i : Fin ρ, ∀ x ∈ splitL d L₀ 𝔟, colProj d.qX d.e i *ᵥ x ∈ splitL d L₀ 𝔟 := fun i x hx => by
    rw [colProj_mulVec]
    exact e_mem (single_mem_of_mem (I := fun j => (𝔟 j : Submodule (𝓞 D.host.E) D.host.E)) i
      (((mem_splitL d L₀ 𝔟 x).1 hx).1 i))
  have hY : ∀ i : Fin ρ, ∀ x ∈ splitL d L₀ 𝔟, colProj d.qY d.e' i *ᵥ x ∈ splitL d L₀ 𝔟 := fun i x hx => by
    rw [colProj_mulVec]
    exact e'_mem (single_mem_of_mem (I := fun j => dualC (𝔟 j)) i (((mem_splitL d L₀ 𝔟 x).1 hx).2.2 i))
  intro y
  constructor
  · intro hy
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · change colMul (rat d.e) i ((rat d.qX *ᵥ y) i) ∈ _
      rw [colMul_rat]
      exact rat_mulVec_mem_latV _ (hX i) _ hy
    · change colMul (rat d.e') i ((rat d.qY *ᵥ y) i) ∈ _
      rw [colMul_rat]
      exact rat_mulVec_mem_latV _ (hY i) _ hy
    · exact rat_mulVec_mem_latV d.q0 (fun x hx => ((mem_splitL d L₀ 𝔟 x).1 hx).2.1) _ hy
  · rintro ⟨h1, h3, h2⟩
    have e : y = d.jX *ᵥ (d.pX *ᵥ y) + d.j0 *ᵥ (d.p0 *ᵥ y) + d.jY *ᵥ (d.pY *ᵥ y) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec,
        d.sum_eq_one, Matrix.one_mulVec]
    rw [e, mulVec_eq_sum_colMul d.jX, mulVec_eq_sum_colMul d.jY]
    refine add_mem (add_mem (sum_mem fun i _ => h1 i) ?_) (sum_mem fun i _ => h3 i)
    exact rat_mulVec_mem_latV d.i₀ (fun x hx => i₀_mem hx) _ h2
end GlobalTheory.SeeSaw.SplitLat
