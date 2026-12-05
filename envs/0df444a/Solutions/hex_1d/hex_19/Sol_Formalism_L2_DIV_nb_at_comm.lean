-- Prove2me | solution 1 for Formalism.L2.DIV.nb_at_comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:55:01.702253+00:00
-- url     : https://prove2.me/submissions/27e1b260-36b6-455d-8579-91cf3b59089f

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_8a.hex_e7.Thm_Formalism_L2_DIV_latticeBasisExists_holds
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_d8.hex_98.Thm_Formalism_L2_DIV_localization_mono
import Theorems.hex_dd.hex_e4.Thm_Formalism_L2_DIV_nb_entries
import Theorems.hex_31.hex_95.Thm_Formalism_L2_DIV_nb_mem_at
import Theorems.hex_8e.hex_99.Thm_Formalism_L2_DIV_nb_mem_locP
import Theorems.hex_30.hex_5a.Thm_Formalism_L2_DIV_nb_mul_smul
import Theorems.hex_83.hex_62.Thm_Formalism_L2_DIV_nb_sandwich_fam
import Theorems.hex_a2.hex_f5.Thm_Formalism_L2_DIV_nb_scale
import Theorems.hex_b7.hex_b8.Thm_Formalism_L2_DIV_nb_smul_comm
import Theorems.hex_38.hex_cf.Thm_Formalism_L2_DIV_nb_smul_mem
import Theorems.hex_77.hex_4b.Thm_Formalism_L2_DIV_polyAction_mul
import Theorems.hex_b9.hex_34.Thm_P2M_Formalism_L2_DIV_actP_smul__c5afa476f548
import Theorems.hex_b9.hex_d6.Thm_P2M_Formalism_L2_DIV_polyAction_one__f4d3cf3e4198
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem solution {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ e : 𝓞 K, e ≠ 0 ∧
      (∀ w, ∀ x ∈ nbAt lam T M w, e • x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (nabStd K lam)) ∧
      (∀ w, ∀ x ∈ nabStd K lam, e • x ∈ nbAt lam T M w) := by
  obtain ⟨c, hc0, hc1, hc2⟩ := hc
  obtain ⟨d, hd0, hd⟩ := nb_sandwich_fam M hM
  refine ⟨c * d ^ nbN lam, mul_ne_zero hc0 (pow_ne_zero _ hd0), fun w x hx => ?_, fun w x hx => ?_⟩
  · choose B hB using fun τ => latticeBasisExists_holds K n (M τ) (hM τ) w
    have h1 := localization_mono w.asIdeal hc2 ((nb_mem_at lam T M w x).1 hx B hB)
    have h2 := nb_scale w lam d B (fun τ => (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).1)
      (fun τ => (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).2) _ h1
    rw [← polyAction_mul, mul_inv_cancel, polyAction_one₂] at h2
    rw [nb_mul_smul]
    exact nb_smul_mem _ c h2
  · rw [nb_mem_at]
    intro B hB
    have h2 := nb_scale w lam d B⁻¹ (fun τ => (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).2)
      (fun τ a b => by
        have := (nb_entries w (M τ) (B τ) (hB τ) d (hd τ).1 (hd τ).2).1 a b
        simpa using this) x (lc_le_locP w _ hx)
    rw [nb_mul_smul, actP_smul₂, actP_smul₂]
    obtain ⟨s, hs, h3⟩ := (nb_mem_locP w _ _).1 h2
    refine (nb_mem_locP w _ _).2 ⟨s, hs, ?_⟩
    rw [nb_smul_comm]
    exact hc1 _ h3
