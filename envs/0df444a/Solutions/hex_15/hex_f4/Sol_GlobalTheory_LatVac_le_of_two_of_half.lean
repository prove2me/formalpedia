-- Prove2me | solution 1 for GlobalTheory.LatVac.le_of_two_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:28:40.900153+00:00
-- url     : https://prove2.me/submissions/f3b1552b-779c-4b45-912e-39c72eba3dc3

import Mathlib
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTraceStatement
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMulStatement
import Definitions.hex_7b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDualFamilySelfDualHermitianSpaceStatement
import Definitions.hex_a7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDualStatement
import Definitions.hex_cb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLatticeStatement
import Definitions.hex_6c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwoStatement
import Definitions.hex_53.hex_26.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMulStatement
import Definitions.hex_88.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ProdLeftEqMaps
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_LatVac_mul_mem_intAf
import Theorems.hex_22.hex_26.Thm_GlobalTheory_LatVac_finTens_add_left
import Theorems.hex_61.hex_aa.Thm_GlobalTheory_LatVac_finTens_zero_left
import Theorems.hex_7a.hex_7d.Thm_GlobalTheory_LatVac_tmul_smul_finTens
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_LatVac_smul_mem_latRat
import Theorems.hex_4e.hex_d4.Thm_GlobalTheory_T_exists_integral_split_idempotent_over_two
import Theorems.hex_5f.hex_66.Thm_GlobalTheory_T_one_eq_sum_placeIdempotents_over_two_add_two_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatVac
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.LatVac
theorem _root_.solution {LS : Set (Fin S.rank → D.host.E)} {LT : Set (Fin T.rank → D.host.E)}
    (G : AddSubgroup (WO S T)) (h2 : ∀ u ∈ latO S T LS LT fun _ => True, 2 • u ∈ G)
    (hh : ∀ e, IsSplitIdem D e → ∀ u ∈ latO S T LS LT fun _ => True, IsHalf e u → u ∈ G) {u : WO S T}
    (hu : u ∈ latO S T LS LT fun _ => True) : u ∈ G := by
  refine latO_induction (p := fun u => u ∈ G) ?_ (zero_mem _) (fun _ _ => add_mem) (fun _ => neg_mem) hu
  intro α hα M hM
  obtain ⟨P, hP, hs, β, hβ, h1⟩ := GlobalTheory.T.one_eq_sum_placeIdempotents_over_two_add_two_mul D.host.F
  have hv : ∀ v ∈ P, finTens (singleV D.host.F v 1 * α) M ∈ G := by
    intro v hv
    obtain ⟨e, he1, he2, he3, a, ha, b, hb, ω, he⟩ := GlobalTheory.T.exists_integral_split_idempotent_over_two D v (hP v hv)
    have hpl : IsPlaceIdem D v (pairA D.host.F 0 (singleV D.host.F v 1)) := ⟨_, rfl, (hs v).2.1, (hs v).2.2⟩
    have hsp : IsSplitIdem D e := ⟨he1, he2, v, _, hpl, he3⟩
    have hsp' : IsSplitIdem D (cA D e) :=
      ⟨by rw [← RingHom.map_mul, he1], by rw [cA_cA, mul_comm, he2], v, _, hpl, by rw [cA_cA, add_comm, he3]⟩
    have hsum : e • finTens α M + cA D e • finTens α M = finTens (singleV D.host.F v 1 * α) M := by
      rw [← add_smul, he3]
      have := tmul_smul_finTens (singleV D.host.F v 1) α 1 M
      rw [one_smul] at this
      exact this
    have m1 : e • finTens α M ∈ latO S T LS LT fun _ => True := by
      rw [he, add_smul, tmul_smul_finTens, tmul_smul_finTens, one_smul]
      exact add_mem (finTens_mem_latO (mul_mem_intAf ha hα) (smul_mem_latRat ω hM))
        (finTens_mem_latO (mul_mem_intAf hb hα) hM)
    have m2 : cA D e • finTens α M ∈ latO S T LS LT fun _ => True := by
      rw [eq_sub_of_add_eq' hsum]
      exact sub_mem (finTens_mem_latO (mul_mem_intAf (hs v).1 hα) hM) m1
    rw [← hsum]
    refine add_mem (hh e hsp _ m1 fun i j => ?_) (hh _ hsp' _ m2 fun i j => ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, he1]
    · rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hsp'.1]
  have hsumP : finTens (∑ v ∈ P, singleV D.host.F v 1 * α) M ∈ G := by
    refine Finset.sum_induction _ (fun y => finTens y M ∈ G) (fun x y hx hy => ?_) ?_ hv
    · rw [finTens_add_left]; exact add_mem hx hy
    · rw [finTens_zero_left]; exact zero_mem _
  have e : α = ∑ v ∈ P, singleV D.host.F v 1 * α + (β * α + β * α) := by
    rw [← Finset.sum_mul, ← two_mul, ← mul_assoc, ← add_mul, ← h1, one_mul]
  rw [e, finTens_add_left, finTens_add_left, ← two_nsmul]
  exact add_mem hsumP (h2 _ (finTens_mem_latO (mul_mem_intAf hβ hα) hM))
end GlobalTheory.LatVac
