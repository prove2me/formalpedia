-- Prove2me | solution 1 for GlobalTheory.CommonScale.exists_split_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:48:05.287125+00:00
-- url     : https://prove2.me/submissions/6664285e-0361-407f-a4a7-7fc31967db75

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_3b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCommonScaleLatticePairsSplitPrime
import Theorems.hex_08.hex_90.Thm_GlobalTheory_CommonScale_coprime_of_ne
import Theorems.hex_44.hex_e7.Thm_GlobalTheory_CommonScale_coprime_span
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open Formalism.L2.Th1.H Formalism.L2.KerInert.RepComb
noncomputable section
open GlobalTheory GlobalTheory.CommonScale
namespace GlobalTheory.CommonScale
theorem _root_.solution {R : Type} [CommRing R] {κ : Type} (P : Ideal R) (hP : P.IsMaximal) (c : R) (hc : c ∉ P)
    (S : Finset κ) (f g : κ → Ideal R) (hf : ∀ q ∈ S, (f q).IsMaximal ∧ P ≠ f q)
    (hg : ∀ q ∈ S, (g q).IsMaximal ∧ P ≠ g q) (M : ℕ) :
    ∃ x ∈ P ^ M, ∃ j : R, x + j = 1 ∧ j ∈ Ideal.span {c} ∧ (∀ q ∈ S, j ∈ f q) ∧ (∀ q ∈ S, j ∈ g q) := by
  have hcop : IsCoprime (P ^ M) (Ideal.span {c} * (∏ q ∈ S, f q) * ∏ q ∈ S, g q) := by
    apply IsCoprime.pow_left
    refine IsCoprime.mul_right (IsCoprime.mul_right (coprime_span hP hc) ?_) ?_
    · exact IsCoprime.prod_right fun q hq => coprime_of_ne hP (hf q hq).1 (hf q hq).2
    · exact IsCoprime.prod_right fun q hq => coprime_of_ne hP (hg q hq).1 (hg q hq).2
  rw [Ideal.isCoprime_iff_sup_eq] at hcop
  have h1 : (1 : R) ∈ P ^ M ⊔ (Ideal.span {c} * (∏ q ∈ S, f q) * ∏ q ∈ S, g q) := by
    rw [hcop]; exact Submodule.mem_top
  obtain ⟨x, hx, j, hj, hxj⟩ := Submodule.mem_sup.1 h1
  refine ⟨x, hx, j, hxj, Ideal.mul_le_left (Ideal.mul_le_left hj), fun q hq => ?_, fun q hq => ?_⟩
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le (f := f) hq)) (Ideal.mul_le_right (Ideal.mul_le_left hj))
  · exact (Ideal.prod_le_inf.trans (Finset.inf_le (f := g) hq)) (Ideal.mul_le_right hj)
end GlobalTheory.CommonScale
