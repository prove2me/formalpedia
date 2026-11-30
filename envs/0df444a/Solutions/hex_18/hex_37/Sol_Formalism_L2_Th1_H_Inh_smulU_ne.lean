-- Prove2me | solution 1 for Formalism.L2.Th1.H.Inh.smulU_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:35.777726+00:00
-- url     : https://prove2.me/submissions/ef1bd268-2507-486e-a012-79715d11ede1

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_59.hex_29.Thm_Formalism_L2_Th1_H_Inh_cayleyGaussianIntegrals_one_fact
import Theorems.hex_34.hex_7f.Thm_Formalism_L2_Th1_H_Inh_thHalf_not
import Theorems.hex_71.hex_83.Thm_Formalism_L2_Th1_H_Inh_smulU_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)
namespace Formalism.L2.Th1.H.Inh
theorem _root_.solution (m : Type) [Nonempty m] :
    imgLat (smulU m : (m → ℂ) →ₗ[ℂ] (m → ℂ)) (stdLat L7 m) ≠ stdLat L7 m := by
  intro h
  have h1 : (fun _ => (1 : ℂ)) ∈ stdLat L7 m := by
    rw [mem_stdLat]
    intro _
    exact cayleyGaussianIntegrals_one_fact
  have h2 : smulU m (fun _ => (1 : ℂ)) ∈ stdLat L7 m := by
    rw [← h]; exact ⟨_, h1, rfl⟩
  obtain ⟨i⟩ := ‹Nonempty m›
  have h3 := (mem_stdLat _ _ _).1 h2 i
  have h4 : smulU m (fun _ => (1 : ℂ)) i = th / 2 - 1 := by
    simp only [smulU_apply, Pi.smul_apply, smul_eq_mul, uu, th_rel.1]; ring
  rw [h4] at h3
  have h6 : th / 2 ∈ L7.lattice := by simpa using add_mem h3 cayleyGaussianIntegrals_one_fact
  exact thHalf_not h6
end Formalism.L2.Th1.H.Inh
