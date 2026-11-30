-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.phi_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:06:32.137003+00:00
-- url     : https://prove2.me/submissions/9bf5f592-a079-42c9-a659-cdf63b6c7e3d

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.Tri
theorem _root_.solution {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
    (h4 : ∀ z ∈ Λ₃, ∀ y ∈ Λ₂, z + y ∈ Λ₁ → ∀ u' ∈ Λ₁ ⊓ Λ₃, ∀ u ∈ Λ₁ ⊓ Λ₂, ∀ t ∈ Λ₂ ⊓ Λ₃,
      psiT H α (z + u' + t) (y + u - t) = psiT H α z y) (p : pairs Λ₁ Λ₂ Λ₃) :
    phi H α Λ₁ Λ₂ Λ₃ (QuotientAddGroup.mk p) = psiT H α p.1.1 p.1.2 := by
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add ((triv Λ₁ Λ₂ Λ₃).addSubgroupOf (pairs Λ₁ Λ₂ Λ₃)) p
  have hm : (h.1.1 : V × V) ∈ triv Λ₁ Λ₂ Λ₃ := AddSubgroup.mem_addSubgroupOf.1 h.2
  obtain ⟨p1, p2, p3⟩ := p.2
  have key := h4 p.1.1 p1 p.1.2 p2 p3 0 (Λ₁ ⊓ Λ₃).zero_mem _ hm.2 _ hm.1
  unfold phi
  rw [hh, ← key]
  congr 1
  · simp
  · simp only [AddSubgroup.coe_add, Prod.snd_add]; abel
end Formalism.L2.Th1.H.Tri
