-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.mem_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:44.638231+00:00
-- url     : https://prove2.me/submissions/0582005a-30eb-4f9d-b156-c8a69bd43565

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Definitions.hex_44.hex_78.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GapStatement
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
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
theorem _root_.solution {Λ₁ Λ₂ Λ₃ : AddSubgroup V} {p : V × V} :
    p ∈ big Λ₁ Λ₂ Λ₃ ↔ ∃ t ∈ Λ₂ ⊓ Λ₃, p.1 - t ∈ Λ₁ ⊓ Λ₃ ∧ p.2 + t ∈ Λ₁ ⊓ Λ₂ := by
  unfold big
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, z, hz, rfl⟩
    obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.1 hz
    refine ⟨y.1, hy1, ?_, ?_⟩
    · simpa using hu
    · simpa [add_comm] using hy2
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨(t, p.2), ⟨ht, ?_⟩, (p.1 - t, 0), AddSubgroup.mem_map.2 ⟨p.1 - t, h1, rfl⟩, ?_⟩
    · simpa [add_comm] using h2
    · ext <;> simp
end Formalism.L2.Th1.H.Tri
