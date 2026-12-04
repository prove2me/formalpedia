-- Prove2me | solution 1 for GlobalTheory.PolarisationModuleProof.modulePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:02:02.970109+00:00
-- url     : https://prove2.me/submissions/4ad88735-0fc4-4e2b-a0dc-59524a5dc25f

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLatticeStatement
import Definitions.hex_1d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndexStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationModuleUnitDualStatement
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImaginaryGeneratorCmTypeStatement
import Definitions.hex_45.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCoprimeOfTorsionStatement
import Definitions.hex_8d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationLatticeFgStatement
import Definitions.hex_44.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscriminantMulTraceDualIntegralStatement
import Definitions.hex_f0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeIntegerInIdealStatement
import Definitions.hex_45.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationModuleStatement
import Theorems.hex_72.hex_4e.Thm_GlobalTheory_PolarisationModuleProof_gen_mul
import Theorems.hex_07.hex_a8.Thm_GlobalTheory_PolarisationModuleProof_invertible_of_isUnit
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_PolarisationModuleProof_sandwich_latMod
import Theorems.hex_56.hex_8a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PolarisationModuleIndex_polMod_mul_le
import Theorems.hex_fe.hex_8a.Thm_GlobalTheory_T_exists_imaginary_generator_cm_type
import Theorems.hex_80.hex_68.Thm_GlobalTheory_T_polarization_lattice_fg
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_T_polarization_module_unit_dual
import Theorems.hex_11.hex_e4.Thm_GlobalTheory_T_relIndex_coprime_of_torsion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex
open GlobalTheory GlobalTheory.PolarisationModuleProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PolarisationModuleProof
theorem _root_.solution {I : Type} (φ : I → E →+* ℂ) (hφ : IsCMType φ) (e₀ : ℤˣ) : ModulePart φ e₀ := by
  intro c hc y
  obtain ⟨N, hN, hO, hint⟩ := sandwich_latMod hc y
  obtain ⟨hU, hEq⟩ := GlobalTheory.T.polarization_module_unit_dual E (latMod c y) ⟨N, hN, hO, hint⟩
  have hanti : ∀ ξ ∈ polMod (latMod c y), IsCMField.complexConj E ξ = -ξ := fun ξ h => h.1
  have hFG : (dualLat (latMod c y)).toAddSubgroup.FG := hEq ▸ GlobalTheory.T.polarization_lattice_fg E (latMod c y) ⟨N, hN, hint⟩ hU
  refine ⟨invertible_of_isUnit hU, hEq, ?_, fun l hl => ⟨?_, fun ξ hξ hg => ?_⟩⟩
  · obtain ⟨ξ, hξ, hpos, -⟩ := GlobalTheory.T.exists_imaginary_generator_cm_type E (polMod (latMod c y)) hU hanti I φ hφ e₀ 2 Nat.prime_two
    exact ⟨ξ, hξ, hpos⟩
  · obtain ⟨ξ, hξ, hpos, hg⟩ := GlobalTheory.T.exists_imaginary_generator_cm_type E (polMod (latMod c y)) hU hanti I φ hφ e₀ l hl
    exact ⟨ξ, ⟨hξ, hpos⟩, hξ, hg⟩
  · have hle : mulLat ξ (latMod c y) ≤ dualLat (latMod c y) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hz
      exact polMod_mul_le _ (Submodule.mul_mem_mul hg.1 hx)
    have h5 := GlobalTheory.T.relIndex_coprime_of_torsion (mulLat ξ (latMod c y)).toAddSubgroup (dualLat (latMod c y)).toAddSubgroup l hl hle hFG
      (fun z hz => by
        obtain ⟨n, hn, h⟩ := gen_mul hg z (hEq ▸ hz)
        exact ⟨n, hn, by rw [nsmul_eq_mul]; exact h⟩)
    exact ⟨hle, h5.1, h5.2⟩
end GlobalTheory.PolarisationModuleProof
