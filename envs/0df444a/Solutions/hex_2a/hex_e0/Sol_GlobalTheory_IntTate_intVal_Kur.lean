-- Prove2me | solution 1 for GlobalTheory.IntTate.intVal_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:49:08.402905+00:00
-- url     : https://prove2.me/submissions/6be20070-a520-4ef3-9f16-c02c56dbcdab

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_54.hex_4d.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Kur_iff
import Theorems.hex_9c.hex_9c.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_norm_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
open ReciprocityTheory.DiscreteGroups.LocalClassField
namespace GlobalTheory.IntTate
theorem _root_.solution : IntVal (MaximalUnramifiedExtension l ⊥) := by
  intro a ha
  obtain ⟨n, hn, h⟩ := (mem_Kur_iff (K := ⊥) inferInstance _).1 a.2
  obtain ⟨y, hy, e⟩ := norm_Kn l ⊥ inferInstance hn h
  obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 hy
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero, norm_eq_zero] at e
    exact ha (Subtype.ext e)
  refine ⟨b.valuation, ?_⟩
  rw [e, PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation hb, inv_zpow']
end GlobalTheory.IntTate
