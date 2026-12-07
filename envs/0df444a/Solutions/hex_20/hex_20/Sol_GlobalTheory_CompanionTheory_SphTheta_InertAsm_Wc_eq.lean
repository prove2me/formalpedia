-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertAsm.Wc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:40:18.881748+00:00
-- url     : https://prove2.me/submissions/a588e829-e016-4246-9121-bec6a5690f83

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Theorems.hex_8f.hex_1f.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_intInd_congr
import Theorems.hex_3b.hex_75.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_char_congr
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_e1.hex_1d.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_norm
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertAsm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E]
  [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)]
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (modulus_norm modulus_algebraMap)
namespace GlobalTheory.CompanionTheory.SphTheta.InertAsm
theorem _root_.solution {χ : AddChar F Circle} {σ : E ≃ₐ[F] E} {μ : Measure E} {c : Eˣ →* ℂˣ}
    (hc : IsUnramifiedChar c)
    (hform : ∀ (g : GL (Fin 2) F) (t : Eˣ), Algebra.norm F (t : E) = (g.val).det →
      GL2LocalData.rW χ σ μ 1 (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1)
        (fun x => intInd (x * (t : E))) 1 =
      (((modulus (mRow g) : ℝ)⁻¹ : ℝ) : ℂ) * GL2LocalData.nsg E (mRow g) * (χ (xRow g) : ℂ) *
        intInd ((t : E) * algebraMap F E (mRow g)⁻¹))
    (g : GL (Fin 2) F) (t : Eˣ) (ht : Algebra.norm F (t : E) = (g.val).det) :
    GL2LocalData.Wc χ σ μ 1 c intInd g = val χ c g t := by
  have h : ∃ t : Eˣ, Algebra.norm F (t : E) = (g.val).det := ⟨t, ht⟩
  have hm : modulus (h.choose : E) = modulus (t : E) := by
    rw [← modulus_norm (K := F), ← modulus_norm (K := F) (t : E), h.choose_spec, ht]
  rw [GL2LocalData.Wc, dif_pos h, hform g _ h.choose_spec, val, char_congr c hc hm,
    intInd_congr (x := (h.choose : E) * algebraMap F E (mRow g)⁻¹)
      (y := (t : E) * algebraMap F E (mRow g)⁻¹) (by rw [modulus_mul, modulus_mul, hm])]
end GlobalTheory.CompanionTheory.SphTheta.InertAsm
