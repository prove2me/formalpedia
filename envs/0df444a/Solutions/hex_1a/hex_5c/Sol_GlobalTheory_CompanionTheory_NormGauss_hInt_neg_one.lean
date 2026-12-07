-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.hInt_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:56:18.673625+00:00
-- url     : https://prove2.me/submissions/1fe384f3-7081-4f7c-89ff-2d0259da8c59

import Mathlib
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Theorems.hex_82.hex_aa.Thm_GlobalTheory_CompanionTheory_NormGauss_hInt_avg
import Theorems.hex_9f.hex_33.Thm_GlobalTheory_CompanionTheory_NormGauss_q_ne
import Theorems.hex_86.hex_c4.Thm_GlobalTheory_CompanionTheory_NormGauss_one_sub_ne
import Theorems.hex_ad.hex_65.Thm_GlobalTheory_CompanionTheory_NormGauss_card_E
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_CompanionTheory_NormGauss_intInd_of_mem
import Theorems.hex_7a.hex_6d.Thm_GlobalTheory_CompanionTheory_NormGauss_intInd_of_not_mem
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_CompanionTheory_NormGauss_mem_int_iff_ord
import Theorems.hex_25.hex_0c.Thm_GlobalTheory_CompanionTheory_NormGauss_ord_unif
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep Ad3.K.GL2LocalData
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [hE : Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) {χ : AddChar F Circle} (hχ : IsStd χ) (hχE : IsStd (chE E χ))
    (hn : ∀ ε : F, modulus ε = 1 → ∃ t : Eˣ, Algebra.norm F (t : E) = ε) {δ : F} (hδ : δ ≠ 0) (ho : ord δ = -1) :
    hInt E χ δ = -((1 + (residueCard F : ℂ)⁻¹) * (residueCard F : ℂ)⁻¹) := by
  have hav := hInt_avg h1 hχ hχE hn hδ
  have hcδ : (unifUnit F : F) * δ ≠ 0 := mul_ne_zero (unifUnit F).ne_zero hδ
  rw [intInd_of_not_mem (fun h => by have := (mem_int_iff_ord hδ).1 h; omega),
    intInd_of_mem ((mem_int_iff_ord hcδ).2 (by rw [ord_mul (unifUnit F).ne_zero hδ, ord_unif, ho]; omega)),
    card_E hE.out h1] at hav
  have hq := q_ne (F := F)
  refine mul_right_cancel₀ (one_sub_ne (F := F)) (hav.trans ?_)
  push_cast
  field_simp
  ring
end GlobalTheory.CompanionTheory.NormGauss
