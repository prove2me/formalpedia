-- Prove2me | solution 1 for GlobalTheory.LFun.valuation_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:28.913922+00:00
-- url     : https://prove2.me/submissions/efafa74a-8581-4af5-ac5c-16128c765eec

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_9a.hex_f0.Thm_GlobalTheory_LFun_valuation_up
import Theorems.hex_84.hex_84.Thm_GlobalTheory_LFun_eq_of_not_isSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif unif_spec aboveF upF)
open Neutral.B1 (finiteSingle localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.QuadSymbol (normGroup mem_normGroup_iff_form)
variable {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)}
variable {σ : E ≃ₐ[F] E} {δ : F} {b : Module.Basis (Fin 2) F E}
namespace GlobalTheory.LFun
theorem _root_.solution (h2 : Module.finrank F E = 2) (hσ : σ ≠ 1) (hb : σ (b 1) = -b 1)
    (h1 : b 1 * b 1 = algebraMap F E δ) (hv : ¬ IsSplit (E := E) v) (h : w.under (𝓞 F) = v) (p q : F) :
    v.valuation F (p ^ 2 - δ * q ^ 2) ^ w.asIdeal.ramificationIdx (𝓞 F) =
      w.valuation E (algebraMap F E p + algebraMap F E q * b 1) ^ 2 := by
  obtain ⟨u, hu, -⟩ := GlobalTheory.Mem.Chr.existsUnique_conjPl σ.toRingEquiv w
  obtain rfl := eq_of_not_isSplit hv
    (((GlobalTheory.Mem.Chr.under_eq_iff_conjPl σ h2 hσ w u).2 (Or.inr hu)).trans h) h
  have e : u.valuation E (σ (algebraMap F E p + algebraMap F E q * b 1)) = _ := hu _
  rw [← valuation_up h, pow_two (u.valuation E _)]
  nth_rw 1 [← e]
  rw [← map_mul (u.valuation E), map_add σ, map_mul σ, hb, σ.commutes, σ.commutes, map_sub, map_mul, ← h1, map_pow,
    map_pow]
  congr 1
  ring
end GlobalTheory.LFun
