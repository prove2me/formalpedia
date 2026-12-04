-- Prove2me | solution 1 for GlobalTheory.PlaceIdem.val_inv_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:25:35.646296+00:00
-- url     : https://prove2.me/submissions/14198e50-b326-466f-9b49-ed256bd68ae4

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceIdem
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.PlaceIdem
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {x : 𝓞 E} (hx : x ≠ 0) :
    Valued.v ((algebraMap E (Af E) ((x : E)⁻¹)) P) ≤ 1 ↔ x ∉ P.asIdeal := by
  have h2 : Valued.v ((algebraMap E (Af E) ((x : E)⁻¹)) P) = P.valuation E ((x : E)⁻¹) :=
    P.valuedAdicCompletion_eq_valuation' _
  have h0 : P.valuation E (x : E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact fun h => hx (RingOfIntegers.ext h)
  rw [h2, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h0), ← not_lt]
  exact not_congr (HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) P x)
end GlobalTheory.PlaceIdem
