-- Prove2me | Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProduct
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProduct
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:31.377627+00:00
-- url     : https://prove2.me/theorems/d2bdb758-6ca3-5697-8af2-fa3a6c100836
-- title:
--   Local Langlands Speh Product
-- statement:
--   Definitions and structural lemmas for Local Langlands Speh Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalLanglandsSpehProduct.lean

import Mathlib
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_d5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLeStatement
import Definitions.hex_6a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProductsStatement
import Definitions.hex_bc.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLanglandsQuotientOfIrreducibleUnitarySegmentPrStatement
import Definitions.hex_d3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsQuotientOfSpehTypeProductIsLStatement
import Definitions.hex_d0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSegmentsLanglandsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.Gal Formalism.ConjugateSelfDual IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
  GlobalTheory.CuspRep GlobalTheory.DefiniteBC
namespace GlobalTheory.SpehRec
section Sum
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end Sum
end GlobalTheory.SpehRec
end


