-- Prove2me | solution 1 for GlobalTheory.LFun.ResEta.val_of_isInertAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:45:22.873845+00:00
-- url     : https://prove2.me/submissions/1595c6d5-abfb-43d7-8bf8-3bb3a66ab718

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
import Theorems.hex_48.hex_42.Thm_GlobalTheory_LFun_under_eq_of_isInertAt
import Theorems.hex_84.hex_84.Thm_GlobalTheory_LFun_eq_of_not_isSplit
import Theorems.hex_00.hex_72.Thm_GlobalTheory_LFun_isUnram_of_isInertAt
import Theorems.hex_1d.hex_77.Thm_GlobalTheory_LFun_ResEta_prod_val
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF
import Theorems.hex_0f.hex_a8.Thm_GlobalTheory_LFun_not_isSplit_of_isInertAt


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
open GlobalTheory.QuadSymbol (normGroup)
open GlobalTheory.IdeleNormChar (normSign signToCircle finComp infComp)
variable {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)} {η : (AF F)ˣ →* Circle}
variable {μ : (AF F ⊗[F] E)ˣ →* Circle} {k : ℕ}
namespace GlobalTheory.LFun
namespace ResEta
theorem _root_.solution (h2 : Module.finrank F E = 2) (h : ResEta F E μ k) (hw : IsInertAt F E v w)
    (hu : UnrAt μ w) : val μ w = (-1) ^ k := by
  have hv := not_isSplit_of_isInertAt hw
  have key : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → u = w := fun u hu =>
    eq_of_not_isSplit hv hu (under_eq_of_isInertAt hw)
  have e : aboveF (L := E) F v = {w} := by
    ext u
    rw [mem_aboveF, Finset.mem_singleton]
    exact ⟨key u, fun h => h ▸ under_eq_of_isInertAt hw⟩
  have := h.prod_val h2 (isUnram_of_isInertAt hw) fun u h1 => key u h1 ▸ hu
  rwa [e, Finset.prod_singleton, etaU, if_neg hv] at this
end ResEta
end GlobalTheory.LFun
