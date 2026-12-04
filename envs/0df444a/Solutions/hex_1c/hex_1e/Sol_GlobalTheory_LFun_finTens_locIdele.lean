-- Prove2me | solution 1 for GlobalTheory.LFun.finTens_locIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:06:45.133093+00:00
-- url     : https://prove2.me/submissions/353ed3f8-6991-4c52-94e4-95d280a817e3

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
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_LFun_finTens_extZero
import Theorems.hex_b2.hex_d8.Thm_GlobalTheory_LFun_coe_locIdele
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec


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
namespace GlobalTheory.LFun
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (y : (w.adicCompletion E)ˣ) :
    finAdEquiv F E (finTens F E (locIdele F w y)) = (GlobalTheory.CMVal.single w y : (Af E)ˣ) := by
  rw [coe_locIdele, map_add (finTens F E), map_sub, map_one, finTens_extZero, finTens_extZero, sub_self, zero_add,
    RingEquiv.apply_symm_apply]
  rfl
end GlobalTheory.LFun
