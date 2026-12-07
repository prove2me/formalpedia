-- Prove2me | solution 1 for GlobalTheory.IdeleRestr.comp_of_mem_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:58.38486+00:00
-- url     : https://prove2.me/submissions/c6cef138-02f5-447b-a67b-b701947dc663

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Definitions.hex_e7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductStructure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ConeSoB GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.IdeleRestr
theorem _root_.solution {v : Pl F} {l : (AE F E)ˣ} (hl : l ∈ idelesAt E (evFin F v)) :
    (∀ w, compInf F E w (l : AE F E) = 1) ∧ ∀ u, u ≠ v → compFin F E u (l : AE F E) = 1 := by
  obtain ⟨h1, h2⟩ := at_evFin_iff.1 hl
  exact ⟨fun w => by have := h1 w; rwa [map_sub, map_one, sub_eq_zero] at this,
    fun u hu => by have := h2 u hu; rwa [map_sub, map_one, sub_eq_zero] at this⟩
end GlobalTheory.IdeleRestr
