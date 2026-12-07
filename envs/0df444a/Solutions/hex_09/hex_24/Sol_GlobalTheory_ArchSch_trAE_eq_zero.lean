-- Prove2me | solution 1 for GlobalTheory.ArchSch.trAE_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:46.060506+00:00
-- url     : https://prove2.me/submissions/9114a358-cb13-4017-9325-ac515aeae772

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_d0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrAEMixedNondeg
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch
noncomputable section
open GlobalTheory GlobalTheory.ArchSch
namespace GlobalTheory.ArchSch
theorem _root_.solution (F : Type) [Field F] [NumberField F] (a : AF F) (ha : ∀ u : AF F, evI F u = 0 → u * a = 0)
    (h : evI F a = 0) : a = 0 := by
  have h1 : a.1 = 0 := by
    unfold evI at h
    exact (map_eq_zero_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective).1 h
  have h2 : a.2 = 0 := by
    have h3 := ha (((0 : Ainf F), (1 : Af F)) : Ainf F × Af F) (by unfold evI; exact map_zero _)
    have h4 : (1 : Af F) * a.2 = 0 := congrArg Prod.snd h3
    rwa [one_mul] at h4
  exact Prod.ext h1 h2
end GlobalTheory.ArchSch
