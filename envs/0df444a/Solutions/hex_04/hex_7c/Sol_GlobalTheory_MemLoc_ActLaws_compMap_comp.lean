-- Prove2me | solution 1 for GlobalTheory.MemLoc.ActLaws.compMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:33:45.87208+00:00
-- url     : https://prove2.me/submissions/ae51f563-37ca-4760-b97f-6fb9c67702e9

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Theorems.hex_f5.hex_14.Thm_P2M_AdicEvaluationMk_Bridge_AdicMaps_eval__adicMap_mk_544d0293b4a8
import Theorems.hex_53.hex_7d.Thm_P2M_GlobalTheory_AdicMaps_eval__adicMap_mk_b9e5a11baefd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
namespace GlobalTheory.MemLoc.ActLaws
theorem _root_.solution (I : Ideal R) (J : Ideal S) (K : Ideal T) (f : R →+* S) (g : S →+* T) (k : R →+* T)
    (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) (hk : I ≤ K.comap k) (e : ∀ x, k x = g (f x))
    (x : AdicCompletion I R) :
    GlobalTheory.AdicMaps.adicMap I K k hk x = GlobalTheory.AdicMaps.adicMap J K g hg (GlobalTheory.AdicMaps.adicMap I J f hf x) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [GlobalTheory.AdicMaps.evalₐ_adicMap_mk I K k hk n x y hy.symm,
    GlobalTheory.AdicMaps.evalₐ_adicMap_mk J K g hg n _ (f y) (GlobalTheory.AdicMaps.evalₐ_adicMap_mk I J f hf n x y hy.symm), e]
end GlobalTheory.MemLoc.ActLaws
