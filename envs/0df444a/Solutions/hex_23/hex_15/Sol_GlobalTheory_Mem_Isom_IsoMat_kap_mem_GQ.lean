-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.kap_mem_GQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:37.942667+00:00
-- url     : https://prove2.me/submissions/dbdcb97b-97d3-4c74-80de-01eb3b3421d7

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_60.hex_9d.Thm_GlobalTheory_Mem_Isom_map_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ac.hex_a6.Thm_GlobalTheory_FockCompare_RealAction_map_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
namespace GlobalTheory.Mem.Isom.IsoMat
theorem _root_.solution {g : GA D V} (hg : g ∈ GQ V) : I.kap g ∈ GQ V' := by
  obtain ⟨γ, hγ, e⟩ := hg
  refine ⟨Units.map (conjGen I.P I.Q I.PQ I.QP) γ, ?_, ?_⟩
  · exact unit_conj _ I.gram I.symm.gram hγ
  · refine Units.ext ?_
    have e' : (γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (incA D) = mt V g := congrArg Units.val e
    refine (map_conj (incA D) I.P I.Q (γ : Matrix (Fin V.rank) (Fin V.rank) D.host.E)).trans ?_
    rw [e']
    rfl
end GlobalTheory.Mem.Isom.IsoMat
