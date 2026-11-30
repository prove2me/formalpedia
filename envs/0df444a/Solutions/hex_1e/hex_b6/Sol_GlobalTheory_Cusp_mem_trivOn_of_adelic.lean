-- Prove2me | solution 1 for GlobalTheory.Cusp.mem_trivOn_of_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:20.225887+00:00
-- url     : https://prove2.me/submissions/589508fe-c850-429c-946d-9c28ede40c62

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_3e.hex_c6.Thm_GlobalTheory_Cusp_mapVec_sub
import Theorems.hex_e3.hex_22.Thm_GlobalTheory_Cusp_act_mapH
import Theorems.hex_bb.hex_fa.Thm_GlobalTheory_Cusp_mem_extSub_of_adelic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.AdelicU
variable {hc : CMData F E} {V : HSpace E} {A B W : Submodule E V.V} {g : GAd hc.sig V.gram}
namespace GlobalTheory.Cusp
theorem _root_.solution (e : A ≤ B) (h : ∀ w, projArch hc.sig V.gram w g ∈ trivOn hc V w.Completion A B)
    (h' : ∀ v, proj hc.sig V.gram v g ∈ trivOn hc V (Fv F v) A B) : g ∈ trivOn hc V (AF F) A B :=
  (mem_trivOn e).2 fun x hx => mem_extSub_of_adelic
    (fun w => by rw [mapVec_sub, ← act_mapH, mapVec_coordR]; exact (mem_trivOn e).1 (h w) x hx)
    fun v => by rw [mapVec_sub, ← act_mapH, mapVec_coordR]; exact (mem_trivOn e).1 (h' v) x hx
end GlobalTheory.Cusp
