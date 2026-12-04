-- Prove2me | solution 1 for GlobalTheory.BoxDecomp.sub_mem_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:30:28.674542+00:00
-- url     : https://prove2.me/submissions/c61ebdb6-8790-4f73-87f8-6eff116d3a1a

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMemSpanCoordinateBoxIndicators
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.BoxDecomp
open Topology Filter
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
namespace GlobalTheory.BoxDecomp
theorem _root_.solution {κ : Type} {N : ℕ} {x y : κ → Fv F v} (hx : x ∈ B v κ N) (hy : y ∈ B v κ N) :
    x - y ∈ B v κ N := fun i =>
  (Valuation.map_sub _ _ _).trans (max_le (hx i) (hy i))
end GlobalTheory.BoxDecomp
