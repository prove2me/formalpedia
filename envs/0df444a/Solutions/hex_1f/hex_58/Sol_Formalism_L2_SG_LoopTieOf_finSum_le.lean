-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.finSum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:13:32.733621+00:00
-- url     : https://prove2.me/submissions/dd43bed2-73d7-4cf5-a515-6485b537afa5

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_0e.hex_02.Thm_Formalism_L2_SG_LoopTieOf_fibre_le
import Theorems.hex_d8.hex_9c.Thm_Formalism_L2_SG_LoopTieOf_eP_recP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {u u' : D.what₂.Word} (S : Finset (TT Y u u' × TT Y u u')) (hS : ∀ x ∈ S, rowL x.1 = rowL x.2) :
    ∑ x ∈ S, ‖(Y.tO u u').vec x.1‖ * ‖(Y.tO u u').vec x.2‖ ≤
      ∑ p ∈ S.attach.image (fun x => recP (hI := hI) x.1 (hS x.1 x.2)), Formalism.MainNotions.BridgeLemma.wP T p := by
  classical
  have hmap : ∀ x ∈ S.attach, (fun x : {x // x ∈ S} => recP (hI := hI) x.1 (hS x.1 x.2)) x ∈
      S.attach.image (fun x => recP (hI := hI) x.1 (hS x.1 x.2)) := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_attach S, ← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_le_sum fun p _ => ?_
  have hS' : ∀ x ∈ (S.attach.filter (fun y => recP (hI := hI) y.1 (hS y.1 y.2) = p)).map
      (Function.Embedding.subtype _), ∃ h : rowL x.1 = rowL x.2, hI.eP u u' p = pairOf x h := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    refine ⟨hS y.1 y.2, ?_⟩
    rw [← (Finset.mem_filter.1 hy).2]
    exact eP_recP _ _
  have := fibre_le T hJ hW hC p _ hS'
  rwa [Finset.sum_map] at this
end Formalism.L2.SG.LoopTieOf
