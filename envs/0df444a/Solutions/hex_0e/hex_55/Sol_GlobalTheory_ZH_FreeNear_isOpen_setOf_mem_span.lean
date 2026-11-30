-- Prove2me | solution 1 for GlobalTheory.ZH.FreeNear.isOpen_setOf_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:37:19.192211+00:00
-- url     : https://prove2.me/submissions/01361d09-865f-4e52-98da-8a700e3a0213

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FreeNear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
namespace GlobalTheory.ZH.FreeNear
theorem _root_.solution {J I : Type} [Fintype I] (b : I → J → Ω) (v : J → Ω) :
    IsOpen {x : M.Z | v ∈ Submodule.span (M.O x) (Set.range b)} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  refine ⟨⋂ i, {w | (a i : Ω) ∈ M.O w}, fun w hw => ?_,
    isOpen_iInter_of_finite fun i => M.isOpen_setOf_mem_O _, Set.mem_iInter.2 fun i => (a i).2⟩
  exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ⟨a i, Set.mem_iInter.1 hw i⟩, rfl⟩
end GlobalTheory.ZH.FreeNear
