-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptEval_ptProd_eq_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:09:22.45595+00:00
-- url     : https://prove2.me/submissions/613b0c7c-886c-428d-be25-1ca3f4e57338

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Theorems.hex_35.hex_7c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {l : List T.Pt} {P : T.Pt} (hP : P ∈ l) (hr : T.ptRad P.1 ≤ ρ0) :
    T.ptEval P.2 hr (T.ptProd ρ0 l) = 0 := by
  rw [ptProd, map_list_prod]
  exact List.prod_eq_zero (List.mem_map.2 ⟨T.ξExt P.1 ρ0, List.mem_map.2 ⟨P, hP, rfl⟩,
    T.ptEval_ξExt P.2 hr⟩)
end GroundTheory.PAdicHodge.TeichLift
