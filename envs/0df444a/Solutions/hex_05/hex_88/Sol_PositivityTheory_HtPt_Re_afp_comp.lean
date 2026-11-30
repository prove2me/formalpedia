-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.afp_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:42:37.674081+00:00
-- url     : https://prove2.me/submissions/862f06fa-040b-4956-9360-b41c96ae50ad

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Theorems.hex_f2.hex_94.Thm_PositivityTheory_HtPt_Re_mem_pFun
import Theorems.hex_35.hex_10.Thm_PositivityTheory_HtPt_Re_addFun_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution {p : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (e : X →+ Y)
    {M : Submodule R (X → C)} {M' : Submodule R (Y → C)} (h : ∀ g ∈ M', (fun x => g (e x)) ∈ M) :
    ∀ f ∈ afFun p M' ⊔ pFun R p Y, (fun x => f (e x)) ∈ afFun p M ⊔ pFun R p X := by
  intro f hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  exact Submodule.add_mem_sup (show (fun x => a (e x)) ∈ afFun p M from
    ⟨h a ha.1, addFun_comp e ha.2⟩) (mem_pFun.2 fun x => mem_pFun.1 hb (e x))
end PositivityTheory.HtPt.Re
