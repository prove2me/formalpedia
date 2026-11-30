-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.cupflip_wd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:36.22138+00:00
-- url     : https://prove2.me/submissions/321e1249-0841-481c-b8da-a8afde406ce9

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c8.hex_65.Def_Development_EtaleCohomology_TateTwists_CupGradedCommOfFlip
import Definitions.hex_c4.hex_ac.Def_Development_EtaleCohomology_TateTwists_CupflipWdPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (ha : cupflip_wd_aw) (hb : cupflip_wd_cobdry) : cupflip_wd := by
  intro R _ I J K μ E n m k hk
  classical
  obtain ⟨hex, huniq, haddl, haddr⟩ := ha R μ E hk
  let aw : Cocycle ((chains R).obj E) I n → Cocycle ((chains R).obj E) J m → Cocycle ((chains R).obj E) K k :=
    fun α β => Classical.choose (hex α β)
  have haw : ∀ α β, μ.IsAW hk α.1 β.1 (aw α β).1 := fun α β => Classical.choose_spec (hex α β)
  have heq : ∀ α β γ, μ.IsAW hk α.1 β.1 γ.1 → aw α β = γ := fun α β γ h =>
    Subtype.ext (huniq _ _ _ _ (haw α β) h)
  have addl : ∀ α α' β, aw (α + α') β = aw α β + aw α' β := fun α α' β =>
    heq _ _ _ (haddl _ _ _ _ _ (haw α β) (haw α' β))
  have addr : ∀ α β β', aw α (β + β') = aw α β + aw α β' := fun α β β' =>
    heq _ _ _ (haddr _ _ _ _ _ (haw α β) (haw α β'))
  let g : Cocycle ((chains R).obj E) I n →
      CohomologyClass ((chains R).obj E) J m →+ CohomologyClass ((chains R).obj E) K k :=
    fun α => CohomologyClass.descAddMonoidHom
      (AddMonoidHom.mk' (fun β => CohomologyClass.mk (aw α β))
        (fun β β' => by simp only [addr, CohomologyClass.mk_add]))
      (fun β hβ => by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.mk'_apply, CohomologyClass.mk_eq_zero_iff]
        exact hb R μ E hk α β _ (haw α β) (Or.inr hβ))
  have gmk : ∀ α β, g α (CohomologyClass.mk β) = CohomologyClass.mk (aw α β) := fun _ _ => rfl
  have gadd : ∀ α α', g (α + α') = g α + g α' := by
    intro α α'
    refine AddMonoidHom.ext fun b => ?_
    obtain ⟨β, rfl⟩ := CohomologyClass.mk_surjective b
    rw [AddMonoidHom.add_apply, gmk, gmk, gmk, addl, CohomologyClass.mk_add]
  let c : CohomologyClass ((chains R).obj E) I n →+ CohomologyClass ((chains R).obj E) J m →+
      CohomologyClass ((chains R).obj E) K k :=
    CohomologyClass.descAddMonoidHom (AddMonoidHom.mk' g gadd) (fun α hα => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mk'_apply]
      refine AddMonoidHom.ext fun b => ?_
      obtain ⟨β, rfl⟩ := CohomologyClass.mk_surjective b
      rw [gmk, AddMonoidHom.zero_apply, CohomologyClass.mk_eq_zero_iff]
      exact hb R μ E hk α β _ (haw α β) (Or.inl hα))
  refine ⟨c, fun α β γ h => ?_⟩
  change g α (CohomologyClass.mk β) = _
  rw [gmk, heq α β γ h]
end LateralTheory.EtaleFoundations
