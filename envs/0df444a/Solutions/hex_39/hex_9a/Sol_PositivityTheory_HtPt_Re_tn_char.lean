-- Prove2me | solution 1 for PositivityTheory.HtPt.Re.tn_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:19.595004+00:00
-- url     : https://prove2.me/submissions/e72ed981-8bd1-472c-a4d0-f02a69d8c537

import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_d1.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReProd
import Theorems.hex_e9.hex_ac.Thm_PositivityTheory_HtPt_Re_stabadd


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
open scoped Matrix Kronecker
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N₁ : Type} [AddCommGroup N₁] [Fintype N₁] [DecidableEq N₁]
  {N₂ : Type} [AddCommGroup N₂] [Fintype N₂] [DecidableEq N₂]
namespace PositivityTheory.HtPt.Re
theorem _root_.solution {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {N₁ N₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    (e : N₁ × N₂ ≃+ N)
    (hs : ∀ g ∈ AA.carrier, (fun x => g (e ((e.symm x).1, 0))) ∈ AA.carrier) :
    AA.carrier.map (LinearMap.funLeft R C (e : N₁ × N₂ → N)) =
      tn (AA.carrier.map (LinearMap.funLeft R C fun y : N₁ => e (y, 0)))
        (AA.carrier.map (LinearMap.funLeft R C fun y : N₂ => e (0, y))) := by
  have hadd : ∀ z : N₁ × N₂, e (z.1, 0) + e (0, z.2) = e z := fun z => by
    rw [← map_add]; simp
  have hs₂ : ∀ g ∈ AA.carrier, (fun x => g (e (0, (e.symm x).2))) ∈ AA.carrier := by
    intro g hg
    have := (stabadd C R N N AA AA (AddMonoidHom.id N)
      (e.toAddMonoidHom.comp ((AddMonoidHom.inl N₁ N₂).comp
        ((AddMonoidHom.fst N₁ N₂).comp e.symm.toAddMonoidHom))) (fun g hg => hg) hs).2 g hg
    convert this using 3 with x
    have h := hadd (e.symm x)
    rw [e.apply_symm_apply] at h
    exact eq_sub_of_add_eq' h
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    have h : (tensorSpan R AA.carrier).map
        (LinearMap.funLeft R C (fun z : N₁ × N₂ => (e (z.1, 0), e (0, z.2)))) ≤
        tn (AA.carrier.map (LinearMap.funLeft R C fun y : N₁ => e (y, 0)))
        (AA.carrier.map (LinearMap.funLeft R C fun y : N₂ => e (0, y))) := by
      rw [tensorSpan, Submodule.map_span_le]
      rintro F ⟨u, hu, w, hw, rfl⟩
      exact mem_tn (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hw)
    convert h (Submodule.mem_map_of_mem (AA.comul g hg)) using 1
    funext z
    show g (e z) = g (e (z.1, 0) + e (0, z.2))
    rw [hadd]
  · rw [tn, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨_, AA.mul_mem _ _ (hs u hu) (hs₂ w hw), ?_⟩
    funext z
    simp [LinearMap.funLeft_apply]
end PositivityTheory.HtPt.Re
