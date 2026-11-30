-- Prove2me | solution 1 for GlobalTheory.symm_int_cocycle_stdLat_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:05.587883+00:00
-- url     : https://prove2.me/submissions/d64beac8-c841-4823-9f65-200fd3242762

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleCoboundary
import Theorems.hex_04.hex_bd.Thm_GlobalTheory_IntCocycle_stdLat_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory.IntCocycle
namespace GlobalTheory
theorem _root_.solution :
    ∀ {g : ℕ} (c : Fl g → Fl g → ℤ), (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, c l l' = c l' l) →
      (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ l'' ∈ stdLat g,
        c l l' + c (l + l') l'' = c l (l' + l'') + c l' l'') →
      ∃ a : Fl g → ℤ, ∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, c l l' = a (l + l') - a l - a l' := by
  intro g c hs hc
  classical
  let L := stdLat g
  let c' : L → L → ℤ := fun x y => c x y
  letI : AddCommGroup (Ext c') :=
    Ext.addCommGroup (fun x y => hs x x.2 y y.2)
      (fun x y z => by simpa [c'] using hc x x.2 y y.2 z z.2)
  haveI : Module.Free ℤ L := stdLat_free g
  let pr : Ext c' →+ L :=
    { toFun := Ext.snd
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hpr : Function.Surjective pr := fun l => ⟨⟨0, l⟩, rfl⟩
  obtain ⟨s, hs'⟩ := Module.projective_lifting_property pr.toIntLinearMap LinearMap.id hpr
  have hsnd : ∀ l : L, (s l).snd = l := fun l => LinearMap.congr_fun hs' l
  refine ⟨fun x => if h : x ∈ L then (s ⟨x, h⟩).fst else 0, ?_⟩
  intro l hl l' hl'
  have hll : l + l' ∈ L := L.add_mem hl hl'
  show c l l' = (if h : l + l' ∈ L then (s ⟨l + l', h⟩).fst else 0) - (if h : l ∈ L then (s ⟨l, h⟩).fst else 0) - (if h : l' ∈ L then (s ⟨l', h⟩).fst else 0)
  rw [dif_pos hll, dif_pos hl, dif_pos hl']
  have hadd := congrArg Ext.fst (s.map_add ⟨l, hl⟩ ⟨l', hl'⟩)
  have e : (⟨l, hl⟩ + ⟨l', hl'⟩ : L) = ⟨l + l', hll⟩ := rfl
  rw [e] at hadd
  rw [hadd]
  show c l l' = (s ⟨l, hl⟩).fst + (s ⟨l', hl'⟩).fst + c (s ⟨l, hl⟩).snd.1 (s ⟨l', hl'⟩).snd.1
    - (s ⟨l, hl⟩).fst - (s ⟨l', hl'⟩).fst
  rw [hsnd, hsnd]
  ring
end GlobalTheory
