-- Prove2me | solution 1 for LateralTheory.KummerTheory.Dict_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:53.711862+00:00
-- url     : https://prove2.me/submissions/f6c13673-1fae-4363-9f86-52f442c0cae8

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_1b.hex_f6.Def_Development_EtaleCohomology_KummerTheory_DictPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
namespace LateralTheory.KummerTheory
theorem _root_.solution (hL : EvLin) (hE : DictExist) (hN : DictNormal) (hZ : DictZero) : Dict := by
  intro R _ I X n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨α, h0, h1⟩ := hE R I X n a ha
    exact ⟨_, α, rfl, h0, h1⟩
  · intro x
    obtain ⟨α, rfl⟩ := x.mk_surjective
    obtain ⟨α', e, h1⟩ := hN R I X n α
    exact ⟨_, α', e, rfl, h1⟩
  · rintro x a ⟨α, rfl, h0, h1⟩
    subst h0
    exact hZ R I X n α h1
  · rintro x x' a a' ⟨α, rfl, h0, h1⟩ ⟨α', rfl, h0', h1'⟩
    refine ⟨⟨α + α', CohomologyClass.mk_add _ _ |>.symm, ?_, ?_⟩, ⟨-α, ?_, ?_, ?_⟩⟩
    · rw [← h0, ← h0']; exact ((hL R).1 α.1 α'.1 0 n _ X (𝟙 X)).1
    · intro p s h U y
      rw [show ((α + α' : Cocycle _ _ n) : Cochain _ _ n) = α.1 + α'.1 from rfl, ((hL R).1 _ _ _ _ _ _ _).1, h1, h1', add_zero]
    · rw [← CohomologyClass.mk_neg]
    · rw [← h0]; exact ((hL R).1 α.1 α.1 0 n _ X (𝟙 X)).2
    · intro p s h U y
      rw [show ((-α : Cocycle _ _ n) : Cochain _ _ n) = -α.1 from rfl, ((hL R).1 α.1 α.1 _ _ _ _ _).2, h1, neg_zero]
  · rintro Y f x a ⟨α, rfl, h0, h1⟩
    refine ⟨zcomp (Cocycle.ofHom ((chains R).map (sch.map f))) α (zero_add n), rfl, ?_, ?_⟩
    · change ev ((Cochain.ofHom ((chains R).map (sch.map f))).comp α.1 (zero_add n)) 0 n _ Y (𝟙 Y) = _
      refine ((hL R).2.2 (sch.map f) α.1 0 n _ Y (𝟙 Y)).trans ?_
      rw [← h0]
      exact (((hL R).2.1 α.1 0 n _ Y X f (𝟙 X)).trans rfl).symm
    · intro p s h U y
      change ev ((Cochain.ofHom ((chains R).map (sch.map f))).comp α.1 (zero_add n)) (p + 1) s h U y = 0
      exact ((hL R).2.2 (sch.map f) α.1 _ _ _ _ _).trans (h1 _ _ _ _ _)
end LateralTheory.KummerTheory
