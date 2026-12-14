-- Prove2me | solution 2 for GlobalTheory.CatH.ev_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:02:25.977496+00:00
-- url     : https://prove2.me/submissions/2de51cc7-4639-4d01-9099-9cee35db8197

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.CatH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {F : C ⥤ ModuleCat.{0} R}
theorem solution {n m k : ℕ} (s : ComposableArrows C k) (q : Fin (m + 1) → Fin (k + 1)) (hq : Monotone q)
    (p : Fin (n + 1) → Fin (m + 1)) (hp : Monotone p) (j : Fin (m + 1)) (h : p (Fin.last n) ≤ j) (x : Cn F n) :
    ev (hq.functor ⋙ s) p hp j h x = ev s (q ∘ p) (hq.comp hp) (q j) (hq h) x := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
