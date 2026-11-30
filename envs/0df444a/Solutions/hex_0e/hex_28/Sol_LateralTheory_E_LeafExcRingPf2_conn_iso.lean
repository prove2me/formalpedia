-- Prove2me | solution 1 for LateralTheory.E.LeafExcRingPf2.conn_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:17.816043+00:00
-- url     : https://prove2.me/submissions/a3e88609-6e36-410e-b25e-2f502587aadd

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafExcRingPf2
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {P Q E : Spc} (e : P ≅ Q) (p : P ⟶ E) (q : Q ⟶ E)
    (h : e.hom ≫ q = p) : Conn R F c p ↔ Conn R F c q := by
  have hb : ∀ n, Function.Bijective (pull R e.hom F n) := fun n => by
    refine Function.bijective_iff_has_inverse.2 ⟨pull R e.inv F n, fun x => ?_, fun x => ?_⟩
    · rw [← pull_comp, e.inv_hom_id, pull_id]
    · rw [← pull_comp, e.hom_inv_id, pull_id]
  have hp : ∀ n x, pull R p F n x = pull R e.hom F n (pull R q F n x) := fun n x => by rw [← h, pull_comp]
  unfold Conn ConnK
  refine forall_congr' fun n => and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
  · change Function.Bijective (pull R p F n) ↔ Function.Bijective (pull R q F n)
    rw [show (pull R p F n : _ → _) = pull R e.hom F n ∘ pull R q F n from funext (hp n)]
    exact ⟨fun hh => (Function.Bijective.of_comp_iff' (hb n) _).1 hh, fun hh => (hb n).comp hh⟩
  · change Function.Injective (pull R p F n) ↔ Function.Injective (pull R q F n)
    rw [show (pull R p F n : _ → _) = pull R e.hom F n ∘ pull R q F n from funext (hp n)]
    exact ⟨fun hh => (Function.Injective.of_comp_iff (hb n).1 _).1 hh, fun hh => (hb n).1.comp hh⟩
end LateralTheory.E.LeafExcRingPf2
