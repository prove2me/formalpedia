-- Prove2me | solution 1 for LateralTheory.E.LeafNatOnePf.ev_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:05.765384+00:00
-- url     : https://prove2.me/submissions/f3bc608e-9edc-4dd2-8be3-6ff07b2b4db3

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_65.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_LeafNatOnePf
import Theorems.hex_d8.hex_d2.Thm_LateralTheory_E_LeafNatOnePf_free_map_freeGen
import Theorems.hex_08.hex_05.Thm_LateralTheory_E_LeafNatOnePf_chainsXIso_nat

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafNatOnePf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafNatOnePf
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') {I : Cx R} {n : ℤ} (α : Cochain ((chains R).obj E') I n) (p : ℕ) (s : ℤ)
    (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U) :
    ev ((Cochain.ofHom ((chains R).map f)).comp α (zero_add n)) p s h U x = ev α p s h U ((f.app (op (SimplexCategory.mk p))).app (op U) x) := by
  unfold ev
  rw [Cochain.comp_v _ _ (zero_add n) (-(p : ℤ)) (-(p : ℤ)) s (by omega) (by omega), Cochain.ofHom_v,
    ← Category.assoc, chainsXIso_nat, Category.assoc]
  rw [← free_map_freeGen]
  rfl
end LateralTheory.E.LeafNatOnePf
