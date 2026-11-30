-- Prove2me | Definitions.hex_8f.hex_02.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWLocPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafWLocPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:09.602247+00:00
-- url     : https://prove2.me/theorems/8f020db4-3ceb-541b-80c2-05d4845037b9
-- title:
--   Leaf WLoc Pf
-- statement:
--   Definitions and structural lemmas for Leaf WLoc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafWLocPf.lean

import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
import Theorems.hex_e9.hex_fb.Thm_LateralTheory_CohomologicalPurity_Thom_map_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
def liftW {C : Type} [Category C] {d : ℕ} {U : Scheme.{0}} (F : C ⥤ Vec (d + 1) 0 U)
    (h : ∀ c, IsUnit ((F.obj c).1 0)) : C ⥤ WVec d U where
  obj c := ⟨F.obj c, h c⟩
  map f := F.map f
  map_id c := F.map_id c
  map_comp f g := F.map_comp f g
def lift1 {C : Type} [Category C] {N : ℕ} {U : Scheme.{0}} (F : C ⥤ Vec N 0 U)
    (h : ∀ c (p : U), ∃ i : Fin N, 1 ≤ i.val ∧ p ∈ U.basicOpen ((F.obj c).1 i)) : C ⥤ Vec N 1 U where
  obj c := ⟨(F.obj c).1, h c⟩
  map f := F.map f
  map_id c := F.map_id c
  map_comp f g := F.map_comp f g
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart


