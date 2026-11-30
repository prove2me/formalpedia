-- Prove2me | solution 1 for P2M_LateralTheory_EWeil_EmptyVan__isZero_free_9bfaf8029cbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:18.792134+00:00
-- url     : https://prove2.me/submissions/611e56e9-09bd-4f46-8eb3-44e1ab730d72

import Definitions.hex_0c.hex_1c.Def_Development_EtaleCohomology_WeilConjectures_PurityCut
import Definitions.hex_e8.hex_ca.Def_Development_EtaleCohomology_WeilConjectures_EmptyVan2
import Theorems.hex_05.hex_80.Thm_P2M_LateralTheory_EWeil_EmptyVan__free_hom_subsingleton_cfc3a232e99a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.EmptyVan₂
namespace LateralTheory.EWeil.EmptyVan₂
theorem _root_.solution {R : Type} [CommRing R] : IsZero ((free R).obj (yoneda.obj (⊥_ Scheme.{0}))) := by
  rw [IsZero.iff_id_eq_zero]
  have := free_hom_subsingleton (R := R) ((free R).obj (yoneda.obj (⊥_ Scheme.{0})))
  exact Subsingleton.elim _ _
end LateralTheory.EWeil.EmptyVan₂
