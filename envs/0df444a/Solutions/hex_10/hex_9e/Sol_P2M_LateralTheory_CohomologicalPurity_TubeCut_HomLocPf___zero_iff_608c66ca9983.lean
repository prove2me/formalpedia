-- Prove2me | solution 1 for P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___zero_iff_608c66ca9983
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:02:44.45047+00:00
-- url     : https://prove2.me/submissions/04e8cdc0-f077-4532-865f-a93c91c25af5

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
import Theorems.hex_ae.hex_dd.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_exact_bdy
import Theorems.hex_eb.hex_53.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_iCyc_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
variable {R : Type} [CommRing R]
namespace LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
theorem _root_.solution (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (y) :
    ((K.homologyπ n).app T).hom y = 0 ↔ Bdy K n T (((K.iCycles n).app T).hom y) := by
  have ti : ∀ z, ((K.iCycles n).app T).hom (((K.toCycles (n + 1) n).app T).hom z) = ((K.d (n + 1) n).app T).hom z := by
    intro z
    change ((K.toCycles (n + 1) n ≫ K.iCycles n).app T).hom z = _
    rw [K.toCycles_i]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (exact_bdy K n T) y h
    exact ⟨z, (ti z).symm.trans (congrArg _ hz)⟩
  · rintro ⟨z, hz⟩
    rw [← ti] at hz
    rw [← iCyc_inj K n T hz]
    change ((K.toCycles (n + 1) n ≫ K.homologyπ n).app T).hom z = 0
    rw [K.toCycles_comp_homologyπ]; rfl
end LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
