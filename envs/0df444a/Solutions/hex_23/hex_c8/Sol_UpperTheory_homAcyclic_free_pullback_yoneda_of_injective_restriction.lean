-- Prove2me | solution 1 for UpperTheory.homAcyclic_free_pullback_yoneda_of_injective_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:40:21.646171+00:00
-- url     : https://prove2.me/submissions/4efee4ec-94f4-4b9c-84dc-d67dc8f8a8a7

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_73.hex_7b.Def_Development_EtaleCohomology_WeilConjectures_AcycPf
import Definitions.hex_78.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSectionsStatement
import Definitions.hex_7c.hex_6b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HomAcyclicFreePullbackYonedaOfInjectiveRestricti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc
namespace UpperTheory
theorem _root_.solution :
    LateralTheory.KummerTheory.InjSlice → LateralTheory.EWeil.AcycPf.RestrInj → ∀ (q : ℕ) {B Y : Scheme.{0}} (p : Y ⟶ B), Good (gY p ⋙ yoneda ⋙ free (ZMod q)) := by
  intro hI hR q B Y p J hJ
  obtain ⟨h1, i1⟩ := (hI (ZMod q) J p).1
  obtain ⟨h2, i2⟩ := hR (ZMod q) B ⟨(LateralTheory.KummerTheory.tot p).op ⋙ J.obj, h1⟩
  have e := isoHP q p J
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).2 h2, ?_⟩
  exact Injective.of_iso ((sheafToPresheaf _ _).preimageIso (X := ⟨_, h2⟩) e.symm) i2
end UpperTheory
