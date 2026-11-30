-- Prove2me | solution 1 for LateralTheory.E.LeafOneExistsPf.CocycleOfSec.phi_freeGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:57:13.327389+00:00
-- url     : https://prove2.me/submissions/bfc15225-5649-4475-9cb6-d68d330b7db9

import Definitions.hex_6f.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence
import Definitions.hex_c0.hex_ec.Def_Development_EtaleCohomology_EtaleSheaves_UnitExistence_CocycleOfSec
import Theorems.hex_87.hex_67.Thm_LateralTheory_E_LeafOneExistsPf_CocycleOfSec_eta_freeMk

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafOneExistsPf LateralTheory.E.LeafOneExistsPf.CocycleOfSec
namespace LateralTheory.E.LeafOneExistsPf.CocycleOfSec
theorem _root_.solution (R : Type) [CommRing R] (F : Shv R) (E : Spc)
    (s : ∀ (U : Scheme.{0}), Nonempty (Sx E 0 U) → Sec F U)
    (hs : ∀ (V U : Scheme.{0}) (g : V ⟶ U) (hU : Nonempty (Sx E 0 U)) (hV : Nonempty (Sx E 0 V)), Sec.res g (s U hU) = s V hV) (U : Scheme.{0}) (x : Sx E 0 U) :
    ((phi R F E s hs).hom.app (op U)).hom (freeGen R _ U x) = s U ⟨x⟩ := by
  have h := toSheafify_sheafifyLift Scheme.etaleTopology (eta R F E s hs) F.property
  have h2 := congrArg (fun t => (t.app (op U)).hom (ModuleCat.freeMk (ULift.up x))) h
  erw [eta_freeMk R F E s hs] at h2
  exact h2
end LateralTheory.E.LeafOneExistsPf.CocycleOfSec
