-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafUnitRootPf.unitsToSec_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:38.676375+00:00
-- url     : https://prove2.me/submissions/5980f009-cf5e-4631-a6d8-71e0e7c30188

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
variable (q : ℕ) [NeZero q] (V : Scheme.{0}) (b : (Γ(V, ⊤))ˣ)
namespace LateralTheory.E.H2CurveOrder.LeafUnitRootPf
theorem _root_.solution {U W : Scheme.{0}} (f : W ⟶ U) (x : Additive (Γ(U, ⊤))ˣ) :
    Gm.obj.map f.op (unitsToSec U x) = unitsToSec W (Additive.ofMul (Units.map f.appTop.hom x.toMul)) := by
  have h := (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)).naturality f.op
  exact (ConcreteCategory.congr_hom h ⟨x⟩).symm
end LateralTheory.E.H2CurveOrder.LeafUnitRootPf
