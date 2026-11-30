-- Prove2me | solution 1 for GlobalTheory.T.tilt_lattice_bound_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:30.45596+00:00
-- url     : https://prove2.me/submissions/0154555f-25b7-4420-bb05-01e17c8aac9e

import Mathlib
import Definitions.hex_5f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundThird
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundThirdStatement
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_DetLattice_iota_image_detLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ]
      [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N →
      ∀ (D : GlobalTheory.Sandwich.Datum ε h Λ) (τ : Λ →+* O) ι, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.IsIota C D τ N ι →
        ∃ lam : C, lam ≠ 0 ∧
          ι '' (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.detLattice C (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D) τ N : Set (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.detLine C (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actT D) τ N)) =
            (fun w => lam • w) '' (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.detLattice C (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D) τ N : Set (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.detLine C (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.actH D) τ N)) := by
  first | exact @GlobalTheory.DetLattice.iota_image_detLattice | exact GlobalTheory.DetLattice.iota_image_detLattice | (intros; apply GlobalTheory.DetLattice.iota_image_detLattice <;> assumption)
end _root_.GlobalTheory.T
