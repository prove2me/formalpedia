-- Prove2me | solution 1 for GlobalTheory.DetLattice.iota_image_detLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:30.29546+00:00
-- url     : https://prove2.me/submissions/52205aac-3f97-4ade-a189-d73b25ad7d56

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_92.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveIntoLineSpanEqSmulSpan
import Definitions.hex_ba.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLatticePrincipalStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecondStatement
import Definitions.hex_5f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundThird
import Theorems.hex_1f.hex_26.Thm_GlobalTheory_T_determinant_lattice_principal
import Theorems.hex_e6.hex_21.Thm_GlobalTheory_T_sandwich_datum_eigen_multiplicity
import Theorems.hex_f6.hex_2d.Thm_GlobalTheory_T_tilt_lattice_bound_second


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.DetLattice
namespace GlobalTheory.DetLattice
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
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ N h hh D τ ι hι
  obtain ⟨⟨hTi, hTs, hTd⟩, ⟨hHi, hHs, hHd⟩⟩ := GlobalTheory.T.sandwich_datum_eigen_multiplicity p C v O hv ε hε Λ N h hh D
  obtain ⟨-, x, hx0, hxL⟩ := GlobalTheory.T.determinant_lattice_principal C v O Λ h N hv (actT D) τ hTi hTs (hTd τ)
  obtain ⟨hW, y, hy0, hyL⟩ := GlobalTheory.T.determinant_lattice_principal C v O Λ h N hv (actH D) τ hHi hHs (hHd τ)
  have hbij := (GlobalTheory.T.tilt_lattice_bound_second p C v O hv ε hε Λ N h hh D τ).2 ι hι
  obtain ⟨lam, hlam, -, himg⟩ :=
    GlobalTheory.injective_into_line_span_eq_smul_span C O _ _ ι x y hbij.1 hW hx0 hy0
  exact ⟨lam, hlam, by rw [hxL, hyL]; exact himg⟩
end GlobalTheory.DetLattice
