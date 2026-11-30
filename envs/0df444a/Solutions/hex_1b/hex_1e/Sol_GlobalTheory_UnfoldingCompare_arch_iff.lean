-- Prove2me | solution 1 for GlobalTheory.UnfoldingCompare.arch_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:44.103121+00:00
-- url     : https://prove2.me/submissions/e95c2d3d-f9b0-4ff9-a433-68547c662a58

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_72.hex_26.Thm_GlobalTheory_UnfoldingCompare_eq_of_frame
import Theorems.hex_06.hex_d4.Thm_GlobalTheory_UnfoldingCompare_exists_stab_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
variable {P Q P' Q' : ℕ} {T : Type}
namespace GlobalTheory.UnfoldingCompare
theorem _root_.solution (hc : P' + Q' + 1 = P + Q) (xr : T → Fin P ⊕ Fin Q → ℂ)
    (hx : ∀ ρ, star (xr ρ) ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ xr ρ ≠ 0)
    (m' : Measure (T → UpqT P' Q')) (m : Measure (T → UpqT P Q)) {Y : Type} (R : Y → Prop)
    (K : ∀ j : (T → UpqT P' Q') →* (T → UpqT P Q), Measure (IndefiniteRowSideFullHecke.LatticeTensorUnfolding.RCosets j) → Y → Prop) :
    (AllSome (fun j : T → (UpqT P' Q' →* UpqT P Q) => ∀ ρ, IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsStabEmb (xr ρ) (j ρ)) fun j =>
      AllSome (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsQuotientMeasure (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j) m' m) fun ν =>
      AllSome R fun y => K (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j) ν y) ↔
    (AllSome (fun C : T → Matrix (Fin P ⊕ Fin Q) (Fin P' ⊕ Fin Q') ℂ =>
      ∀ ρ, (C ρ)ᴴ * Formalism.UG.Jpq P Q * C ρ = Formalism.UG.Jpq P' Q' ∧
        ((C ρ)ᴴ * Formalism.UG.Jpq P Q) *ᵥ xr ρ = 0) fun C =>
      AllSome (fun j : (T → UpqT P' Q') →* (T → UpqT P Q) =>
        ∀ b ρ, UpqT.mat (j b ρ) * C ρ = C ρ * UpqT.mat (b ρ) ∧
          UpqT.mat (j b ρ) *ᵥ xr ρ = xr ρ) fun j =>
      AllSome R fun y => AllSome (IndefiniteRowSideFullHecke.LatticeTensorUnfolding.IsQuotMeasure j m m') fun ν => K j ν y) := by
  constructor
  · rintro ⟨⟨j₀, hj₀⟩, H⟩
    choose C₀ hC₀ using hj₀
    refine ⟨⟨C₀, fun ρ => ⟨(hC₀ ρ).1, (hC₀ ρ).2.1⟩⟩, fun C hC => ?_⟩
    choose j₁ hj₁ using fun ρ => exists_stab_hom hc (hx ρ) (hC ρ).1 (hC ρ).2
    refine ⟨⟨IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j₁, fun b ρ => ⟨(hj₁ ρ (b ρ)).2, (hj₁ ρ (b ρ)).1⟩⟩, fun j hj => ?_⟩
    have e : j = IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j₁ := by
      ext b ρ
      exact eq_of_frame hc (hx ρ) (hC ρ).1 (hC ρ).2 ((hj b ρ).1.trans (hj₁ ρ (b ρ)).2.symm)
        ((hj b ρ).2.trans (hj₁ ρ (b ρ)).1.symm)
    subst e
    obtain ⟨⟨ν₀, hν₀⟩, H'⟩ := H j₁ fun ρ => ⟨C ρ, (hC ρ).1, (hC ρ).2, hj₁ ρ⟩
    exact ⟨(H' ν₀ hν₀).1, fun y hy => ⟨⟨ν₀, hν₀⟩, fun ν hν => (H' ν hν).2 y hy⟩⟩
  · rintro ⟨⟨C₀, hC₀⟩, H⟩
    choose j₀ hj₀ using fun ρ => exists_stab_hom hc (hx ρ) (hC₀ ρ).1 (hC₀ ρ).2
    refine ⟨⟨j₀, fun ρ => ⟨C₀ ρ, (hC₀ ρ).1, (hC₀ ρ).2, hj₀ ρ⟩⟩, fun j hj => ?_⟩
    choose C hC using hj
    obtain ⟨⟨y₀, hy₀⟩, H'⟩ := (H C fun ρ => ⟨(hC ρ).1, (hC ρ).2.1⟩).2 (IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.piEmb j)
      fun b ρ => ⟨((hC ρ).2.2 (b ρ)).2, ((hC ρ).2.2 (b ρ)).1⟩
    exact ⟨(H' y₀ hy₀).1, fun ν hν => ⟨⟨y₀, hy₀⟩, fun y hy => (H' y hy).2 ν hν⟩⟩
end GlobalTheory.UnfoldingCompare
