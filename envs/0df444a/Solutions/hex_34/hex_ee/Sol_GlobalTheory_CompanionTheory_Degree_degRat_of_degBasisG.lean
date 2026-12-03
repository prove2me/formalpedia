-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Degree.degRat_of_degBasisG
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:23:59.234751+00:00
-- url     : https://prove2.me/submissions/64461830-435d-4e27-84c0-1f71a3535d4b

import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

noncomputable section

open Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1

theorem solution : DegBasisG → DegRat := by
  classical
  intro hBasis
  intro E instField instNF instComplex n x g W

  let M : Matrix (Fin n) (Fin (Module.finrank E W)) E :=
    basisMat W

  have hM : LinearIndependent E Mᵀ := by
    change LinearIndependent E
      (fun j => (Module.finBasis E W j : Fin n → E))
    exact (Module.finBasis E W).linearIndependent.map'
      W.subtype (Submodule.ker_subtype W)

  have hspan : Submodule.span E (Set.range Mᵀ) = W := by
    change Submodule.span E
      (Set.range (W.subtype ∘ Module.finBasis E W)) = W
    rw [Set.range_comp, ← Submodule.map_span,
      (Module.finBasis E W).span_eq, Submodule.map_top,
      Submodule.range_subtype]

  have hginj : Function.Injective (Matrix.toLin' g.val) := by
    intro u v huv
    have h := congrArg (Matrix.toLin' (g⁻¹).val) huv
    simpa only [← Matrix.toLin'_mul_apply, Units.inv_mul,
      Matrix.toLin'_one, LinearMap.id_apply] using h

  have hrow :
      (g.val * M)ᵀ = (Matrix.toLin' g.val) ∘ Mᵀ := by
    funext j
    change (g.val * M)ᵀ j = Matrix.toLin' g.val (Mᵀ j)
    rw [Matrix.toLin'_apply]
    rfl

  have hMg : LinearIndependent E (g.val * M)ᵀ := by
    rw [hrow]
    exact hM.map' _ (LinearMap.ker_eq_bot.mpr hginj)

  have hspanMg :
      Submodule.span E (Set.range (g.val * M)ᵀ) =
        img g W := by
    rw [hrow]
    erw [Set.range_comp, ← Submodule.map_span, hspan]
    rfl

  have hframe :
      ((ratGL E n g * x)⁻¹).val *
          (g.val * M).map (algebraMap E (Ad E)) =
        (x⁻¹).val * M.map (algebraMap E (Ad E)) := by
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.map_mul]
    change
      ((x⁻¹).val * ((ratGL E n g)⁻¹).val) *
          ((ratGL E n g).val *
            M.map (algebraMap E (Ad E))) =
        (x⁻¹).val * M.map (algebraMap E (Ad E))
    calc
      _ = (x⁻¹).val *
          (((ratGL E n g)⁻¹).val * (ratGL E n g).val) *
            M.map (algebraMap E (Ad E)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Units.inv_mul, mul_one]

  have hdegG :
      degG (ratGL E n g * x) (g.val * M) = degG x M := by
    unfold degG
    simp only [hframe]

  calc
    deg (ratGL E n g * x) (img g W) =
        degG (ratGL E n g * x) (g.val * M) := by
      symm
      simpa only [hspanMg] using
        hBasis E n (Fin (Module.finrank E W))
          (ratGL E n g * x) (g.val * M) hMg
    _ = degG x M := hdegG
    _ = deg x W := by
      simpa only [hspan] using
        hBasis E n (Fin (Module.finrank E W)) x M hM

end
