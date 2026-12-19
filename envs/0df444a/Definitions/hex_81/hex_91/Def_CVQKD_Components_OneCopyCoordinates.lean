-- Prove2me | Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
-- name    : CVQKD_Components_OneCopyCoordinates
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:14.149055+00:00
-- url     : https://prove2.me/theorems/8191b795-15fc-52ed-a504-1012f404b517
-- title:
--   CVQKD definitions for Components / OneCopyCoordinates
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneCopyCoordinates` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal one-copy honest amplitudes and ordinary complex volume. These are coordinate equivalences on full spaces, not photon cutoffs. Specifically, it provides `integral_oneCopyABCoordinates`, `oneCopyABCoordinates`, `oneCopyABCoordinates_apply`, `oneCopyABCoordinates_measurePreserving`, `oneCopyAB_norm_sq`, `oneCopyAliceCoordinates`, `oneCopyAliceCoordinates_apply`, `oneCopyAliceCoordinates_measurePreserving`, `oneCopyAlice_norm_sq`, `oneModeAmplitude`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneCopyCoordinates` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyCoordinates.lean#L12-L62

import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Literal one-copy honest amplitudes and ordinary complex volume.
These are coordinate equivalences on full spaces, not photon cutoffs. -/
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Purification

 def oneCopyIndex : Fin 2 ≃ ABModes 1 where
  toFun i := (0,i)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨r,i⟩; have : r = 0 := Fin.eq_zero r; subst r; rfl

def oneCopyABCoordinates : Amplitudes (ABModes 1) ≃ᵐ ℂ × ℂ :=
  ((MeasurableEquiv.toLp 2 ((ABModes 1) → ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ABModes 1 => ℂ) oneCopyIndex).symm).trans
      MeasurableEquiv.finTwoArrow

@[simp] theorem oneCopyABCoordinates_apply (α : Amplitudes (ABModes 1)) :
    oneCopyABCoordinates α = (α (0,0), α (0,1)) := rfl

theorem oneCopyABCoordinates_measurePreserving :
    MeasurePreserving oneCopyABCoordinates volume volume :=
  (volume_preserving_finTwoArrow ℂ).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : ABModes 1 => ℂ) oneCopyIndex).symm.comp
      (complex_volume_preserving_ofLp (ABModes 1)))

theorem integral_oneCopyABCoordinates (f : ℂ × ℂ → ℂ) :
    (∫ α : Amplitudes (ABModes 1), f (α (0,0), α (0,1))) = ∫ z, f z :=
  oneCopyABCoordinates_measurePreserving.integral_comp oneCopyABCoordinates.measurableEmbedding f

def oneCopyAliceCoordinates : Amplitudes (Fin 1) ≃ᵐ ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℂ)).symm.trans (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℂ))

@[simp] theorem oneCopyAliceCoordinates_apply (α : Amplitudes (Fin 1)) :
    oneCopyAliceCoordinates α = α 0 := rfl

theorem oneCopyAliceCoordinates_measurePreserving :
    MeasurePreserving oneCopyAliceCoordinates volume volume :=
  (volume_preserving_piUnique (fun _ : Fin 1 => ℂ)).comp (complex_volume_preserving_ofLp (Fin 1))

def oneModeAmplitude (z : ℂ) : Amplitudes (Fin 1) := WithLp.toLp 2 (fun _ => z)

@[simp] theorem oneModeAmplitude_apply (z : ℂ) (i : Fin 1) : oneModeAmplitude z i = z := rfl

theorem oneModeAmplitude_eq (α : Amplitudes (Fin 1)) : oneModeAmplitude (α 0) = α := by
  apply PiLp.ext
  intro i
  have : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem oneCopyAlice_norm_sq (α : Amplitudes (Fin 1)) : ‖α‖ ^ 2 = ‖α 0‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]

theorem oneCopyAB_norm_sq (α : Amplitudes (ABModes 1)) :
    ‖α‖ ^ 2 = ‖α (0,0)‖ ^ 2 + ‖α (0,1)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]

end CVQKD.Components


