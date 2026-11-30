-- Prove2me | Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
-- name    : HardSphereMeasure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:23:31.907753+00:00
-- url     : https://prove2.me/theorems/b1fd98d8-6d9c-5dd9-9968-006c51c22550
-- title:
--   Hard Sphere Measure
-- statement:
--   Definitions and structural lemmas for Hard Sphere Measure, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereMeasure.lean

import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
set_option autoImplicit true
namespace HsVirial
open Set
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
def hardSphereIndexEquiv (k d : Nat) :
    Fin (k - 1) × Fin d ≃ Fin ((k - 1) * d) :=
  finProdFinEquiv
def hardSphereFlattenEquiv (k d : Nat) :
    HardSphereConfiguration k d ≃ᵐ
      EuclideanSpace ℝ (Fin ((k - 1) * d)) :=
  let e₁ := MeasurableEquiv.piCongrRight
    (fun _ : Fin (k - 1) =>
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm)
  let e₂ := (MeasurableEquiv.curry (Fin (k - 1)) (Fin d) ℝ).symm
  let e₃ := MeasurableEquiv.piCongrLeft
    (fun _ : Fin ((k - 1) * d) => ℝ) (hardSphereIndexEquiv k d)
  let e₄ := MeasurableEquiv.toLp 2 (Fin ((k - 1) * d) → ℝ)
  e₁.trans (e₂.trans (e₃.trans e₄))
def hardSphereNBCVolumeFlat
    {k d : Nat} [NeZero k]
    (T : Finset (Sym2 (Fin k))) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin ((k - 1) * d)))).real
    (hardSphereFlattenEquiv k d ''
      nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := d)) T)
end
end HsVirial


