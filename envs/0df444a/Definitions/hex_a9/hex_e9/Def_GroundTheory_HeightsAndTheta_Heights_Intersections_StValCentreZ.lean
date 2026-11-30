-- Prove2me | Definitions.hex_a9.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StValCentreZ
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StValCentreZ
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:59:56.05622+00:00
-- url     : https://prove2.me/theorems/a9e9552e-f089-4158-b7d3-9b1a94bb1bd4
-- title:
--   St Val Centre Z
-- statement:
--   Definitions and structural lemmas for St Val Centre Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StValCentreZ.lean

import Mathlib
import Definitions.hex_d6.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 IndefiniteRowSideFullHecke.Inter
def IsValCentre {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) [P.IsPrime]
    (R : ValuationSubring (FractionRing (MRing ι ⧸ P))) (y : Ideal (MRing ι)) : Prop :=
  IsMultiProjPrime y ∧ P ≤ y ∧
    ∀ (b : K → ℕ) (f g : MRing ι), IsMultiHomog f b → IsMultiHomog g b → g ∉ y →
      algebraMap (MRing ι ⧸ P) (FractionRing (MRing ι ⧸ P)) (Ideal.Quotient.mk P f) /
          algebraMap (MRing ι ⧸ P) (FractionRing (MRing ι ⧸ P)) (Ideal.Quotient.mk P g) ∈ R ∧
        (f ∈ y ↔ algebraMap (MRing ι ⧸ P) (FractionRing (MRing ι ⧸ P)) (Ideal.Quotient.mk P f) /
          algebraMap (MRing ι ⧸ P) (FractionRing (MRing ι ⧸ P)) (Ideal.Quotient.mk P g) ∈ R.nonunits)
def ValCentreZ.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (hP : IsMultiProjPrime P),
    haveI := hP.1
    ∀ R : ValuationSubring (FractionRing (MRing ι ⧸ P)), ∃ y : Ideal (MRing ι), IsValCentre P R y
end GroundTheory.Heights₂.Heights.Inter


