-- Prove2me | Definitions.hex_36.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsArithVarNoBlocks
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:43.307835+00:00
-- url     : https://prove2.me/theorems/36302e81-3c0a-40c6-84aa-c894c07cb11e
-- title:
--   Not Is Arith Var No Blocks
-- statement:
--   Definitions and structural lemmas for Not Is Arith Var No Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/NotIsArithVarNoBlocks.lean

import Mathlib
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
def IntBridge.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)) (e : ℕ) (L : Fin e → HLine ι),
    ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar P (e + 1) → (∀ j, ReciprocityTheory.ChartRestriction.G.Geo.IsSmoothHerm (L j)) →
    (∀ Z ∈ (extC (P.map (MvPolynomial.map (Int.castRingHom ℚ)))).minimalPrimes, Nonempty (Res ι Z e)) →
    zIntQ (P.map (MvPolynomial.map (Int.castRingHom ℚ))) e (fun j => logH (L j)) (fun _ => 1) =
      ReciprocityTheory.ChartRestriction.G.Geo.ptsIntegral P (ReciprocityTheory.ChartRestriction.G.Geo.pot L) (fun _ => 1)
def ResComps.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (P0 : Ideal (MRing ι ℚ)) (e : ℕ),
    IsProjVarQ P0 e → ∀ Z ∈ (extC P0).minimalPrimes, Nonempty (Res ι Z e)
def DegreeGenericRes.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)) (e : ℕ) (L : Fin e → HLine ι),
    ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar P (e + 1) → (∀ j, ReciprocityTheory.ChartRestriction.G.Geo.IsSmoothHerm (L j)) →
    (∀ Z ∈ (extC (P.map (MvPolynomial.map (Int.castRingHom ℚ)))).minimalPrimes, Nonempty (Res ι Z e)) →
    ReciprocityTheory.ChartRestriction.G.Geo.ptsIntegral P (ReciprocityTheory.ChartRestriction.G.Geo.pot L) (fun _ => 1) =
      GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ)))
        (fun j => (L j).a)
def DegreesQModel.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)) (e : ℕ) (L : Fin e → HLine ι),
    ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar P (e + 1) → (∀ j, ReciprocityTheory.ChartRestriction.G.Geo.IsSmoothHerm (L j)) →
    (∀ Z ∈ (extC (P.map (MvPolynomial.map (Int.castRingHom ℚ)))).minimalPrimes, Nonempty (Res ι Z e)) →
    zIntQ (P.map (MvPolynomial.map (Int.castRingHom ℚ))) e (fun j => logH (L j)) (fun _ => 1) =
      GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ)))
        (fun j => (L j).a)
abbrev ι0 : Empty → Type := fun k => k.elim
instance instFintypeι0 : ∀ k : Empty, Fintype (ι0 k) := fun k => k.elim
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


