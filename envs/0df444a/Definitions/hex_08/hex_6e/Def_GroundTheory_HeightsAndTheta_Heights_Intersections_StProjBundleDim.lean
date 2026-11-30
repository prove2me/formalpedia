-- Prove2me | Definitions.hex_08.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StProjBundleDim
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StProjBundleDim
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:21:47.607462+00:00
-- url     : https://prove2.me/theorems/086e483d-b9ec-44b1-ad56-d312bd5496d5
-- title:
--   St Proj Bundle Dim
-- statement:
--   Definitions and structural lemmas for St Proj Bundle Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StProjBundleDim.lean

import Mathlib
import Definitions.hex_74.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjLineRankTwoPushforwardHypotheses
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
def ProjBundleDim.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (N1 n : ℕ)
    (P : Ideal (MRing ι)) (d : ℕ) (B : Matrix (Fin n) (Fin N1) (FnField P)),
    IsArithVar P d → LinearIndependent (FnField P) B →
    ringKrullDim (MRing (PBlk ι N1) ⧸ projBundleIdeal P B) = ringKrullDim (MRing ι ⧸ P) + (n : WithBot ℕ∞)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


