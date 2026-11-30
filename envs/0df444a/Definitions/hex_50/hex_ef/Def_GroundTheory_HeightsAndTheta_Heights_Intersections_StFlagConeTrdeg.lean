-- Prove2me | Definitions.hex_50.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagConeTrdeg
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StFlagConeTrdeg
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:20:28.35603+00:00
-- url     : https://prove2.me/theorems/50efa20c-49c8-4365-9523-23e49ed06aa5
-- title:
--   St Flag Cone Trdeg
-- statement:
--   Definitions and structural lemmas for St Flag Cone Trdeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StFlagConeTrdeg.lean

import Mathlib
import Definitions.hex_0d.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagBundleSt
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
def FlagConeTrdeg.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (N1 n : ℕ)
    (P : Ideal (MRing ι)) (B : Matrix (Fin n) (Fin N1) (FnField P)),
    P.IsPrime → IsHorizontal P → LinearIndependent (FnField P) B →
    Algebra.trdeg ℤ (MRing (FlagBundleBlocks ι N1 n) ⧸ flagIdeal P B) =
      Algebra.trdeg ℤ (MRing ι ⧸ P) + ((flagDim n + (n - 1) : ℕ) : Cardinal)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter


