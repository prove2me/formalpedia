-- Prove2me | Definitions.hex_aa.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherAlt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:46:36.398705+00:00
-- url     : https://prove2.me/theorems/aaf56e0a-db80-4624-a805-905176556a69
-- title:
--   Imports Further Alt
-- statement:
--   Definitions and structural lemmas for Imports Further Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ImportsFurtherAlt.lean

import Mathlib
import Definitions.hex_ee.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreTail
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
def FibreTranscendenceDegreeAlt.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (κ : K → K') (v : (Σ k, ι k) → (Σ k', ι' k')) (p : ℕ) [Fact p.Prime] (W' : Ideal (MRing ι')) (n : ℕ),
    IsBlockMap κ v → ((p : ℕ) : MRing ι') ∈ W' →
    IsProjVarF (W'.map (MvPolynomial.map (Int.castRingHom (ZMod p)))) n →
    IsProjVarF (imageVar (ZMod p) v (W'.map (MvPolynomial.map (Int.castRingHom (ZMod p))))) n →
    ∀ G' : GenFibre v W',
      Algebra.trdeg G'.Φ (IntermediateField.adjoin G'.Φ
        (Set.range fun q : (Σ k : FibreBlock κ, ι' k.1) => G'.x' ⟨q.1.1, q.2⟩)) = Fintype.card (FibreBlock κ)
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.Inter


