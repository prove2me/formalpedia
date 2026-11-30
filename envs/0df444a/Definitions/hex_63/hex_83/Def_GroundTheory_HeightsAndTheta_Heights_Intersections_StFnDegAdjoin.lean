-- Prove2me | Definitions.hex_63.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StFnDegAdjoin
-- name    : GroundTheory_HeightsAndTheta_Heights_Intersections_StFnDegAdjoin
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:21:57.624543+00:00
-- url     : https://prove2.me/theorems/6383cb18-6695-48bd-849a-c7d2bb6ba280
-- title:
--   St Fn Deg Adjoin
-- statement:
--   Definitions and structural lemmas for St Fn Deg Adjoin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/StFnDegAdjoin.lean

import Mathlib
import Definitions.hex_69.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsFieldIntersection
import Definitions.hex_52.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRankAdjoinFrac
import Definitions.hex_91.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsChartRankAdjoin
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
def FnDegAdjoin.Statement : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (v : (Σ k, ι k) → (Σ k', ι' k')) (x' : (Σ k', ι' k') → Ω) (i' : ∀ k', ι' k'),
    (∀ k', x' ⟨k', i' k'⟩ ≠ 0) → IsMultiHomogIdeal (RingHom.ker (aeval x' : MRingOver F ι' →ₐ[F] Ω)) →
      letI := adjoinInclAlgebra F (Set.range_comp_subset_range v fun q => x' q / x' ⟨q.1, i' q.1⟩)
      fnDeg v (RingHom.ker (aeval x' : MRingOver F ι' →ₐ[F] Ω)) i' =
        Module.finrank (Algebra.adjoin F (Set.range ((fun q => x' q / x' ⟨q.1, i' q.1⟩) ∘ v)))
          (Algebra.adjoin F (Set.range fun q => x' q / x' ⟨q.1, i' q.1⟩))
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.Inter


