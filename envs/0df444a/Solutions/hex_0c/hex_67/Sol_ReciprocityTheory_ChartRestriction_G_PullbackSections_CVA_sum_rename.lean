-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.sum_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:17:46.745988+00:00
-- url     : https://prove2.me/submissions/92a89fad-da05-40f9-b929-b64b3cea7fbe

import Definitions.hex_0e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueIntegralGood
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate WithZero
open MvPolynomial
variable {T : Type} {r : T → ℕ} {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
theorem _root_.solution {k : Type} [CommRing k] (P : MvPolynomial (Letter T r n) k)
    (G : ((Σ σ : T, Fin (r σ)) × Fin n →₀ ℕ) → k) :
    ∑ mo ∈ (rename (lEq (T := T) (r := r) (n := n)) P).support, (rename lEq P).coeff mo * G mo =
      ∑ mo ∈ P.support, P.coeff mo * G (Finsupp.mapDomain lEq mo) := by
  classical
  rw [support_rename_of_injective lEq.injective, Finset.sum_image]
  · refine Finset.sum_congr rfl fun mo _ => ?_
    rw [coeff_rename_mapDomain lEq lEq.injective]
  · intro x _ y _ h
    exact Finsupp.mapDomain_injective lEq.injective h
end ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
