-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classList_sum_single_cf237c2966f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:53:49.095347+00:00
-- url     : https://prove2.me/submissions/b6132878-3683-4721-a18a-c62c17b7b873

import Mathlib
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_c9.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPairNum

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
variable {K : Type} [DecidableEq K] {ι : K → Type}
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
theorem _root_.solution {σ : Type*} (cls : σ → K → ℤ) {r : ℕ} (a : Fin r → σ) :
    (classList cls (∑ j, Finsupp.single (a j) 1)).Perm (List.ofFn fun j => cls (a j)) := by
  have hs : ∀ s : Multiset (Fin r), (s.map fun x => ({a x} : Multiset σ)).sum = s.map a := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih => simp [ih]
  rw [← Multiset.coe_eq_coe, classList, Multiset.coe_toList, map_sum]
  simp only [Finsupp.toMultiset_single, one_smul]
  rw [Finset.sum_eq_multiset_sum, hs, Multiset.map_map, ← Fin.univ_val_map]
  rfl
end GroundTheory.Heights₂.Heights.NumbersDVR.plainPairNumber
