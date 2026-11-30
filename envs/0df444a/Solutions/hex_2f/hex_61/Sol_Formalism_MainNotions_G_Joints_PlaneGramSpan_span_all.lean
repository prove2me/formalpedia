-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.span_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:28:57.72818+00:00
-- url     : https://prove2.me/submissions/5e2f03c7-3f75-4303-809a-b2415c993e08

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_90.hex_db.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_exists_lift
import Theorems.hex_33.hex_6b.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_mem_Pol_map
import Theorems.hex_30.hex_c2.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_comb_of_span
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e4.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_Psi_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution (h3a : Formalism.MainNotions.PlaneGramData.PathColumnBasisAtRing O) {N r : ℕ} [NeZero r] {LL : Letters (Fin N)} {d : Fin N → ℕ}
    [Fintype (Idx N r LL d)] (F : MvPolynomial (Fin N × Fin r) (KK O)) (hF : F ∈ Pol (KK O) r d)
    (hint : ∀ m, ∃ o : O, F.coeff m = algebraMap O (KK O) o) :
    ∃ l : Idx N r LL d → O, F = ∑ b, algebraMap O (KK O) (l b) • Psi (KK O) b.1.1.mu b.1.2 := by
  obtain ⟨F0, rfl⟩ := exists_lift F hint
  have h0 : F0 ∈ Pol O r d := (mem_Pol_map d F0).1 hF
  rw [← (h3a N r LL d).2] at h0
  have h1 : F0 ∈ Submodule.span O ((fun x : Idx N r LL d => Psi O x.1.1.mu x.1.2) '' Set.univ) := by
    refine Submodule.span_mono ?_ h0
    rintro G ⟨P, I, hI, rfl⟩
    exact ⟨⟨(P, I), hI⟩, Set.mem_univ _, rfl⟩
  obtain ⟨l, -, hl⟩ := comb_of_span _ _ F0 h1
  refine ⟨l, ?_⟩
  rw [hl]
  exact Finset.sum_congr rfl fun b _ => by rw [StandardMonomialSpace.Psi_map]
end Formalism.MainNotions.G.Joints.PlaneGramSpan
