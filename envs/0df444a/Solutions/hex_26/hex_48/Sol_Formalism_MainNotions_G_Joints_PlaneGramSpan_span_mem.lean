-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.span_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:38.581247+00:00
-- url     : https://prove2.me/submissions/95de5507-1797-43d4-8d50-33270ca6716e

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_90.hex_db.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_exists_lift
import Theorems.hex_33.hex_6b.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_mem_Pol_map
import Theorems.hex_30.hex_c2.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_comb_of_span
import Theorems.hex_98.hex_dc.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_withBot_le_int
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e4.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_Psi_map
import Theorems.hex_2a.hex_3d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_map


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
theorem _root_.solution (h3b : Formalism.MainNotions.PlaneGramData.PathSpanAtRing O) {N r : ℕ} [NeZero r] {LL : Letters (Fin N)} {d : Fin N → ℕ}
    [Fintype (Idx N r LL d)] (F : MvPolynomial (Fin N × Fin r) (KK O)) (hF : F ∈ Pol (KK O) r d)
    (hint : ∀ m, ∃ o : O, F.coeff m = algebraMap O (KK O) o) (th : Fin N → ℤ)
    (hth : ∀ i : Fin N, ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} F) :
    ∃ l : Idx N r LL d → O, (∀ b, l b ≠ 0 → ∀ i : Fin N, th i ≤ b.1.1.mu i.succ (lastIdx r)) ∧
      F = ∑ b, algebraMap O (KK O) (l b) • Psi (KK O) b.1.1.mu b.1.2 := by
  obtain ⟨F0, rfl⟩ := exists_lift F hint
  have h0 : F0 ∈ Pol O r d := (mem_Pol_map d F0).1 hF
  choose M hM using fun i : Fin N => withBot_le_int (lam1S LL {j | j ≤ i} F0)
  have hA := (h3b N r LL d).1 th M
  have h1 : F0 ∈ {G : MvPolynomial (Fin N × Fin r) O | G ∈ Pol O r d ∧ ∀ i : Fin N,
      ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} G ∧ lam1S LL {j | j ≤ i} G ≤ ((M i : ℤ) : WithBot ℤ)} := by
    refine ⟨h0, fun i => ⟨?_, hM i⟩⟩
    have := hth i
    rwa [StandardMonomialSpace.valS_map _ (IsFractionRing.injective O (KK O))] at this
  unfold Formalism.MainNotions.CovariantDegrees.A3at at hA
  rw [hA] at h1
  have h2 : F0 ∈ Submodule.span O ((fun x : Idx N r LL d => Psi O x.1.1.mu x.1.2) ''
      {b | ∀ i : Fin N, th i ≤ b.1.1.mu i.succ (lastIdx r)}) := by
    refine Submodule.span_mono ?_ h1
    rintro G ⟨P, I, hI, hc, rfl⟩
    exact ⟨⟨(P, I), hI⟩, fun i => (hc i).1, rfl⟩
  obtain ⟨l, hl1, hl⟩ := comb_of_span _ _ F0 h2
  refine ⟨l, hl1, ?_⟩
  rw [hl]
  exact Finset.sum_congr rfl fun b _ => by rw [StandardMonomialSpace.Psi_map]
end Formalism.MainNotions.G.Joints.PlaneGramSpan
