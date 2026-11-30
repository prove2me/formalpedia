-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.totalDegree_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:09:23.131963+00:00
-- url     : https://prove2.me/submissions/dcb4040f-efee-4660-b6f8-be4dc7589f81

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (t b : ℕ) (g : MvPolynomial (BVar N r t) (KK O)) (hg : g ∈ XiPolZ O N r t b) :
    g.totalDegree ≤ b := by
  classical
  have hg1 : g ∈ MvPolynomial.restrictSupport (KK O)
      {m | (∀ v ∈ m.support, ∃ c, v = xiVar N r t c) ∧ ∑ c, m (xiVar N r t c) = b} := hg.1
  rw [MvPolynomial.mem_restrictSupport_iff] at hg1
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨h1, h2⟩ := hg1 (Finset.mem_coe.2 hm)
  rw [← h2]
  have hinj : Function.Injective (xiVar N r t) := by
    intro c c' h
    unfold xiVar at h
    exact (Prod.mk.inj (Sum.inl.inj h)).2
  rw [← Finset.sum_image (f := fun v => m v) (s := Finset.univ) (g := xiVar N r t) (fun _ _ _ _ h => hinj h)]
  unfold Finsupp.sum
  refine Finset.sum_le_sum_of_subset ?_
  intro v hv
  obtain ⟨c, rfl⟩ := h1 v hv
  exact Finset.mem_image_of_mem _ (Finset.mem_univ c)
end Formalism.MainNotions.ColumnSystems.Pf
