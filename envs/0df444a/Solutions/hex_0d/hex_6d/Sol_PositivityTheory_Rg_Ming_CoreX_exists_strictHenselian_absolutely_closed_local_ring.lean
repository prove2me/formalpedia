-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.CoreX.exists_strictHenselian_absolutely_closed_local_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:19.873124+00:00
-- url     : https://prove2.me/submissions/4e9311e6-8c20-4def-a9fb-038b261bed5a

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
import Theorems.hex_ee.hex_97.Thm_PositivityTheory_Rg_Ming_CoreX_colC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r j : ℕ}
namespace PositivityTheory.Rg.Ming.CoreX
theorem _root_.solution (hjn : j ≤ n) (hjr : j ≤ r) {c : kˣ} (hc : valuation k (c : k) < 1)
    {x : Matrix (Fin n) (Fin r) k} (hL : Lc hjr c x) (hrk : x.rank ≤ j) :
    ∃ T : Fin j → Fin r → k, ∀ i l, x i l = ∑ a, T a l * x i (Fin.castLE hjr a) := by
  let v : Fin j → (Fin n → k) := fun a i => x i (Fin.castLE hjr a)
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h0 : ∀ i, valuation k (∑ b, g b * x i (Fin.castLE hjr b)) ≤ 0 := by
      intro i
      have := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
      rw [this, Valuation.map_zero]
    have := (colC hjn hjr hc hL g 0).1 h0 a
    exact (valuation k).zero_iff.1 (le_antisymm this zero_le')
  have hsub : Submodule.span k (Set.range v) ≤ LinearMap.range x.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single (Fin.castLE hjr a) 1, ?_⟩
    funext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, v]
  have heq : Submodule.span k (Set.range v) = LinearMap.range x.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    exact hrk
  have hmem : ∀ l : Fin r, (fun i => x i l) ∈ Submodule.span k (Set.range v) := by
    intro l
    rw [heq]
    refine ⟨Pi.single l 1, ?_⟩
    funext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  choose T hT using fun l => (Submodule.mem_span_range_iff_exists_fun k).1 (hmem l)
  refine ⟨fun a l => T l a, fun i l => ?_⟩
  have := congrFun (hT l) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at this
  exact this.symm
end PositivityTheory.Rg.Ming.CoreX
