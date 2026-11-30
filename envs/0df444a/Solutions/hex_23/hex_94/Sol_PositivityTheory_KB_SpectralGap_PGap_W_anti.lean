-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.W_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:43:36.08257+00:00
-- url     : https://prove2.me/submissions/18a659bf-f3f2-4d5c-ba46-8af0d05f1cdc

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Theorems.hex_77.hex_27.Thm_PositivityTheory_KB_SpectralGap_PGap_idx_ne
import Theorems.hex_c3.hex_51.Thm_PositivityTheory_KB_SpectralGap_PGap_u_inv
import Theorems.hex_f8.hex_47.Thm_PositivityTheory_KB_SpectralGap_PGap_u_id
import Theorems.hex_22.hex_48.Thm_PositivityTheory_KB_SpectralGap_PGap_u_trans
import Theorems.hex_f8.hex_69.Thm_PositivityTheory_KB_SpectralGap_PGap_good_avg
import Theorems.hex_42.hex_27.Thm_PositivityTheory_KB_SpectralGap_PGap_cls_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Countable Λ] [Group S] [MeasurableSpace S] [MeasurableMul S]
  {μ : Measure S} [μ.IsMulLeftInvariant] {j : Λ →* S}
  (hU : Unfold) (hj : Function.Injective j) {B : Subgroup Λ} {DB : Set S}
  (hDB : IsFundamentalDomain (B.map j) DB μ)
include hU hj hDB
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {E K : Subgroup Λ} (hBE : B ≤ E) (hEK : E ≤ K) (hiK : (B.subgroupOf K).index ≠ 0)
    {DE DK : Set S} (hDE : IsFundamentalDomain (E.map j) DE μ)
    (hDK : IsFundamentalDomain (K.map j) DK μ) : W j B μ DB K ≤ W j B μ DB E := by
  have hiE : (B.subgroupOf E).index ≠ 0 := (idx_ne hBE hEK hiK).1
  have hBK : B ≤ K := hBE.trans hEK
  unfold W
  apply Submodule.orthogonal_le
  rw [Submodule.span_le]
  rintro f ⟨r, hr, hr', rfl⟩
  have hK1 : Good j B μ DB (avg j B K r) := good_avg hU hj hDB hBK hiK hDK hr
  have hK2 : Good j B μ DB (avg j B K (avg j B E r)) := good_avg hU hj hDB hBK hiK hDK hr'
  have htow : avg j B K (avg j B E r) = avg j B K r := by
    rw [← u_trans μ hU hj hBK hiK hBE hEK hr'.2.1,
      u_id μ hU hj hBE hiE (u_inv μ hU hj hBE hiE hr.2.1),
      u_trans μ hU hj hBK hiK hBE hEK hr.2.1]
  have hd1 : Good j B μ DB (fun x => r x - avg j B K r x) :=
    ⟨hr.1.sub hK1.1, fun γ hγ x => by simp only [hr.2.1 γ hγ x, hK1.2.1 γ hγ x], hr.2.2.sub hK1.2.2⟩
  have hd2 : Good j B μ DB (fun x => avg j B E r x - avg j B K (avg j B E r) x) :=
    ⟨hr'.1.sub hK2.1, fun γ hγ x => by simp only [hr'.2.1 γ hγ x, hK2.2.1 γ hγ x], hr'.2.2.sub hK2.2.2⟩
  have heq : cls j B μ DB (fun x => r x - avg j B E r x) =
      cls j B μ DB (fun x => r x - avg j B K r x) -
        cls j B μ DB (fun x => avg j B E r x - avg j B K (avg j B E r) x) := by
    rw [← cls_sub hd1 hd2]
    congr 1
    funext x
    rw [htow]
    ring
  show _ ∈ Submodule.span ℝ (R j B μ DB K)
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨r, hr, hK1, rfl⟩)
    (Submodule.subset_span ⟨avg j B E r, hr', hK2, rfl⟩)
end PositivityTheory.KB.SpectralGap.PGap
