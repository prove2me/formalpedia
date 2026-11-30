-- Prove2me | solution 1 for GlobalTheory.ThetaLatticePoints.single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:23:48.716202+00:00
-- url     : https://prove2.me/submissions/775cb741-b993-4d83-8c10-add487ce937a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f6.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_PolarLatticePairs
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PtHomInjective
import Theorems.hex_fd.hex_13.Thm_GlobalTheory_ThetaLatticePoints_ptHom_smul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_16.hex_14.Thm_GlobalTheory_OddGenus_mem_iff_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.ThetaLatticePoints
namespace GlobalTheory.ThetaLatticePoints
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (a d : ℕ) (i : Fin d) (j : Fin a)
    {t : D.host.E} (ht : t ∈ coefLat D cc) (r : 𝓞 D.host.E) :
    ptHom D cc δ a d (Matrix.single i j (r • t)) ∈ La0 D (tor0 D cc δ) a d := by
  induction ht using Submodule.span_induction generalizing r with
  | mem t ht =>
    obtain ⟨c, hc, m, hm, rfl⟩ := ht
    refine AddSubgroup.subset_closure ⟨δ * D.host.φ₀ ((c : D.host.K) : D.host.E),
      AddSubgroup.subset_closure ⟨c, hc, rfl⟩, Matrix.single i j (r • m), ?_, ?_⟩
    · refine (GlobalTheory.OddGenus.mem_iff_entries D a d _).2 fun k l => ?_
      rw [Matrix.single_apply]
      split_ifs
      · exact (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E).smul_mem r hm
      · exact D.host.AA0.zero_mem
    · rw [← ptHom_smul, Matrix.smul_single, smul_eq_mul, mul_smul_comm]
  | zero => rw [smul_zero, Matrix.single_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add, Matrix.single_add, map_add]; exact add_mem (hx r) (hy r)
  | smul s x _ hx => rw [smul_smul]; exact hx _
end GlobalTheory.ThetaLatticePoints
