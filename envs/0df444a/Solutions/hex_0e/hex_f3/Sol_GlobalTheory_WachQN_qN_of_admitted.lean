-- Prove2me | solution 1 for GlobalTheory.WachQN.qN_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:25:21.182056+00:00
-- url     : https://prove2.me/submissions/eeeb33dd-e633-43b0-a11c-7ba91c582d25

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_5a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdditiveOfSumFor
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinesAtOfLatticeAtLevels
import Definitions.hex_fc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsOverLettersOfCrysWith
import Definitions.hex_90.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMulIntegralBis
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmitted
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_56.hex_8d.Thm_GlobalTheory_SenLines_coords_of_lines
import Theorems.hex_4a.hex_48.Thm_GlobalTheory_SenLines_exists_qFrame
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_SenLines_finrank_lattice
import Theorems.hex_28.hex_9b.Thm_GlobalTheory_SenLines_senPair
import Theorems.hex_ba.hex_86.Thm_GlobalTheory_SenOperator_linesAt_of_record
import Theorems.hex_85.hex_c2.Thm_GlobalTheory_SenOperator_senOp_of_diag
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_WachFree_wach_free
import Theorems.hex_3c.hex_40.Thm_GlobalTheory_WachQN_heights_of_admitted
import Theorems.hex_99.hex_1c.Thm_GlobalTheory_WachQN_invBasis_of_admitted
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_WachQN_saturated_caseA
import Theorems.hex_1f.hex_85.Thm_GlobalTheory_WachRankOne_rankOne_of_senOp
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_WachTie_exists_invariant_basis
import Theorems.hex_27.hex_4d.Thm_GlobalTheory_WachUse_additive_of_caseA
import Theorems.hex_68.hex_82.Thm_P2M_GlobalTheory_SenLines_tie___e2399f0122a5
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
set_option maxHeartbeats 1000000
theorem senOp_of_lines {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P}
    {E : LocFon l P AI H} (C : LocCmpT l P AI H E) {K LL : FinExt l} (hA : CaseA K LL)
    (hL : ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ),
      CrysWith (P.PD K) (H.W K 1 LL hA.2.2).emb T.ρ U → ∀ i,
      ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l ∧ LinesAt (H.W K 1 LL hA.2.2) T i ζ (U i)) :
    SenOp (H.W K 1 LL hA.2.2) := by
  have hinj : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  refine senOp_of_diag _ hinj fun T U hcr g hg => ?_
  have hp := P.PD_p K
  obtain ⟨hdvr, -, hl⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨hcard, J, hJ⟩ := GlobalTheory.SenLines.exists_qFrame P K LL (H.W K 1 LL hA.2.2) g hA (by rw [hg, hp])
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hχ : algebraMap ↥(OL LL) ↥LL.1 ((H.W K 1 LL hA.2.2).χΓ g : ↥(OL LL)) = 1 + ((P.PD K).p : ↥LL.1) := by
    rw [hg, map_add, map_one, map_natCast]
  have hl' : ¬ IsUnit (((P.PD K).p : ℕ) : ↥(OL LL)) := hp.symm ▸ hl
  obtain ⟨b₀⟩ := GlobalTheory.WachFree.wach_free P H K 1 LL hA.2.2 T hcr.1
  obtain ⟨b, hb⟩ := GlobalTheory.WachTie.exists_invariant_basis _ T hcard ⟨b₀.reindex (finCongr (finrank_lattice T.L))⟩
  refine ⟨⟨J, hJ⟩, fun i j' hj => ?_⟩
  obtain ⟨ζ, hζ, hlines⟩ := hL T U hcr i
  have hζ' : IsPrimitiveRoot ζ (P.PD K).p := hp.symm ▸ hζ
  obtain ⟨hρ, hγ⟩ := tie_γ _ (C.C K 1 LL hA.2.2).tie hχ hζ'
  exact (senPair _ T J i hinj hl' hJ b hb ζ hζ' (hρ i) _ (coords_of_lines _ T i g ζ _ hlines (hγ T hcr.1 i))
    1 1 (by simp) (by simp) 0 1 (by simp)).1 0 j' hj
end GlobalTheory.SenOperator
end
end
section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
theorem senOp_of_record : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL), GlobalTheory.WachUse.SenOp ((HW l).W K 1 LL hA.2.2) :=
  fun D HW F Cm l _ _ _ hA => senOp_of_lines (Cm l) hA (linesAt_of_record D HW F Cm l hA)
end GlobalTheory.SenOperator
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.WachQN
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    tableLineDegreeTwo.admitted D HW F Cm → ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL),
      GlobalTheory.WachUse.QN ((HW l).W K 1 LL hA.2.2) := by
  intro D HW F Cm h l _ K LL hA
  have hI := invBasis_of_admitted D HW F h.2.2.2.2.2.2.2.2.1 l K LL hA
  have hS := GlobalTheory.SenOperator.senOp_of_record D HW F Cm l K LL hA
  exact ⟨hI, heights_of_admitted D HW F h.2.2.2.2.1 l K LL hA,
    GlobalTheory.WachRankOne.rankOne_of_senOp (D.locA l) (HW l) (F l) (Cm l) K LL hA hI hS,
    saturated_caseA D HW l K LL hA,
    GlobalTheory.WachUse.additive_of_caseA (D.locA l) (HW l) (F l) (Cm l) K LL hA, hS⟩
