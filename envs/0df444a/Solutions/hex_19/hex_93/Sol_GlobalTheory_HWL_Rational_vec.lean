-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:27:08.660434+00:00
-- url     : https://prove2.me/submissions/294e3767-604f-435b-b8c4-154f40700f56

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBall
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepComplete
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosure
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWach
import Theorems.hex_22.hex_69.Thm_P2M_GlobalTheory_HWL_Rational_ioE_let__52cfc456939a
import Theorems.hex_58.hex_bc.Thm_GlobalTheory_HWL_Rational_complete
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HWL_Rational_bounded_pole
import Theorems.hex_86.hex_55.Thm_GlobalTheory_HWL_Rational_closed
import Theorems.hex_8e.hex_13.Thm_GlobalTheory_HWL_Rational_fixH_ioE
import Theorems.hex_4f.hex_93.Thm_GlobalTheory_HWL_Rational_approx
import Theorems.hex_41.hex_94.Thm_GlobalTheory_HWL_Rational_mem_fixSub_iff
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_3e.hex_5a.Thm_GlobalTheory_DecomplFrob_frobenius_and_constants
import Theorems.hex_44.hex_57.Thm_GlobalTheory_DecomplMat_matrix_frob_sub_one_bijective
import Theorems.hex_2b.hex_b4.Thm_GlobalTheory_Decompl_FixL_fixSub_ladic
import Theorems.hex_9f.hex_72.Thm_GlobalTheory_Decompl_LAdic_ladic_RW
import Theorems.hex_6e.hex_32.Thm_GlobalTheory_Decompl_fixSub_nearPi_complete
import Theorems.hex_0c.hex_2d.Thm_GlobalTheory_Decompl_nearPi_sep_complete
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_46.hex_eb.Thm_GlobalTheory_HWL_Rational_padic_closed
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_HWL_Rational_sat_range
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_13.hex_eb.Thm_GlobalTheory_IoInj_ioE_injective_saturated_inter
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_PermutationExistence_main
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.Cyc
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
  {LL : FinExt l}
variable {Γ : GamS P K s LL} {R : WSer Γ}
set_option maxHeartbeats 1000000
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (hG : Good K s LL) (I : IoS AI R) (hW : IoW I) (d : ℕ) (Pm : Matrix (Fin d) (Fin d) R.EE)
    (z : Fin d → RW LL) (hz : ∀ i, FixH AI K (z i))
    (h : ∀ i, ∃ e, ∑ k, I.ioE (Pm i k) * φRW LL (z k) - z i = I.ioE e) : ∀ i, ∃ e, z i = I.ioE e := by
  obtain ⟨hinj, -, hs, -⟩ := GlobalTheory.IoInj.ioE_injective_saturated_inter l P AI K s LL hG Γ R I hW
  obtain ⟨f1, f2, f3⟩ := FixL.fixSub_ladic l P AI LL {g | g ∈ GK K ∧ P.χQ g = 1}
  obtain ⟨p1, p2, -, -⟩ := GlobalTheory.DecomplFrob.frobenius_and_constants l P AI LL s
  obtain ⟨l1, l2, -⟩ := LAdic.ladic_RW l LL
  obtain ⟨_, -, hl0, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  obtain ⟨-, -, r2, r3, -⟩ := TensorWitt.main l LL
  have hπ : piR AI LL s ∈ fixSub AI LL {g | g ∈ GK K ∧ P.χQ g = 1} := by
    have h1 : I.ioE _ = piR AI LL s := ioE_letπ I
    rw [← h1]
    exact (mem_fixSub_iff _).2 (fixH_ioE I _)
  exact (GlobalTheory.DecomplMat.matrix_frob_sub_one_bijective (RW LL) R.EE (RA LL)
    (I.ioE : R.EE →+* RW LL) (inclR LL : RA LL →+* RW LL) (φRW LL : RW LL →+* RW LL)
    (fixSub AI LL {g | g ∈ GK K ∧ P.χQ g = 1}) l (piR AI LL s) _ rfl
    (fun e => (mem_fixSub_iff _).2 (fixH_ioE I e)) f2 (fun e => ⟨_, (I.ioE_φ e).symm⟩) p1 p2
    (bounded_pole I (P.PD_p K)) f1 (sat_range (I.ioE : R.EE →+* RW LL) l1 hs)
    (fixSub_nearPi_complete l P AI LL s _ hπ)
    (closed I (P.PD_p K) hl0 r2 hinj l1 l2 r3 (nearPi_sep_complete l P AI LL s).1)
    (fun y hy m => approx hG I hW y ((mem_fixSub_iff _).1 hy) m) f3
    (padic_closed (I.ioE : R.EE →+* RW LL) l1 l2 hs (complete R (P.PD_p K))) d Pm).2 z
    (fun i => (mem_fixSub_iff _).2 (hz i)) h
end GlobalTheory.HWL.Rational
