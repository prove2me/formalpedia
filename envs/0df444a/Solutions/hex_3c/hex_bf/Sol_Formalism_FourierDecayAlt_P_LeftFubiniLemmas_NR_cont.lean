-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.NR_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:17:55.212902+00:00
-- url     : https://prove2.me/submissions/43ef9260-13a3-4bef-a585-0ad148d83006

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_32.hex_10.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_embg_cont
import Theorems.hex_38.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_mup_cont
import Theorems.hex_8f.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_rn_cont
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_a8.hex_ef.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rcAct_cont
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_b1.hex_c6.Thm_Formalism_FourierDecayAlt_P_PBG_contDiff_starC
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.PBG.contDiff_starC
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution : Continuous (fun y : XR k p ρ => NR y) := by
  unfold NR
  have h1 : Continuous (fun y : XR k p ρ => U.embG k p ρ (Matrix.of y.1.2)) :=
    (Formalism.FourierDecayAlt.P.Dx2.SplitF.embg_cont (k := k) p ρ).comp continuous_fst.snd
  have h2 : Continuous (fun y : XR k p ρ => U.muP k p ρ (G.upper y.2.2)) :=
    (Formalism.FourierDecayAlt.P.Dx2.SplitF.mup_cont (k := k) p ρ).comp continuous_snd.snd
  have h3 : Continuous (fun y : XR k p ρ => U.Rn k p ρ (rcAct (Matrix.of y.1.1) y.2.1)) :=
    (Formalism.FourierDecayAlt.P.Dx2.SplitF.rn_cont (k := k) p ρ).comp
      (Continuous.comp (g := fun r : Mt k ρ × U.RC k p ρ => rcAct (Matrix.of r.1) r.2)
        (f := fun y : XR k p ρ => (y.1.1, y.2.1)) rcAct_cont (by fun_prop))
  exact (h1.matrix_mul h2).matrix_mul h3
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
