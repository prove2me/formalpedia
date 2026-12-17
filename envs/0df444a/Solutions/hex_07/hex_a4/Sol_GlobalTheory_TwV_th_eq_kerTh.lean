-- Prove2me | solution 1 for GlobalTheory.TwV.th_eq_kerTh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:38.813121+00:00
-- url     : https://prove2.me/submissions/c94a9433-cfd2-40fc-9a26-a48e98e92a86

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticesTwoClassesAdmissibleStatement
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryPeriodNeZeroAndLatticeLawsStatement
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesHasReaderLevelStatement
import Definitions.hex_1d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldKernelPushforwardEqHostKernelFunctionStatement
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPosBadPrimesNoConjugatePairStatement
import Definitions.hex_9a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConsecutiveClassesKernelEqKernelFunctionTranspor
import Theorems.hex_c7.hex_66.Thm_GlobalTheory_T_columnFieldKernel_pushforward_eq_hostKernelFunction
import Theorems.hex_47.hex_52.Thm_GlobalTheory_T_finiteDatum_level_pos_badPrimes_no_conjugate_pair
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_T_finiteDatum_pair_classes_has_level
import Theorems.hex_1b.hex_92.Thm_GlobalTheory_T_kernelEntry_period_ne_zero_and_lattice_laws
import Theorems.hex_44.hex_47.Thm_GlobalTheory_T_transportedLattices_two_classes_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV
namespace GlobalTheory.TwV
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ Xi muT, AdLawAt A dtU a Xi muT → ∀ i (hi : i + 1 ≤ D.R.m) c c', (t.rd u μ).Th t.seam t.amb i c c' = kerTh t.B t.χ (ssRec t u μ) (t.rd u μ).lev (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N (i + 1) c')) (fun x => (t.rd u μ).Xi i c c' (seamHom t.seam x))) := by
  intro D L hT Gi Gl Kc Y cX ex t u μ St A dtU a hP hTie Xi muT hL i hi c c'
  obtain ⟨hδ, -, hV, -⟩ := GlobalTheory.T.kernelEntry_period_ne_zero_and_lattice_laws t
  obtain ⟨hl, hS⟩ := GlobalTheory.T.finiteDatum_level_pos_badPrimes_no_conjugate_pair A dtU a hP hTie
  exact GlobalTheory.T.columnFieldKernel_pushforward_eq_hostKernelFunction t.seam t.seam_ok t.B t.χ _ (t.rd u μ).SS (t.rd u μ).lev ((t.rd u μ).N i c) ((t.rd u μ).N (i + 1) c')
    ((t.rd u μ).Xi i c c') t.cc_ok t.δ_ok hδ hV hl hS (GlobalTheory.T.transportedLattices_two_classes_admissible t u μ i (i + 1) c c')
    (GlobalTheory.T.finiteDatum_pair_classes_has_level A dtU a hP hTie Xi muT hL i hi c c')
end GlobalTheory.TwV
