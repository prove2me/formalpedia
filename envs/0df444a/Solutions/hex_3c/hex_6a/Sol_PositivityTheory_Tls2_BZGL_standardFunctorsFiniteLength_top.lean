-- Prove2me | solution 1 for PositivityTheory.Tls2.BZGL.standardFunctorsFiniteLength_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:31.448188+00:00
-- url     : https://prove2.me/submissions/5104b20a-246b-49f5-9ac1-c81d3ccbac08

import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ce.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLengthStatement
import Definitions.hex_db.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLengthStatement
import Definitions.hex_0b.hex_71.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopStd
import Theorems.hex_0e.hex_0f.Thm_GlobalTheory_T_jacquet_module_finite_length
import Theorems.hex_6a.hex_46.Thm_GlobalTheory_T_parabolic_induction_finite_length
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.BZGL
theorem solution : GlobalTheory.Published.StandardFunctorsFiniteLength := by
  intro k _ _ _ _ r d _
  refine ⟨fun V _ _ π hπ hl => ?_, fun W _ _ ρ hρ hl => ?_⟩
  · exact GlobalTheory.T.jacquet_module_finite_length k (Fin r) (Fin (∑ a, d a)) (fun a => Fin (d a)) finSigmaFinEquiv V π hπ hl
  · exact GlobalTheory.T.parabolic_induction_finite_length k (Fin r) (Fin (∑ a, d a)) (fun a => Fin (d a)) finSigmaFinEquiv W ρ hρ hl
