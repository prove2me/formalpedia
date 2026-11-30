-- Prove2me | Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T17:11:07.693899+00:00
-- url     : https://prove2.me/theorems/08f4c91a-c810-57c8-839f-85ac291443fc
-- title:
--   Norm Induction Of Estimates
-- statement:
--   Definitions and structural lemmas for Norm Induction Of Estimates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormInductionOfEstimates.lean

import Mathlib
import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_49.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarHaar
import Definitions.hex_9d.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdConsA
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a9.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_muCD_isHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal ComplexOrder
namespace GlobalTheory.CompanionTheory.RgFdNorm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgFd
variable {n : ℕ}
abbrev IP (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}
def al (lam : Fin n → ℝ) (p : IP n) : ℝ := lam p.1.1 - lam p.1.2
def be (p : IP n) : ℝ := ((p.1.2 : ℕ) : ℝ) - ((p.1.1 : ℕ) : ℝ)
def muS (ε : Fin n → Bool) : Measure (UJ ε) := muCD ε
instance muS_isHaar (ε : Fin n → Bool) : (muS ε).IsHaarMeasure := muCD_isHaar ε
def PP (ε : Fin n → Bool) : Measure (UJ ε × (KG ε × KG ε)) := (muS ε).prod ((dk ε).prod (dk ε))
end GlobalTheory.CompanionTheory.RgFdNorm


