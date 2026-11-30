-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FamGood1.span_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:18.214305+00:00
-- url     : https://prove2.me/submissions/f97add03-0e57-4217-a3c7-03c56fa40c4d

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_07.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlattenMany
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Theorems.hex_93.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_le
import Theorems.hex_fe.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_span_stable
import Theorems.hex_f8.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_FamGood1_sup_stable
import Theorems.hex_c8.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_mem_spanOver_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FamGood1
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
namespace GlobalTheory.CompanionTheory.Ar.FamGood1
theorem _root_.solution (S T : Set E) : spanOver R (S ∪ T) = spanOver R S ⊔ spanOver R T := by
  apply le_antisymm
  · refine span_le R (sup_stable R (span_stable R S) (span_stable R T)) ?_
    rintro e (he | he)
    · exact AddSubgroup.mem_sup_left (mem_spanOver_of_mem R he)
    · exact AddSubgroup.mem_sup_right (mem_spanOver_of_mem R he)
  · exact sup_le (span_le R (span_stable R _) fun e he => mem_spanOver_of_mem R (Or.inl he))
      (span_le R (span_stable R _) fun e he => mem_spanOver_of_mem R (Or.inr he))
end GlobalTheory.CompanionTheory.Ar.FamGood1
