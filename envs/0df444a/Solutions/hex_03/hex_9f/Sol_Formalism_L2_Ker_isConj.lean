-- Prove2me | solution 1 for Formalism.L2.Ker.isConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:49.424633+00:00
-- url     : https://prove2.me/submissions/cca39c50-848d-4cea-be7d-83893c3abfa9

import Mathlib
import Definitions.hex_e0.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_BaseEx
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_aa.hex_77.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerPerPair
import Definitions.hex_d6.hex_dd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KernelLatticeT0Exists
import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerFourSq
import Definitions.hex_39.hex_87.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerExtC
import Definitions.hex_e1.hex_63.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSelfDual
import Definitions.hex_b5.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerSplit
import Definitions.hex_57.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetOrd
import Definitions.hex_41.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerDetFin
import Definitions.hex_91.hex_ff.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerTens
import Definitions.hex_fc.hex_69.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_KerLocIso
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Theorems.hex_10.hex_4c.Thm_Formalism_L2_Ker_bE_ne
import Theorems.hex_6a.hex_6b.Thm_Formalism_L2_Ker_conj_b
import Theorems.hex_73.hex_bc.Thm_Formalism_L2_Ker_conj_mem_K
import Theorems.hex_da.hex_6e.Thm_Formalism_L2_Ker_conj_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate Pointwise
open NumberField Formalism.BasicNotions Classical IntermediateField
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.MainNotions Formalism.FrobeniusOrbits
variable {R : Ranks} (H : Host R)
namespace Formalism.L2.Ker
theorem _root_.solution : PI.KerIso.IsConj H.K H.conj := by
  refine ⟨conj_conj H, fun k => ⟨⟨H.conj (k : H.E), conj_mem_K H k⟩, rfl⟩, ⟨bK H, ?_⟩⟩
  intro h
  have h1 : H.conj (H.sqd) = H.sqd := h
  rw [conj_b] at h1
  have h2 : (2 : H.E) * H.sqd = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · exact bE_ne H h3
end Formalism.L2.Ker
