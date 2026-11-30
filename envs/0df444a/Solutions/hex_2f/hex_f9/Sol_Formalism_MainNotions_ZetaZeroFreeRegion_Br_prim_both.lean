-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.Br.prim_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:52:05.522771+00:00
-- url     : https://prove2.me/submissions/cbf28821-fe2c-4124-8a09-a057f7c2b7dc

import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_be.hex_ca.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_c9.hex_1d.Def_Development_AutomorphicArithmetic_ConductorsKronecker_ChCond
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_88.hex_cb.Def_Development_AutomorphicArithmetic_PrimitiveCosets_hostFactsS
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_DedekindLFunctions_LandauTheorems_ChBalance
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_CostPropositionBasicBound
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_a1.hex_90.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_prim_unique
import Theorems.hex_03.hex_49.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_reads0
import Theorems.hex_0d.hex_a4.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_Br_prim_spec
import Theorems.hex_23.hex_5f.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_unram
import Theorems.hex_ce.hex_28.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorLiftingHypotheses_prim_unique
import Theorems.hex_bf.hex_0e.Thm_P2M_UpperTheory_Comparison__hostFactsS_fb5313d5199c
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions Formalism.LFunctionChainParameters Finset
open scoped Pointwise ComplexConjugate
open Classical
variable (D : D7)
namespace Formalism.MainNotions.ZetaZeroFreeRegion.Br
theorem _root_.solution (ψ : Chr D) :
    (∀ n : ℕ, (prim D ψ).2 (n : ZMod (prim D ψ).1) =
      (chi0 D ψ).primitiveCharacter (n : ZMod (chi0 D ψ).conductor)) ∧
    ((prim D ψ).2 = 1 ↔ (chi0 D ψ).primitiveCharacter = 1) := by
  have hU : ∀ p : ℕ, p.Prime → ¬ p ∣ D.host.condN →
      (prim D ψ).2 (p : ZMod (prim D ψ).1) = (chiP D ψ).2 (p : ZMod (chiP D ψ).1) := by
    intro p hp hpN
    have hu := Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_unram D p hp hpN
    rw [(prim_spec D ψ).2 p hu, (reads0 D ψ).2 p hu]
  exact prim_unique (prim D ψ).2 (chiP D ψ).2 (prim_spec D ψ).1 (reads0 D ψ).1 D.host.condN
    (Formalism.MainNotions.GlobalTheoryTheory.ConductorLiftingHypotheses.hostN_ne D) hU
end Formalism.MainNotions.ZetaZeroFreeRegion.Br
