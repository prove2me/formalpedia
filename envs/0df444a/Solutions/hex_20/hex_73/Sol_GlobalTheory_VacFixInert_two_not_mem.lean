-- Prove2me | solution 1 for GlobalTheory.VacFixInert.two_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:27:54.930926+00:00
-- url     : https://prove2.me/submissions/35959696-9d7e-488c-8193-a7a1392d4a1e

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_82.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevelsStatement
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Theorems.hex_08.hex_d6.Thm_Formalism_DivisionValues_ReductionFirst_cO_coe
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b0.hex_ce.Thm_GlobalTheory_IdemSupport_cO_coe
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.VacFixInert
open GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.VacFixInert
theorem _root_.solution {P : Pl D.host.E} (hc : P = cP P) : (2 : 𝓞 D.host.F) ∉ (P.under (𝓞 D.host.F)).asIdeal := by
  intro h2
  have h : ((2 : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := by
    have := Ideal.mem_comap.1 h2
    rw [map_ofNat] at this
    rw [Nat.cast_ofNat]
    exact this
  refine Formalism.MainNotions.KudlaSiegelWeil.InertConditionsOfHost.not_fixed_ram D P 2 (Or.inl rfl) h (Ideal.ext fun x => ?_)
  rw [Ideal.mem_comap]
  have : Formalism.MainNotions.KudlaSiegelWeil.InertConditionsOfHost.sgO D x = cO D x := by
    apply RingOfIntegers.ext
    rw [cO_coe]
    show D.host.conj (x : D.host.E) = _
    exact (Formalism.BasicNotions.Examples₂.star_eq_conj D.host _).symm
  rw [this, ← mem_cP, ← hc]
end GlobalTheory.VacFixInert
