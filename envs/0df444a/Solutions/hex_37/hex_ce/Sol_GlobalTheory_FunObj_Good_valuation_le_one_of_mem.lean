-- Prove2me | solution 1 for GlobalTheory.FunObj.Good.valuation_le_one_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:06:30.462781+00:00
-- url     : https://prove2.me/submissions/bfb86d0f-c38b-4f4e-a865-6df95d242396

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Theorems.hex_32.hex_a5.Thm_GlobalTheory_FunObj_Good_valuation_nat
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_91.hex_6a.Thm_GlobalTheory_ChiGrid_StairConj_conj_AA_and_stA
import Theorems.hex_88.hex_cd.Thm_GlobalTheory_CoverHalf_not_mem_of_coprime
import Theorems.hex_2f.hex_4a.Thm_GlobalTheory_HalfCompare_exists_prime_under
import Theorems.hex_31.hex_5c.Thm_GlobalTheory_HalfCompare_mem_of_dvd
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_HalfCompare_not_mem_of_coprime
import Theorems.hex_11.hex_f9.Thm_GlobalTheory_HalfCompare_prime_dvd_absNorm_halfDifferent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_3d.hex_74.Thm_GlobalTheory_PosOneData_not_mem_of_coprime
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6d.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_mem_b
import Theorems.hex_1e.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_xi
import Theorems.hex_b2.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_normCc_mem_AA
import Theorems.hex_82.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_xi_mem_Dinv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Good
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
open GlobalTheory.HalfCompare (badInt exists_prime_under mem_of_dvd not_mem_of_coprime)
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA (Dinv xi_mem_Dinv int_of_xi normCc_mem_AA int_of_mem_b)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
  GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7}
namespace GlobalTheory.FunObj.Good
theorem _root_.solution {w : Pl D.host.E} (h : ((D.host.QS * D.host.q : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal) {a : D.host.E}
    (ha : a ∈ D.host.AA ∨ a ∈ D.host.AAbar) : w.valuation D.host.E a ≤ 1 := by
  have hn : ((Ideal.absNorm D.host.𝔟 : ℕ) : 𝓞 D.host.E) ∉ w.asIdeal := fun hm => by
    obtain ⟨p, hp, hP⟩ := exists_prime_under w
    exact h ((hP _).2 ((GlobalTheory.HalfCompare.prime_dvd_absNorm_halfDifferent D hp).1 ((hP _).1 hm)))
  have key : ∃ c : 𝓞 D.host.E, algebraMap _ _ c = a * (Ideal.absNorm D.host.𝔟 : ℕ) := by
    rcases ha with ha | ha
    · exact int_of_mem_b D (Ideal.absNorm_mem _) ha
    · obtain ⟨c, hc⟩ := int_of_mem_b D (Ideal.absNorm_mem _) (((GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA D).1.2 a).1 ha)
      refine ⟨GlobalTheory.IdemSupport.cO D c, ?_⟩
      change star (algebraMap _ D.host.E c) = _
      rw [hc, star_mul', star_star, star_natCast]
  obtain ⟨c, hc⟩ := key
  have : w.valuation D.host.E (algebraMap (𝓞 D.host.E) D.host.E c) ≤ 1 := w.valuation_le_one c
  rwa [hc, map_mul, valuation_nat hn, mul_one] at this
end GlobalTheory.FunObj.Good
