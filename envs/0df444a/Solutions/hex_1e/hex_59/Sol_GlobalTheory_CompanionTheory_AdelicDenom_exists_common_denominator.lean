-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicDenom.exists_common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:53:47.188654+00:00
-- url     : https://prove2.me/submissions/8198feca-ad01-4783-83d9-a6212bfe2449

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_76.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicDenominator
import Theorems.hex_28.hex_0b.Thm_GlobalTheory_CompanionTheory_AdelicDenom_isOpen_integral
import Theorems.hex_72.hex_6b.Thm_GlobalTheory_CompanionTheory_AdelicDenom_natCast_integral
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_AdIdem_exists_nat_mul_integral
import Theorems.hex_70.hex_83.Thm_GlobalTheory_AdLat_OpenLat_isOpen_integral
import Theorems.hex_74.hex_25.Thm_GlobalTheory_AdeleBaseChange_exists_nat_mul_integral
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_IntegralFinAdele_exists_nat_mul_integral
import Theorems.hex_3b.hex_14.Thm_GlobalTheory_IntegralNeighbourhoodZero_isOpen_integral
import Theorems.hex_42.hex_48.Thm_GlobalTheory_IntegralOpen_isOpen_integral
import Theorems.hex_ad.hex_51.Thm_P2M_GlobalTheory_IntegralFinAdele_mul_apply__0be81b228c3f
import Theorems.hex_7c.hex_7f.Thm_P2M_GlobalTheory_OrbitGrowth_mul_apply__1ef562d11778
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicDenom
namespace GlobalTheory.CompanionTheory.AdelicDenom
theorem _root_.solution (F : Type) [Field F] [NumberField F] (K : Set (Af F))
    (hK : IsCompact K) :
    ∃ M : ℕ, 0 < M ∧ ∀ a ∈ K, ∀ v,
      ((M : Af F) * a) v ∈ HeightOneSpectrum.adicCompletionIntegers F v := by
  let U : {M : ℕ // 0 < M} → Set (Af F) := fun M =>
    (fun a => (M.1 : Af F) * a) ⁻¹'
      {a : Af F | ∀ v, a v ∈ HeightOneSpectrum.adicCompletionIntegers F v}
  have hU : ∀ M, IsOpen (U M) := fun M =>
    (isOpen_integral F).preimage (continuous_const_mul _)
  have hcov : K ⊆ ⋃ M, U M := fun a _ => by
    obtain ⟨M, hM, h⟩ := GlobalTheory.IntegralFinAdele.exists_nat_mul_integral F a
    exact Set.mem_iUnion.2 ⟨⟨M, hM⟩, h⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcov
  refine ⟨∏ m ∈ t, m.1, Finset.prod_pos fun m _ => m.2, fun a ha v => ?_⟩
  obtain ⟨m, hm, ham⟩ := Set.mem_iUnion₂.1 (ht ha)
  obtain ⟨c, hc⟩ : m.1 ∣ ∏ m ∈ t, m.1 := Finset.dvd_prod_of_mem (fun m => m.1) hm
  have h : ((∏ m ∈ t, m.1 : ℕ) : Af F) * a = (c : Af F) * ((m.1 : Af F) * a) := by
    rw [hc, Nat.cast_mul]; ring
  rw [h, GlobalTheory.IntegralFinAdele.mul_apply']
  exact mul_mem (natCast_integral F c v) (ham v)
end GlobalTheory.CompanionTheory.AdelicDenom
