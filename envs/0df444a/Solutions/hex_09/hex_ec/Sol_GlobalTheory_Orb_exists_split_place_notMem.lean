-- Prove2me | solution 1 for GlobalTheory.Orb.exists_split_place_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:23:45.274461+00:00
-- url     : https://prove2.me/submissions/86bed2c6-f4cb-4f7e-8b5a-dc7a361bb4c4

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6b.hex_ab.Thm_GlobalTheory_AdelicU_existsUnique_splitPrime_eq
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
attribute [instance] TypeData.acg TypeData.mod TypeData.fd
omit [Submodule.IsLattice E L]
namespace GlobalTheory.Orb
theorem _root_.solution (h : IsCMExt F E σ) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ v ∉ S, Nonempty (E →ₐ[F] Fv F v) := by
  obtain ⟨a₀, ha₀, ha₁⟩ := exists_integer_conj_eq_neg h
  choose m hm hm0 using fun v : HeightOneSpectrum (𝓞 F) => Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  set a := algebraMap (𝓞 F) (𝓞 E) (∏ v ∈ S, m v) * a₀ with ha_def
  have ha0 : a ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2
    (Finset.prod_ne_zero_iff.2 fun v _ => hm0 v)) ha₀
  obtain ⟨s, hs⟩ : ∃ s : 𝓞 E →+* 𝓞 E, ∀ x, (s x : E) = σ x := ⟨RingOfIntegers.mapRingHom (σ : E →+* E), fun _ => rfl⟩
  have hc : ∀ c, s (algebraMap (𝓞 F) (𝓞 E) c) = algebraMap (𝓞 F) (𝓞 E) c := fun c =>
    RingOfIntegers.ext ((hs _).trans (σ.commutes (c : F)))
  have hsa : s a = -a := by
    rw [ha_def, map_mul, hc, show s a₀ = -a₀ from RingOfIntegers.ext ((hs a₀).trans ha₁), mul_neg]
  have ha : σ a = -a := (hs a).symm.trans (congrArg Subtype.val hsa)
  have hlt : ∀ w : InfinitePlace E, 1 < w ((1 + 2 * a : 𝓞 E) : E) :=
    one_lt_infinitePlace h (RingOfIntegers.coe_ne_zero_iff.2 ha0) ha
  obtain ⟨P, hP, hle⟩ := exists_max_ideal_of_mem_nonunits (not_isUnit_of_one_lt hlt)
  have h0 : (1 + 2 * a : 𝓞 E) ≠ 0 := fun e => by
    obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
    have := hlt w
    rw [e] at this
    norm_num at this
  have hs1 : s (1 - 2 * a) = 1 + 2 * a := by rw [map_sub, map_one, map_mul, map_ofNat, hsa]; ring
  have hm' : 1 - 2 * a ∈ P.comap s := by rwa [Ideal.mem_comap, hs1]
  have := hP.isPrime
  have hb : P ≠ ⊥ := fun e => h0 (by rwa [e, Ideal.mem_bot] at hle)
  have hb' : P.comap s ≠ ⊥ := fun e => h0 (by rw [e, Ideal.mem_bot] at hm'; rw [← hs1, hm', map_zero])
  obtain ⟨τ, -⟩ := existsUnique_splitPrime_eq h (w := ⟨P, hP.isPrime, hb⟩) (w' := ⟨P.comap s, inferInstance, hb'⟩)
    (fun e => hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
      have e' : P = P.comap s := congrArg HeightOneSpectrum.asIdeal e
      rw [← e'] at hm'
      convert sub_mem hle (P.mul_mem_right a (add_mem hle hm')) using 1
      ring))) rfl
    (HeightOneSpectrum.ext (Ideal.ext fun c => by
      change s (algebraMap (𝓞 F) (𝓞 E) c) ∈ P ↔ algebraMap (𝓞 F) (𝓞 E) c ∈ P
      rw [hc]))
  refine ⟨_, fun hv => hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_), ⟨τ⟩⟩
  have h1 : algebraMap (𝓞 F) (𝓞 E) (∏ v ∈ S, m v) ∈ P :=
    Ideal.mem_of_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem m hv)) (hm (HeightOneSpectrum.under (𝓞 F) ⟨P, hP.isPrime, hb⟩))
  convert sub_mem hle (P.mul_mem_left 2 (P.mul_mem_right a₀ h1)) using 1
  ring
end GlobalTheory.Orb
