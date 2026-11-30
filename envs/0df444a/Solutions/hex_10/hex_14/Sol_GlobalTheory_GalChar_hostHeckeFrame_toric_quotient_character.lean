-- Prove2me | solution 1 for GlobalTheory.GalChar.hostHeckeFrame_toric_quotient_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:00:41.713555+00:00
-- url     : https://prove2.me/submissions/f089a7d7-e987-437c-a1ba-d695ee6014f3

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_d9.hex_7a.Thm_GlobalTheory_GalChar_toQ_injective
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_GalChar_AlmostIn_mul
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GalChar_AlmostIn_inv
import Theorems.hex_17.hex_15.Thm_GlobalTheory_GalChar_almostIn_of_valuesIn
import Theorems.hex_a3.hex_75.Thm_GlobalTheory_GalChar_isAlgPos_mul
import Theorems.hex_b8.hex_b7.Thm_GlobalTheory_GalChar_isAlgPos_inv
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_GalChar_IsGal_frob
import Theorems.hex_5f.hex_ed.Thm_GlobalTheory_GalChar_exists_unit
import Theorems.hex_53.hex_b1.Thm_GlobalTheory_GalChar_pow_eq_one_iff_of_val
import Theorems.hex_9c.hex_db.Thm_GlobalTheory_GalChar_IsGal_unr_iff
import Theorems.hex_32.hex_95.Thm_GlobalTheory_GalChar_IsGal_side
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_28.hex_fe.Thm_GlobalTheory_GalChar_exists_isGal
import Theorems.hex_9c.hex_6c.Thm_GlobalTheory_GalChar_continuous_ringHom
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_GalChar_notMem_of_ne
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_GalChar_sideIso_read
import Theorems.hex_9a.hex_d8.Thm_GlobalTheory_GalChar_inertialOrderFifteenChar_auxiliaryPrime_spec
import Theorems.hex_3f.hex_05.Thm_GlobalTheory_GalChar_exists_isAlgPos_mu0
import Theorems.hex_9f.hex_68.Thm_GlobalTheory_GalChar_del_alg
import Theorems.hex_e6.hex_4e.Thm_GlobalTheory_GalChar_IsGal_anti
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_08.hex_94.Thm_GlobalTheory_HeckeGal_isAlgPos_of_isAlg
import Theorems.hex_0c.hex_c0.Thm_GlobalTheory_Mem_CharAlg_isAlg_even_odd
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_13.hex_ee.Thm_GlobalTheory_Mem_WildChar_orders_on_units
import Theorems.hex_68.hex_9e.Thm_ReciprocityTheory_Gal_isFrob_frobOf
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) {art : Ideles H.E →* Gab H.E Ω}
variable [IsAlgClosure H.E Ω]
namespace GlobalTheory.GalChar
theorem _root_.solution (hcc : IsCMConjOm H.E Ω cc) (ha : IsGlobalArtin art) (he : ∀ j τ, ∃ z : ℤ, e j τ = z) :
    ToricHeckeQuotientCharacter H cc C art := by
  intro l _ O _ _ _ _ _ _ _ hO κ hκ ι K _ ε f f' hf hf' pD hpD delta hd O' _ _ _ _ _ hO' hlO' j b χ c hχF hχi hχw hμ hδ hχ
    S0 hS1 hS2 hS3 hS4
  have hl : l.Prime := Fact.out
  obtain ⟨hp, hpl, hpg, -, hD⟩ := inertialOrderFifteenChar_auxiliaryPrime_spec C (l := l)
  set p := if l = H.pde then H.pde' else H.pde
  have hmem : ∀ v, v ∈ pD ↔ OverP H p v := fun v => by rw [← Finset.mem_coe, hpD]; rfl
  obtain ⟨m, hm0, hm⟩ := hD.fin
  obtain ⟨n0, h0⟩ := exists_isAlgPos_mu0 C he j
  obtain ⟨n1, h1⟩ := (GlobalTheory.Mem.CharAlg.isAlg_even_odd R H).1 χ c hχi
  obtain ⟨r, hr⟩ := exists_isGal hO hκ ha
    (isAlgPos_mul (isAlgPos_mul h0 (del_alg C l)) (isAlgPos_inv (isAlgPos_of_isAlg h1))) (sideIso_read hf hf' b)
    (((almostIn_of_valuesIn hμ).mul (almostIn_of_valuesIn hδ)).mul (almostIn_of_valuesIn hχ).inv)
  have hl0 : ((l : ℕ) : O) ≠ 0 := fun h => by
    have := congrArg (toQ κ) h
    rw [map_natCast, map_zero] at this
    exact hl.ne_zero (by exact_mod_cast this)
  have hunr : ∀ v, v ∉ S0 → (C.mu0 j * delAt H C l * χ⁻¹).UnrAt v := fun v hv =>
    (((C.isMu0 j).unr v fun k hk => hv (hS2 k hk)).mul (hD.unr v fun hk => hv (hS3 ((hmem v).2 hk)))).mul (hS4 v hv).inv
  have hA := hr.anti hcc ha (hr.cont hO hκ) (((C.isMu0 j).triv.mul hD.triv).mul hχF.inv)
  refine ⟨r, _, fun P => algebraMap O O' (r (frobOf Ω P) : Oˣ), ⟨_, hr⟩, rfl,
    (continuous_ringHom hO hO' hl0 hlO' (algebraMap O O')).comp hr.2.1, fun v hv A hA σ hσ => ?_,
    fun v hv A hA σ hσ => ?_, fun g g' h => ?_, fun P hP A hA σ hσ => ?_⟩
  · rw [MonoidHom.comp_apply, (hr.unr_iff ha (Or.inl fun h => hv (hS1 h)) hA).2 (hunr v hv) σ hσ, map_one]
  · obtain ⟨x, hx, ex⟩ := exists_unit ha hA hσ
    have hv' := (hmem v).1 hv
    obtain ⟨n, hn⟩ := (GlobalTheory.Mem.WildChar.orders_on_units _ χ v).2 (hχw v hv) x hx
    have e1 := hr.loc (Or.inl (notMem_of_ne hp hl hpl hv')) ex
    rw [HChar.loc_mul, HChar.loc_mul, HChar.loc_inv,
      (C.isMu0 _).unr v (fun k => notMem_of_ne hp (H.g_prime k) (hpg k) hv') x hx, one_mul] at e1
    have e2 := hd.side hm0 hm b ex
    refine ⟨n, ?_⟩
    rw [MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_pow,
      (pow_eq_one_iff_of_val (κ := κ) (ι := sideIso ι b) (z := (χ.loc v x)⁻¹) ?_ _).2 (by rw [inv_pow, hn, inv_one]), map_one]
    rw [Units.val_mul, map_mul, map_mul, map_units_inv, map_inv₀, e1, e2, Units.val_mul,
      mul_comm, inv_mul_cancel_left₀ (Units.ne_zero _)]
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hA g g' h, map_inv]
  · have hPl : ((l : ℕ) : 𝓞 H.E) ∉ P.asIdeal := fun h => hP (hS1 h)
    have e1 := (hr.frob ha (Or.inl hPl) (hunr P hP) (isPlaceOver_placeOf Ω P) (isFrob_frobOf Ω P)).trans
      (hr.frob ha (Or.inl hPl) (hunr P hP) hA hσ).symm
    exact congrArg (algebraMap O O') (toQ_injective κ ((sideIso ι b).injective e1))
end GlobalTheory.GalChar
