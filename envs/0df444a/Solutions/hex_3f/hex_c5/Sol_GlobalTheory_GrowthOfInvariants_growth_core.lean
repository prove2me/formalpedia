-- Prove2me | solution 1 for GlobalTheory.GrowthOfInvariants.growth_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:50.716068+00:00
-- url     : https://prove2.me/submissions/267da9ae-5d3f-49e7-8b73-4f310ef7811b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTail
import Definitions.hex_c3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetFixedMemInvariants
import Definitions.hex_c6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_64.hex_b6.Thm_GlobalTheory_GrowthOfInvariants_card_quot_smul_top_of_basis
import Theorems.hex_b5.hex_46.Thm_GlobalTheory_GrowthOfInvariants_card_quot_span_pow
import Theorems.hex_5f.hex_96.Thm_GlobalTheory_GrowthOfInvariants_exists_artinRees_pow
import Theorems.hex_01.hex_33.Thm_GlobalTheory_GrowthOfInvariants_exists_basis_comap
import Theorems.hex_ce.hex_ab.Thm_GlobalTheory_GrowthOfInvariants_exists_fin_fixed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.GrowthOfInvariants
open Pointwise
namespace GlobalTheory.GrowthOfInvariants
theorem _root_.solution {G LL O V : Type} [Group G] [Field LL] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra O LL] [IsFractionRing O LL] [AddCommGroup V]
    [Module LL V] [Module O V] [IsScalarTower O LL V] [FiniteDimensional LL V]
    (ρ : Representation LL G V) (LA : Lattice (O := O) ρ) (a : O) (ha0 : a ≠ 0)
    (hfinq : ∀ n : ℕ, Finite (O ⧸ Ideal.span {a ^ n})) :
    ∃ C : ℕ, 0 < C ∧ ∀ (r : ℕ) (hI : StableSub LA (Ideal.span {a ^ r} • ⊤ : Submodule O ↥LA.T)),
      Nat.card (O ⧸ Ideal.span {a}) ^ (r * finrank LL ↥(H0V ρ)) ≤
        Nat.card {x : ↥LA.T ⧸ (Ideal.span {a ^ r} • ⊤ : Submodule O ↥LA.T) //
          ∀ g, actQ LA _ hI g x = x} ∧
      Nat.card {x : ↥LA.T ⧸ (Ideal.span {a ^ r} • ⊤ : Submodule O ↥LA.T) //
          ∀ g, actQ LA _ hI g x = x} ≤
        C * Nat.card (O ⧸ Ideal.span {a}) ^ (r * finrank LL ↥(H0V ρ)) := by
  haveI : Module.Free O LA.T := LA.free
  haveI : Module.Finite O LA.T := Module.Finite.iff_fg.2 LA.fg
  set T₀ : Submodule O LA.T := ((H0V ρ).restrictScalars O).comap LA.T.subtype with hT₀
  have hb := exists_basis_comap LA.T LA.span (H0V ρ)
  rcases hb with ⟨b0⟩
  have hH0 : ∀ v : V, v ∈ H0V ρ ↔ ∀ g, ρ g v = v := by
    intro v
    simp only [H0V, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero]
  have hsat : ∀ n (v : V), a ^ n • v ∈ H0V ρ → v ∈ H0V ρ := by
    intro n v hv
    have hne : algebraMap O LL (a ^ n) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n ha0))
    rw [← algebraMap_smul LL] at hv
    exact (Submodule.smul_mem_iff _ hne).1 hv
  have hposO : ∀ n, 0 < Nat.card (O ⧸ Ideal.span {a ^ n}) := fun n => by
    haveI := hfinq n; exact Nat.card_pos
  have hqpos : 0 < Nat.card (O ⧸ Ideal.span {a}) := by have := hposO 1; rwa [pow_one] at this
  have hcardT : ∀ n, Nat.card (LA.T ⧸ (Ideal.span {a ^ n} • ⊤ : Submodule O LA.T)) =
      Nat.card (O ⧸ Ideal.span {a ^ n}) ^ Fintype.card (Module.Free.ChooseBasisIndex O LA.T) :=
    fun n => card_quot_smul_top_of_basis (Module.Free.chooseBasis O LA.T) _
  have hcard0 : ∀ n, Nat.card (T₀ ⧸ (Ideal.span {a ^ n} • ⊤ : Submodule O T₀)) =
      Nat.card (O ⧸ Ideal.span {a}) ^ (n * finrank LL ↥(H0V ρ)) := by
    intro n
    rw [card_quot_smul_top_of_basis b0, card_quot_span_pow a ha0, Fintype.card_fin, ← pow_mul]
  have hfinT : ∀ n, Finite (LA.T ⧸ (Ideal.span {a ^ n} • ⊤ : Submodule O LA.T)) := fun n =>
    Nat.finite_of_card_ne_zero (by rw [hcardT]; exact pow_ne_zero _ (hposO n).ne')
  have hfin0 : ∀ n, Finite (T₀ ⧸ (Ideal.span {a ^ n} • ⊤ : Submodule O T₀)) := fun n =>
    Nat.finite_of_card_ne_zero (by rw [hcard0]; exact pow_ne_zero _ hqpos.ne')
  have memI : ∀ n (x : LA.T), x ∈ (Ideal.span {a ^ n} • ⊤ : Submodule O LA.T) ↔
      ∃ y : LA.T, a ^ n • y = x := by
    intro n x
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp

  have hs0 := exists_fin_fixed ρ
  rcases hs0 with ⟨k, gs, hs⟩
  let Φ : LA.T →ₗ[O] (Fin k → LA.T) := LinearMap.pi fun i => actT LA (gs i) - LinearMap.id
  have hc0 := exists_artinRees_pow (O := O) (M := LA.T) (P := Fin k → LA.T) Φ a
  rcases hc0 with ⟨c, hc⟩
  haveI := hfinT c
  refine ⟨Nat.card (LA.T ⧸ (Ideal.span {a ^ c} • ⊤ : Submodule O LA.T)), Nat.card_pos, ?_⟩
  intro r hI
  haveI := hfinT r
  haveI := hfin0 r
  let Ir : Submodule O LA.T := Ideal.span {a ^ r} • ⊤
  let I0 : Submodule O T₀ := Ideal.span {a ^ r} • ⊤
  let Jc : Submodule O LA.T := Ideal.span {a ^ c} • ⊤
  let f1 : T₀ →ₗ[O] LA.T ⧸ Ir := Ir.mkQ ∘ₗ T₀.subtype
  have hf1 : I0 ≤ LinearMap.ker f1 := by
    refine Submodule.smul_le.2 fun b hb t _ => ?_
    simp only [f1, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.coe_subtype, Submodule.coe_smul]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  let L0 := I0.liftQ f1 hf1
  have hL0 : ∀ t : T₀, L0 (Submodule.Quotient.mk t) = Submodule.Quotient.mk (t : LA.T) := fun t => rfl
  have hactmk : ∀ g (x : LA.T), actQ LA Ir hI g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (actT LA g x) := fun g x => rfl
  have hfix0 : ∀ (t : T₀) g, actT LA g (t : LA.T) = t := by
    intro t g
    apply Subtype.ext
    exact (hH0 _).1 t.2 g
  constructor
  ·
    have hinv : ∀ z, ∀ g, actQ LA Ir hI g (L0 z) = L0 z := by
      intro z g
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective I0 z
      rw [hL0, hactmk, hfix0]
    have hinj : Function.Injective L0 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro z hz
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective I0 z
      rw [hL0, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨y, hy⟩ := (memI r _).1 hz
      have hyT : (y : V) ∈ H0V ρ := by
        apply hsat r
        have : ((a ^ r • y : LA.T) : V) = ((t : LA.T) : V) := by rw [hy]
        rw [← Submodule.coe_smul]
        rw [this]; exact t.2
      rw [Submodule.Quotient.mk_eq_zero]
      have ht : t = a ^ r • (⟨y, hyT⟩ : T₀) := Subtype.ext hy.symm
      rw [ht]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    rw [← hcard0 r]
    exact Nat.card_le_card_of_injective (fun z => ⟨L0 z, hinv z⟩)
      (fun z1 z2 h12 => hinj (congrArg Subtype.val h12))
  ·
    let f2 : LA.T →ₗ[O] LA.T ⧸ Ir := Ir.mkQ ∘ₗ (a ^ (r - c) • LinearMap.id)
    have hf2 : Jc ≤ LinearMap.ker f2 := by
      refine Submodule.smul_le.2 fun b hb y _ => ?_
      obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      simp only [f2, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.smul_apply, LinearMap.id_apply]
      have hk : r - c + c = r + (r - c + c - r) := by omega
      have : a ^ (r - c) • (e * a ^ c) • y = a ^ r • ((e * a ^ (r - c + c - r)) • y) := by
        have hp : a ^ (r - c) * a ^ c = a ^ r * a ^ (r - c + c - r) := by
          rw [← pow_add, ← pow_add, ← hk]
        rw [smul_smul, smul_smul]
        congr 1
        linear_combination e * hp
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    let F := L0.coprod (Jc.liftQ f2 hf2)
    have hsurj : ∀ x : {x : LA.T ⧸ Ir // ∀ g, actQ LA Ir hI g x = x}, ∃ d, F d = x.1 := by
      rintro ⟨x, hx⟩
      obtain ⟨x0, rfl⟩ := Submodule.Quotient.mk_surjective Ir x
      have hdiv : ∀ g, ∃ y : LA.T, a ^ r • y = actT LA g x0 - x0 := by
        intro g
        have := hx g
        rw [hactmk, Submodule.Quotient.eq] at this
        exact (memI r _).1 this
      choose y hy using hdiv
      have hΦ : Φ x0 ∈ a ^ r • (⊤ : Submodule O (Fin k → LA.T)) := by
        rw [Submodule.mem_smul_pointwise_iff_exists]
        refine ⟨fun i => y (gs i), Submodule.mem_top, funext fun i => ?_⟩
        simp only [Φ, Pi.smul_apply, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply, hy]
      by_cases hrc : c ≤ r
      · obtain ⟨z, hz⟩ := hc r hrc x0 hΦ
        have ht : ((x0 - a ^ (r - c) • z : LA.T) : V) ∈ H0V ρ := by
          refine hs _ fun i => ?_
          have h1 := congrFun hz i
          simp only [Φ, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply, Pi.zero_apply,
            sub_eq_zero] at h1
          exact congrArg Subtype.val h1
        refine ⟨(Submodule.Quotient.mk ⟨x0 - a ^ (r - c) • z, ht⟩, Submodule.Quotient.mk z), ?_⟩
        simp only [F, LinearMap.coprod_apply, hL0, Submodule.liftQ_apply, f2, LinearMap.comp_apply,
          Submodule.mkQ_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [← Submodule.Quotient.mk_add, sub_add_cancel]
      · have h0 : r - c = 0 := by omega
        refine ⟨(0, Submodule.Quotient.mk x0), ?_⟩
        simp only [F, LinearMap.coprod_apply, map_zero, zero_add, Submodule.liftQ_apply, f2,
          LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply, LinearMap.id_apply, h0,
          pow_zero, one_smul]
    choose σ hσ using hsurj
    have hσinj : Function.Injective σ := fun x y hxy =>
      Subtype.ext (by rw [← hσ x, ← hσ y, hxy])
    calc _ ≤ Nat.card ((T₀ ⧸ I0) × (LA.T ⧸ Jc)) := Nat.card_le_card_of_injective σ hσinj
      _ = _ := by rw [Nat.card_prod, hcard0, mul_comm]
end GlobalTheory.GrowthOfInvariants
