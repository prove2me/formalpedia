-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.ExactAnn.ann_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:52:23.329156+00:00
-- url     : https://prove2.me/submissions/52466c57-12c6-4bdc-a497-2173b93d3322

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
import Theorems.hex_49.hex_29.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_mem_of_orth
import Theorems.hex_19.hex_12.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_qIncl_injective
import Theorems.hex_90.hex_60.Thm_GlobalTheory_CompanionTheory_LocDual_ExactAnn_mem_of_mk_mem_range
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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


section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
namespace GlobalTheory.CompanionTheory.LocDual.ExactAnn
section Lin
variable {k : Type*} [Field k]
variable {E : Type*} [AddCommGroup E] [Module k E]
private theorem qIncl_quotient_mk_eq_mk_inclusion (B : Submodule k E) {S Z : Submodule k E} (h : S ≤ Z) (a : ↥S) :
    qIncl B h (Submodule.Quotient.mk a) = Submodule.Quotient.mk (Submodule.inclusion h a) := by
  rfl
variable {E' : Type*} [AddCommGroup E'] [Module k E']
end Lin
section Functional
variable {k : Type*} [Field k] {E E' F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup E']
  [Module k E'] [AddCommGroup F] [Module k F]
end Functional
section Cup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    (LL : Type) [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
variable {LL} {V V' : Type} [AddCommGroup V] [Module LL V] [AddCommGroup V'] [Module LL V']
end Cup
end GlobalTheory.CompanionTheory.LocDual.ExactAnn
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.ExactAnn
variable {k : Type*} [Field k]
variable {E : Type*} [AddCommGroup E] [Module k E]
variable {E' : Type*} [AddCommGroup E'] [Module k E']
namespace GlobalTheory.CompanionTheory.LocDual.ExactAnn
theorem _root_.solution (Z B S : Submodule k E) (Z' B' S' : Submodule k E')
    (Φ : ↥Z →ₗ[k] ↥Z' →ₗ[k] k)
    (hBl : ∀ a : ↥Z, (a : E) ∈ B → ∀ b, Φ a b = 0) (hBr : ∀ b : ↥Z', (b : E') ∈ B' → ∀ a, Φ a b = 0)
    (hL : ∀ a : ↥Z, (∀ b, Φ a b = 0) → (a : E) ∈ B) (hR : ∀ b : ↥Z', (∀ a, Φ a b = 0) → (b : E') ∈ B')
    [FiniteDimensional k (↥Z ⧸ B.comap Z.subtype)] [FiniteDimensional k (↥Z' ⧸ B'.comap Z'.subtype)]
    (hBS : B ≤ S) (hSZ : S ≤ Z) (hBS' : B' ≤ S') (hSZ' : S' ≤ Z')
    (horth : ∀ (a : ↥Z) (b : ↥Z'), (a : E) ∈ S → (b : E') ∈ S' → Φ a b = 0)
    (hdim : finrank k (↥Z ⧸ B.comap Z.subtype) ≤ finrank k (↥S ⧸ B.comap S.subtype) +
      finrank k (↥S' ⧸ B'.comap S'.subtype)) :
    (∀ a : ↥Z, (∀ b : ↥Z', (b : E') ∈ S' → Φ a b = 0) → (a : E) ∈ S) ∧
    (∀ b : ↥Z', (∀ a : ↥Z, (a : E) ∈ S → Φ a b = 0) → (b : E') ∈ S') := by
  classical
  let Ψ1 : (↥Z' ⧸ B'.comap Z'.subtype) →ₗ[k] ↥Z →ₗ[k] k :=
    (B'.comap Z'.subtype).liftQ Φ.flip (fun b hb => by
      rw [LinearMap.mem_ker]
      ext a
      simpa using hBr b hb a)
  let Φb : (↥Z ⧸ B.comap Z.subtype) →ₗ[k] (↥Z' ⧸ B'.comap Z'.subtype) →ₗ[k] k :=
    (B.comap Z.subtype).liftQ Ψ1.flip (fun a ha => by
      rw [LinearMap.mem_ker]
      ext b
      simpa [Ψ1] using hBl a ha b)
  have hΦb : ∀ a b, Φb (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = Φ a b := by
    intro a b
    simp [Φb, Ψ1]
  have hLb : ∀ x, (∀ y, Φb x y = 0) → x = 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    exact hL a fun b => by simpa [hΦb] using hx (Submodule.Quotient.mk b)
  have hRb : ∀ y, (∀ x, Φb x y = 0) → y = 0 := by
    intro y hy
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.mk_eq_zero]
    exact hR b fun a => by simpa [hΦb] using hy (Submodule.Quotient.mk a)
  have hSx : finrank k (LinearMap.range (qIncl B hSZ)) = finrank k (↥S ⧸ B.comap S.subtype) :=
    LinearMap.finrank_range_of_inj (qIncl_injective B hSZ)
  have hSy : finrank k (LinearMap.range (qIncl B' hSZ')) =
      finrank k (↥S' ⧸ B'.comap S'.subtype) :=
    LinearMap.finrank_range_of_inj (qIncl_injective B' hSZ')
  have horthb : ∀ x ∈ LinearMap.range (qIncl B hSZ), ∀ y ∈ LinearMap.range (qIncl B' hSZ'),
      Φb x y = 0 := by
    intro x hx y hy
    obtain ⟨p, rfl⟩ := LinearMap.mem_range.1 hx
    obtain ⟨q, rfl⟩ := LinearMap.mem_range.1 hy
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ p
    obtain ⟨s', rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [qIncl_quotient_mk_eq_mk_inclusion, hΦb]
    exact horth _ _ s.2 s'.2
  have hdimb : finrank k (↥Z ⧸ B.comap Z.subtype) ≤
      finrank k (LinearMap.range (qIncl B hSZ)) + finrank k (LinearMap.range (qIncl B' hSZ')) := by
    rw [hSx, hSy]
    exact hdim
  have hYX : finrank k (↥Z' ⧸ B'.comap Z'.subtype) ≤ finrank k (↥Z ⧸ B.comap Z.subtype) := by
    have hinj : Function.Injective
        (Φb.flip : (↥Z' ⧸ B'.comap Z'.subtype) →ₗ[k] Module.Dual k (↥Z ⧸ B.comap Z.subtype)) := by
      intro a b hab
      refine sub_eq_zero.1 (hRb (a - b) fun z => ?_)
      have e := LinearMap.congr_fun hab z
      simp only [LinearMap.flip_apply] at e
      rw [map_sub, e, sub_self]
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Subspace.dual_finrank_eq] at this
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hmem := mem_of_orth Φb hLb hRb _ _ horthb hdimb (Submodule.Quotient.mk a) (by
      intro y hy
      obtain ⟨q, rfl⟩ := LinearMap.mem_range.1 hy
      obtain ⟨s', rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [qIncl_quotient_mk_eq_mk_inclusion, hΦb]
      exact ha _ s'.2)
    exact mem_of_mk_mem_range hBS hSZ a hmem
  · have hmem := mem_of_orth Φb.flip (fun y h => hRb y fun x => by simpa using h x)
      (fun x h => hLb x fun y => by simpa using h y) _ _
      (fun y hy x hx => by rw [LinearMap.flip_apply]; exact horthb x hx y hy)
      (by rw [add_comm]; exact hYX.trans hdimb) (Submodule.Quotient.mk b) (by
        intro x hx
        obtain ⟨p, rfl⟩ := LinearMap.mem_range.1 hx
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ p
        simp only [qIncl_quotient_mk_eq_mk_inclusion, LinearMap.flip_apply, hΦb]
        exact hb _ s.2)
    exact mem_of_mk_mem_range hBS' hSZ' b hmem
end GlobalTheory.CompanionTheory.LocDual.ExactAnn
