-- Prove2me | Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
-- name    : Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:54:24.19734+00:00
-- url     : https://prove2.me/theorems/133cc996-0685-5c57-ba2a-b01e6e50a713
-- title:
--   Dual DOf Dual Q
-- statement:
--   Definitions and structural lemmas for Dual DOf Dual Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/DualDOfDualQ.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
namespace GlobalTheory.CompanionTheory.TdDualD
section Gen
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
abbrev Ip (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O) (r : ℕ) : Submodule O ↥L.T :=
  (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥L.T)
theorem mem_Ip {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {ϖ : O} {r : ℕ} {x : ↥L.T} :
    x ∈ Ip L ϖ r ↔ ∃ y : ↥L.T, x = ϖ ^ r • y := by
  rw [Ip, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, trivial, rfl⟩
theorem Ip_anti {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {ϖ : O} {a b : ℕ} (h : a ≤ b) :
    Ip L ϖ b ≤ Ip L ϖ a := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_Ip.1 hx
  refine mem_Ip.2 ⟨ϖ ^ (b - a) • y, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]
theorem Ip_stable (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O) (r : ℕ) : StableSub L (Ip L ϖ r) := by
  intro g x hx
  obtain ⟨y, rfl⟩ := mem_Ip.1 hx
  exact mem_Ip.2 ⟨actT L g y, map_smul _ _ _⟩
def lq (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (I : Submodule O ↥L.T) (c : ↥L.T ⧸ I) : ↥L.T :=
  (Submodule.Quotient.mk_surjective I c).choose
theorem scale_cancel {ϖ : O} (hϖ : algebraMap O LL ϖ ≠ 0) (r : ℕ) (v : V) :
    ((algebraMap O LL ϖ)⁻¹ ^ r) • (ϖ ^ r • v) = v := by
  rw [← algebraMap_smul LL (ϖ ^ r) v, smul_smul, map_pow, ← mul_pow, inv_mul_cancel₀ hϖ, one_pow,
    one_smul]
def jr (L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ') {ϖ : O} (hϖ : algebraMap O LL ϖ ≠ 0) (r : ℕ) :
    (↥L'.T ⧸ Ip L' ϖ r) →ₗ[O] V' ⧸ L'.T :=
  (Ip L' ϖ r).liftQ
    (L'.T.mkQ ∘ₗ ((((algebraMap O LL ϖ)⁻¹ ^ r) • (LinearMap.id : V' →ₗ[LL] V')).restrictScalars O) ∘ₗ
      L'.T.subtype) (by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_Ip.1 hx
    rw [LinearMap.mem_ker]
    have : ((algebraMap O LL ϖ)⁻¹ ^ r) • (((ϖ ^ r • y : ↥L'.T)) : V') = (y : V') := by
      rw [Submodule.coe_smul]
      exact scale_cancel hϖ r _
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, LinearMap.id_apply, this, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 y.2)
def XX (Cob : (G × G → LL) → Prop) (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ)
    (L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ') (P : V →ₗ[LL] V' →ₗ[LL] LL) (ϖ : O)
    (S : Submodule O (G → V' ⧸ L'.T)) (c : G → V' ⧸ L'.T) (r : ℕ) :
    Set (G → ↥L.T ⧸ Ip L ϖ r) :=
  {d | d ∈ quotientCocycles L _ (Ip_stable L ϖ r) ∧
    (∀ s ∈ S, (∀ h, ϖ ^ r • s h = 0) → Cob (cupLD L' P (fun g => (lq L _ (d g) : V)) s)) ∧
    ¬ Cob (cupLD L' P (fun g => (lq L _ (d g) : V)) c)}
def stp (L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O) (r : ℕ) :
    (↥L.T ⧸ Ip L ϖ (r + 1)) →ₗ[O] (↥L.T ⧸ Ip L ϖ r) :=
  Submodule.mapQ _ _ LinearMap.id (fun _ hx => Ip_anti (Nat.le_succ r) hx)
end Gen
end GlobalTheory.CompanionTheory.TdDualD


