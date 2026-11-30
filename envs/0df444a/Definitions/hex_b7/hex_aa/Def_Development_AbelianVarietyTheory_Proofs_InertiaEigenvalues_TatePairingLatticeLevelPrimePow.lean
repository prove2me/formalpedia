-- Prove2me | Definitions.hex_b7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeLevelPrimePow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeLevelPrimePow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:13:58.609232+00:00
-- url     : https://prove2.me/theorems/b7aaf75c-a45e-57b0-ae19-2456d186048b
-- title:
--   Tate Pairing Lattice Level Prime Pow
-- statement:
--   Definitions and structural lemmas for Tate Pairing Lattice Level Prime Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TatePairingLatticeLevelPrimePow.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatum
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_16.hex_39.Thm_GlobalTheory_TateFin_actQ_mul
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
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
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.TateLevel
section Gen
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (I : Submodule O ↥LA.T) (I' : Submodule O ↥LA'.T) (s : LL)
    (hsI : ∀ t ∈ I, ∀ y ∈ LA'.T, s * m (t : A.V) y ∈ L1.T)
    (hsI' : ∀ x ∈ LA.T, ∀ t ∈ I', s * m x (t : A'.V) ∈ L1.T)
def qpair : (↥LA.T ⧸ I) →ₗ[O] (↥LA'.T ⧸ I') →ₗ[O] (LL ⧸ L1.T) :=
  LinearMap.liftQ₂ I I'
    (LinearMap.mk₂ O
      (fun (t : ↥LA.T) (t' : ↥LA'.T) =>
        (Submodule.Quotient.mk (s * m (t : A.V) (t' : A'.V)) : LL ⧸ L1.T))
      (fun t u t' => by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply, mul_add,
          Submodule.Quotient.mk_add])
      (fun c t t' => by
        rw [Submodule.coe_smul, ← algebraMap_smul LL c (t : A.V), map_smul, LinearMap.smul_apply,
          smul_eq_mul, mul_left_comm, ← Algebra.smul_def, Submodule.Quotient.mk_smul])
      (fun t t' u' => by
        simp only [Submodule.coe_add, map_add, mul_add, Submodule.Quotient.mk_add])
      (fun c t t' => by
        rw [Submodule.coe_smul, ← algebraMap_smul LL c (t' : A'.V), map_smul, smul_eq_mul,
          mul_left_comm, ← Algebra.smul_def, Submodule.Quotient.mk_smul]))
    (fun t ht => LinearMap.mem_ker.2 (LinearMap.ext fun t' => by
      show (Submodule.Quotient.mk (s * m (t : A.V) (t' : A'.V)) : LL ⧸ L1.T) = 0
      exact (Submodule.Quotient.mk_eq_zero _).2 (hsI t ht t' t'.2)))
    (fun t' ht' => LinearMap.mem_ker.2 (LinearMap.ext fun t => by
      show (Submodule.Quotient.mk (s * m (t : A.V) (t' : A'.V)) : LL ⧸ L1.T) = 0
      exact (Submodule.Quotient.mk_eq_zero _).2 (hsI' t t.2 t' ht')))
theorem qpair_equiv (hI : StableSub LA I) (hI' : StableSub LA' I')
    (hm : ∀ g x y, m (A.ρ g x) (A'.ρ g y) = ((cycLL PD LL g : LLˣ) : LL) * m x y) (g : G)
    (x : ↥LA.T ⧸ I) (y : ↥LA'.T ⧸ I') :
    qpair m L1 I I' s hsI hsI' (actQ LA I hI g x) (actQ LA' I' hI' g y) =
      repD L1 g (qpair m L1 I I' s hsI hsI' x y) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  show (Submodule.Quotient.mk (s * m (A.ρ g (x : A.V)) (A'.ρ g (y : A'.V))) : LL ⧸ L1.T) =
    Submodule.Quotient.mk (charRep (cycLL PD LL) g (s * m (x : A.V) (y : A'.V)))
  rw [hm, mul_left_comm]
  rfl
def zq (hI' : StableSub LA' I') (c : G → ↥LA.T ⧸ I) (c' : G → ↥LA'.T ⧸ I') :
    G × G → LL ⧸ L1.T :=
  fun x => qpair m L1 I I' s hsI hsI' (c x.1) (actQ LA' I' hI' x.1 (c' x.2))
theorem cup_cocycle_d2_eq_zero (hI : StableSub LA I) (hI' : StableSub LA' I')
    (hm : ∀ g x y, m (A.ρ g x) (A'.ρ g y) = ((cycLL PD LL g : LLˣ) : LL) * m x y)
    {c : G → ↥LA.T ⧸ I} {c' : G → ↥LA'.T ⧸ I'} (hc : c ∈ quotientCocycles LA I hI) (hc' : c' ∈ quotientCocycles LA' I' hI') :
    ReciprocityTheory.Def.d2 (repD L1) (zq m L1 I I' s hsI hsI' hI' c c') = 0 := by
  funext x
  obtain ⟨g, h, k⟩ := x
  show repD L1 g (zq m L1 I I' s hsI hsI' hI' c c' (h, k)) - zq m L1 I I' s hsI hsI' hI' c c' (g * h, k)
    + zq m L1 I I' s hsI hsI' hI' c c' (g, h * k) - zq m L1 I I' s hsI hsI' hI' c c' (g, h) = 0
  simp only [zq]
  rw [← qpair_equiv m L1 I I' s hsI hsI' hI hI' hm, hc.2 g h, hc'.2 h k, GlobalTheory.TateFin.actQ_mul]
  simp only [map_add, LinearMap.add_apply]
  abel
theorem lc_act (hI' : StableSub LA' I') (hlc' : ∀ y, IsLocallyConstant fun g => actQ LA' I' hI' g y)
    (c' : G → ↥LA'.T ⧸ I') (hc' : IsLocallyConstant c') :
    IsLocallyConstant fun x : G × G => actQ LA' I' hI' x.1 (c' x.2) := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨g₀, h₀⟩
  obtain ⟨U₂, hU₂, hh₀, hc⟩ := (IsLocallyConstant.iff_exists_open _).1 hc' h₀
  obtain ⟨U₁, hU₁, hg₀, ha⟩ := (IsLocallyConstant.iff_exists_open _).1 (hlc' (c' h₀)) g₀
  refine ⟨U₁ ×ˢ U₂, hU₁.prod hU₂, ⟨hg₀, hh₀⟩, ?_⟩
  rintro ⟨g, h⟩ ⟨hg, hh⟩
  show actQ LA' I' hI' g (c' h) = actQ LA' I' hI' g₀ (c' h₀)
  rw [hc h hh]
  exact ha g hg
theorem cup_cocycle_mem_Z2 (hI : StableSub LA I) (hI' : StableSub LA' I')
    (hm : ∀ g x y, m (A.ρ g x) (A'.ρ g y) = ((cycLL PD LL g : LLˣ) : LL) * m x y)
    (hlc' : ∀ y, IsLocallyConstant fun g => actQ LA' I' hI' g y)
    {c : G → ↥LA.T ⧸ I} {c' : G → ↥LA'.T ⧸ I'} (hc : c ∈ quotientCocycles LA I hI) (hc' : c' ∈ quotientCocycles LA' I' hI') :
    zq m L1 I I' s hsI hsI' hI' c c' ∈ ReciprocityTheory.Def.Z2 (repD L1) ⊤ :=
  ⟨⟨(hc.1.comp_continuous continuous_fst).comp₂ (lc_act I' hI' hlc' c' hc'.1)
      (fun a b => qpair m L1 I I' s hsI hsI' a b), fun _ => Submodule.mem_top⟩,
    LinearMap.mem_ker.2 (cup_cocycle_d2_eq_zero m L1 I I' s hsI hsI' hI hI' hm hc hc')⟩
end Gen
section Gen2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
    {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (I : Submodule O ↥LA.T) (I' : Submodule O ↥LA'.T) (s : LL)
    (hsI : ∀ t ∈ I, ∀ y ∈ LA'.T, s * m (t : A.V) y ∈ L1.T)
    (hsI' : ∀ x ∈ LA.T, ∀ t ∈ I', s * m x (t : A'.V) ∈ L1.T)
    (hI : StableSub LA I) (hI' : StableSub LA' I')
    (hm : ∀ g x y, m (A.ρ g x) (A'.ρ g y) = ((cycLL PD LL g : LLˣ) : LL) * m x y)
    (hlc' : ∀ y, IsLocallyConstant fun g => actQ LA' I' hI' g y)
def cupH2Level : ↥(quotientCocycles LA' I' hI') →ₗ[O] ↥(quotientCocycles LA I hI) →ₗ[O]
    ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T)) :=
  LinearMap.mk₂ O
    (fun c' c => Submodule.Quotient.mk
      ⟨zq m L1 I I' s hsI hsI' hI' c.1 c'.1, cup_cocycle_mem_Z2 m L1 I I' s hsI hsI' hI hI' hm hlc' c.2 c'.2⟩)
    (fun a b c => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      apply Subtype.ext
      funext x
      simp [zq, map_add])
    (fun r a c => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      funext x
      simp [zq, map_smul])
    (fun c' a b => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      apply Subtype.ext
      funext x
      simp [zq, map_add])
    (fun r c' a => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      funext x
      simp [zq, map_smul])
end Gen2
section Gen3
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
end Gen3
end GlobalTheory.TateLevel


