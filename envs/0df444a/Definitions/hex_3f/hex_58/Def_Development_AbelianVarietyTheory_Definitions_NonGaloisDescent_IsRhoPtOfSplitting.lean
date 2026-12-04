-- Prove2me | Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:00:42.427993+00:00
-- url     : https://prove2.me/theorems/3f584f44-8321-5885-b3dc-9cb126ec66a0
-- title:
--   Is Rho Pt Of Splitting
-- statement:
--   Definitions and structural lemmas for Is Rho Pt Of Splitting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsRhoPtOfSplitting.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_76.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistedTriples
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Definitions.hex_bd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceCoefficientRing
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cb.hex_06.Thm_GlobalTheory_BlockJumps_cycZ_eq_chi
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_BlockJumps_diagRep_apply
import Theorems.hex_0e.hex_1a.Thm_GlobalTheory_BlockJumps_jumps_of_split
import Theorems.hex_df.hex_5b.Thm_GlobalTheory_BlockJumps_multV_diagRep
import Theorems.hex_06.hex_78.Thm_GlobalTheory_BlockJumps_multV_twist
import Theorems.hex_a9.hex_33.Thm_GlobalTheory_BlockJumps_split_map
import Theorems.hex_a4.hex_07.Thm_GlobalTheory_ComplementCompare_isCompl_sub_iff
import Theorems.hex_a5.hex_c6.Thm_GlobalTheory_ComplementCompare_second_of_first
import Theorems.hex_79.hex_5e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_count_blockJumps
import Theorems.hex_3c.hex_b5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockRepresentationsSemisimple_blockRep_apply
import Theorems.hex_bc.hex_3c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RepresentationOverSumChar_isRhoAt_iff
import Theorems.hex_ea.hex_38.Thm_GlobalTheory_SmallJumpExample_isField_bdR
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
namespace GlobalTheory.PtCore
section Enl
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
  (L' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).LL.1 ≤ L'.1)
def inc : Br.LL D.nbr i w hw →+* ↥L'.1 := (IntermediateField.inclusion h).toRingHom
def locE {k : ℕ} (M : Formalism.MainNotions.N.GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) :
    Br.G D.nbr i w hw →* Matrix (Fin k) (Fin k) ↥L'.1 :=
  mapM (inc D i w hw L' h) (Br.loc D.nbr i w hw M)
def chiE (χ : Formalism.MainNotions.N.GE D.nd →* (D.nd.O i)ˣ) : Br.G D.nbr i w hw →* (↥L'.1)ˣ :=
  (Units.map (inc D i w hw L' h).toMonoidHom).comp (Br.locChi D.nbr i w hw χ)
example {k : ℕ} (M : Formalism.MainNotions.N.GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) :
    locE D i w hw (D.nbr i w hw).LL le_rfl M = Br.loc D.nbr i w hw M := rfl
end Enl
variable (D : D7)
def BlockE (i : D.nd.Loc) (r : D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (L' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).LL.1 ≤ L'.1)
    (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥L'.1),
    (∀ a : ℤ, multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' h (rTwO D.nd i r π))) τ a =
      multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' h (WpO D.nd i ρ π))) τ a +
        (if 0 ≤ a ∧ a < D.R.t then 1 else 0)) ∧
    ∀ c ∈ Finset.Icc 1 D.R.t, ∀ a : ℤ,
      multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' h (chiRatO D.nd i c))) τ a =
        if a = (c : ℤ) - 1 then 1 else 0
def ChiOneE (i : D.nd.Loc) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (L' : FinExt (D.nd.l i)) (h : (D.nbr i w hw).LL.1 ≤ L'.1),
    IsCrys (Br.PD D.loc D.nbr i w hw) (Formalism.WeaklyAdmissibleFiltrations.charRep (chiE D i w hw L' h (D.nd.chi i 1))⁻¹)
def RhoFrob (i : D.nd.Loc) (π : D.nd.X i) (ρ : Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i)) : Prop :=
  Continuous (fun g => ((ρ g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i))) ∧
  IsSSRep (mapRep (algebraMap (D.nd.O i) (Kf D.nd i)) ρ) ∧
  ∀ w, SplitOut D.nd i w → ∀ (B : ValuationSubring D.nd.Om) (σ : Formalism.MainNotions.N.GE D.nd),
    IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) σ →
    ((ρ σ : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).charpoly *
      ∏ c ∈ Finset.Icc 1 D.R.t, (Polynomial.X - Polynomial.C ((D.nd.chi i c σ : (D.nd.O i)ˣ) : D.nd.O i)) =
      heckePol D.nd i π w
def EpsAll (i : D.nd.Loc) : Prop :=
  ∀ w ∈ placesOver D.host.E (D.nd.l i), ∀ z : ℤ_[D.nd.l i], ∃ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 w),
    ((cycZ (F := D.host.E) (Ω := D.nd.Om) (D.nd.l i) g : ℤ_[D.nd.l i]ˣ) : ℤ_[D.nd.l i]) =
      1 + (D.nd.l i : ℤ_[D.nd.l i]) ^ D.nd.s0 i * z
def psiG (C : NChoice D) (w : D.what₂.places.Pl) : Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok (C.twI w) (C.k' w))ˣ :=
  (C.psi' w).comp (D.ntw.art (C.twI w) (C.Q w))
def TameCyc (C : NChoice D) : Prop :=
  ∀ i : D.nd.Loc, ∀ v ∈ D.nd.Q i, ∀ σ ∈ Ine (F := D.host.E) (D.nd.plOm.1 v),
    ∃ m : ℤ, psiG D C (D.nd.w i) σ = (psiG D C (D.nd.w i) (D.nd.gam0 i v)) ^ m
def AttachedIn (a : D.nd.Loc) (π : D.nd.X a) (j : D.ntw.Tw) (s : D.ntw.Sig j) : Prop :=
  ∃ h : D.ntw.twOf a = j, GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.Attached D a π (cast (congrArg D.ntw.Sig h.symm) s)
def SelCore (C : NChoice D) (ρ : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) : Prop :=
  ∀ i : D.nd.Loc, ∀ π ∈ D.nd.Zgood i, ∃ s : D.ntw.Sig (C.twI (D.nd.w i)),
    BlochKatoReduction.Gen.goodS (BlochKatoReduction.bk0 D) (C.twI (D.nd.w i)) s ∧ D.ntw.side _ s = C.sd (D.nd.w i) ∧
    (BlochKatoReduction.Gen.sLen (BlochKatoReduction.bk0 D) (C.twI (D.nd.w i)) s (C.k' (D.nd.w i)) (C.Q (D.nd.w i)) (psiG D C (D.nd.w i)) ≠ ⊤ →
      Br.sFin D.loc D.nbr i (ρ i) π) ∧
    ENNReal.ofReal (Br.sPi D.loc D.nbr i (ρ i) π : ℝ) ≤
      BlochKatoReduction.Gen.sLen (BlochKatoReduction.bk0 D) (C.twI (D.nd.w i)) s (C.k' (D.nd.w i)) (C.Q (D.nd.w i)) (psiG D C (D.nd.w i)) ∧
    AttachedIn D i π (C.twI (D.nd.w i)) s
def TriplesGood : Prop :=
  ∀ (a : D.nd.Loc) (σ : D.what₂.FT) (Sg : List (Part D.naut.CG)), GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.GoodRowOf D (D.nd.j a) σ →
    HasParamW D.nd D.naut a σ Sg →
      ∃ s, GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.IsTriple D a s Sg ∧ BlochKatoReduction.Gen.goodS (BlochKatoReduction.bk0 D) (D.ntw.twOf a) s
def GoodPtRow : Prop :=
  ∀ (a : D.nd.Loc), ∀ π ∈ D.nd.Zgood a, ∃ (σ : D.what₂.FT) (Sg : List (Part D.naut.CG)),
    GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.GoodRowOf D (D.nd.j a) σ ∧ HasParamW D.nd D.naut a σ Sg ∧ HasParamX D.nd D.naut a π Sg
def ResAbsIrr : Prop :=
  ∀ (a : D.nd.Loc), ∀ π ∈ D.nd.Zgood a, ∀ ρ : Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O a),
    GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.IsRhoPt D a π ρ → AbsIrrSub (redRep D.nd a ρ) ⊤
def SameTwistAt (a : D.nd.Loc) (j : D.ntw.Tw) (k : ℕ) (ψ : Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok j k)ˣ) : Prop :=
  ∃ h : D.ntw.twOf a = j, GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.SameChar (D.ntw.twist₂ a) (BlochKatoReduction.Gen.phiK D.ntw (D.ntw.twOf a) k)
    (D.ntw.psiL a) (cast (congrArg (fun j => Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok j k)ˣ) h.symm) ψ)
def SameTwist (C : NChoice D) : Prop :=
  ∀ a : D.nd.Loc, SameTwistAt D a (C.twI (D.nd.w a)) (C.k' (D.nd.w a)) (psiG D C (D.nd.w a))
section Splitting
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.BlockJumps
theorem RhoFrob.of_splitting (i : D.nd.Loc) (π : D.nd.X i)
    (r : Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)) (ρ : Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))
    (hr : IsHeckeGalois D.nd i π r) (h : BlockRepresentationsSemisimple.IsComplement D.nd i r ρ) : RhoFrob D i π ρ := by
  refine ⟨h.cont, ?_, (RepresentationOverSumChar.isRhoAt_iff D.nd i π ρ).1
    (GlobalTheory.ComplementCompare.second_of_first D.nd i π r ρ hr h).1⟩
  intro W hW
  let P : Subrepresentation (BlockRepresentationsSemisimple.blockRep ρ (D.nd.chi i) D.R.t) :=
    ⟨W.prod ⊥, fun g v hv => by
      rw [BlockRepresentationsSemisimple.blockRep_apply]
      refine ⟨hW g _ hv.1, ?_⟩
      have h2 : v.2 = 0 := hv.2
      change _ = 0
      funext c
      simp [h2]⟩
  obtain ⟨Q, hQ⟩ := h.ss.exists_isCompl P
  have hQ' := (GlobalTheory.ComplementCompare.isCompl_sub_iff P Q).1 hQ
  refine ⟨Q.toSubmodule.comap (LinearMap.inl _ _ _), fun g v hv => ?_, ?_, ?_⟩
  · have := Q.apply_mem_toSubmodule g hv
    rw [BlockRepresentationsSemisimple.blockRep_apply] at this
    change (_, (0 : Fin D.R.t → _)) ∈ Q.toSubmodule
    convert this using 2
    · rfl
    · funext c
      simp
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    have := (Submodule.disjoint_def.1 hQ'.disjoint) (x, 0) ⟨hx, rfl⟩ hx'
    exact congrArg Prod.fst this
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : ((x, 0) : _ × (Fin D.R.t → FractionRing (D.nd.O i))) ∈ P.toSubmodule ⊔ Q.toSubmodule := by
      rw [hQ'.sup_eq_top]; trivial
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hx
    have hp2 : p.2 = 0 := hp.2
    have hq2 : q.2 = 0 := by
      have := congrArg Prod.snd hpq
      simpa [hp2] using this
    refine Submodule.mem_sup.2 ⟨p.1, hp.1, q.1, ?_, congrArg Prod.fst hpq⟩
    change (q.1, (0 : Fin D.R.t → _)) ∈ Q.toSubmodule
    rw [← hq2]
    exact hq
section Periods
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
theorem multV_cycPow_line [Algebra.IsSeparable Qp K] [FiniteDimensional Qp LL] (hF : IsField BdR)
    (hs : ∃ s ∈ PD.Fil (-1), PD.ι PD.t * s = 1) (σ : Representation LL G (Fin 1 → LL)) (e : ℕ)
    (h : ∀ g u, σ g u 0 = ((algebraMap Qp LL (PD.χ g : Qp))⁻¹) ^ e * u 0) (τ : K →ₐ[Qp] LL) (a : ℤ) :
    multV PD σ τ a = if a = e then 1 else 0 := by
  let χ : G →* LLˣ := ((Units.map (algebraMap Qp LL).toMonoidHom).comp PD.χ)⁻¹ ^ e
  have hχ : ∀ g, ((χ g : LLˣ) : LL) = ((algebraMap Qp LL (PD.χ g : Qp))⁻¹) ^ e := fun g => by
    simp [χ]
  have : σ = diagRep fun _ : Fin 1 => χ := by
    ext1 g
    refine LinearMap.ext fun u => funext fun c => ?_
    rw [Subsingleton.elim c 0, h, diagRep_apply, hχ]
  rw [this, multV_diagRep PD hF, Fin.sum_univ_one]
  exact multV_twist PD hs (Formalism.WeaklyAdmissibleFiltrations.charRep χ) e (fun g x => by rw [← hχ]; rfl) τ a
end Periods
set_option maxHeartbeats 1600000 in

theorem BlockE.of_splitting (i : D.nd.Loc) (r : D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
    (hc : BlockRepresentationsSemisimple.IsComplement D.nd i (r π) (ρ π)) : BlockE D i r ρ π := by
  obtain ⟨e, he⟩ : BlockJumpCount.IsBlockSum D.nd i r ρ π := by
    obtain ⟨e, he⟩ := hc.rho
    exact ⟨e, fun g u => he g u⟩
  intro w hw L' h τ
  haveI : IsAlgClosed D.nd.Om := IsAlgClosure.isAlgClosed D.host.E
  haveI := L'.2
  let s : Br.G D.nbr i w hw → Formalism.MainNotions.N.GE D.nd := fun g => decS D.nd w (Br.iota D.nbr i w hw g)
  let f := (inc D i w hw L' h).comp (Br.toLLK (D.nbr i w hw))
  have hf : ∀ c, f (toK D.nd i c) = inc D i w hw L' h ((D.nbr i w hw).toLL c) := fun c =>
    congrArg (inc D i w hw L' h) (Br.toLLK_alg (D.nbr i w hw) c)
  have hχ : ∀ (c : ℕ), c < D.R.t → ∀ g, (chiU D.nd i 1)⁻¹ g * chiU D.nd i (c + 1) g =
      (epsU D.nd i g)⁻¹ ^ c := fun c hc g => by
    have h := D.nd.chi_def i (c + 1) (by omega) hc
    change (D.nd.chi i 1)⁻¹ g * D.nd.chi i (c + 1) g = _
    rw [h, MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_cancel_left, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, MonoidHom.zpow_apply, zpow_neg, zpow_natCast, inv_pow]
    rfl
  obtain ⟨e', he'⟩ := split_map f (fun g => mapM (toK D.nd i) (rTwO D.nd i r π) (s g))
    (fun g => mapM (toK D.nd i) (WpO D.nd i ρ π) (s g))
    (fun g c => toK D.nd i (((epsU D.nd i (s g))⁻¹ ^ (c : ℕ) : (D.nd.O i)ˣ) : D.nd.O i)) e (fun g u => by
      have h1 : ∀ {k : ℕ} (M : Formalism.MainNotions.N.GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) v,
          (mapM (toK D.nd i) (twistM M (chiU D.nd i 1)⁻¹) (s g)).mulVec v =
            toK D.nd i (((chiU D.nd i 1)⁻¹ (s g) : (D.nd.O i)ˣ) : D.nd.O i) •
              (mapM (toK D.nd i) M (s g)).mulVec v := fun M v => by
        rw [← Matrix.smul_mulVec]
        congr 1
        ext a b
        exact map_mul (toK D.nd i) _ _
      rw [rTwO, WpO, h1, h1, map_smul, he]
      refine Prod.ext rfl (funext fun c => ?_)
      simp only [← hχ _ c.2, Units.val_mul, map_mul, mul_assoc]
      rfl)
  have hε : ∀ g, inc D i w hw L' h ((D.nbr i w hw).toLL ((epsU D.nd i (s g) : (D.nd.O i)ˣ) : D.nd.O i)) =
      algebraMap ℚ_[D.nd.l i] ↥L'.1 ((Br.PD D.loc D.nbr i w hw).χ g : ℚ_[D.nd.l i]) := by
    intro g
    have h0 : (D.nbr i w hw).toLL ((epsU D.nd i (s g) : (D.nd.O i)ˣ) : D.nd.O i) =
        algebraMap ℚ_[D.nd.l i] (Br.LL D.nbr i w hw) ((Br.PD D.loc D.nbr i w hw).χ g : ℚ_[D.nd.l i]) := by
      rw [Br.PD, (D.loc _).PD_χ, ← cycZ_eq_chi (D.nbr i w hw) (D.loc _) g]
      exact congrArg Subtype.val ((D.nbr i w hw).eO_alg _)
    rw [h0]
    exact (IntermediateField.inclusion h).commutes _
  have hM : ∀ {k : ℕ} (M : Formalism.MainNotions.N.GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) g v,
      matRep (locE D i w hw L' h M) g v = ((mapM (toK D.nd i) M (s g)).map f).mulVec v := fun M g v => by
    rw [show (mapM (toK D.nd i) M (s g)).map f = locE D i w hw L' h M g from
      Matrix.ext fun a b => hf _]
    rfl
  have hs : ∃ x ∈ (Br.PD D.loc D.nbr i w hw).Fil (-1),
      (Br.PD D.loc D.nbr i w hw).ι (Br.PD D.loc D.nbr i w hw).t * x = 1 := by
    obtain ⟨x, hx, hx1⟩ := GlobalTheory.ThetaTie.exists_inverse_fontaineElement_mem_fil_neg_one (D.locT (D.nd.l i))
    refine ⟨x, ?_, by rw [Br.PD, (D.loc _).PD_ι, (D.loc _).period_datum_t_eq, hx1]⟩
    exact ((D.locT _).fil _ _ _).2 (((D.locT _).fil _ _ _).1 hx)
  have hF := GlobalTheory.SmallJumpExample.isField_bdR D (D.nd.l i)
  refine ⟨fun a => ?_, fun c hc a => ?_⟩
  · obtain ⟨J, h1, h2⟩ := jumps_of_split (Br.PD D.loc D.nbr i w hw) hF hs
      (matRep (locE D i w hw L' h (rTwO D.nd i r π))) (matRep (locE D i w hw L' h (WpO D.nd i ρ π))) e'
      (fun g u => by
        rw [hM, hM, he']
        refine Prod.ext rfl (funext fun c => ?_)
        refine congrArg (· * (e' u).2 c) ?_
        rw [hf, Units.val_pow_eq_pow_val, map_pow, map_pow, map_units_inv, map_inv₀, hε]) τ
    rw [h1.2, h2.2, Multiset.count_add, BlockJumpCount.count_blockJumps]
    push_cast
    rfl
  · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have := (Finset.mem_Icc.1 hc).1; omega⟩
    have hc' : c < D.R.t := (Finset.mem_Icc.1 hc).2
    rw [multV_cycPow_line (Br.PD D.loc D.nbr i w hw) hF hs _ c (fun g u => by
      rw [hM]
      have h1 : ((mapM (toK D.nd i) (chiRatO D.nd i (c + 1)) (s g)).map f) 0 0 =
          f (toK D.nd i (((epsU D.nd i (s g))⁻¹ ^ c : (D.nd.O i)ˣ) : D.nd.O i)) := by
        rw [← hχ c hc', mul_comm]
        change f (toK D.nd i (_ * (1 : Matrix (Fin 1) (Fin 1) (D.nd.O i)) 0 0)) = _
        rw [Matrix.one_apply_eq, mul_one]
        rfl
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, h1, hf, Units.val_pow_eq_pow_val, map_pow, map_pow,
        map_units_inv, map_inv₀, hε]) τ a]
    push_cast
    rw [add_sub_cancel_right]
end Splitting
structure PtFam (r : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) : Prop where

  good : ∀ i, GoodR D.nd i (r i)

  cont : ∀ i π, Continuous
    (fun g => ((ρ i π g : GL (Fin D.R.r) (D.nd.O i)) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)))

  compl : ∀ i, ∀ π ∈ D.nd.Z i, GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.IsComplement D.nd i (r i π) (ρ i π)
namespace PtFam
variable {D} {r : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))}
  {ρ : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i))}
theorem block (h : PtFam D r ρ) : ∀ i, ∀ π ∈ D.nd.Z i, BlockE D i (r i) (ρ i) π :=
  fun i π hπ => BlockE.of_splitting D i _ _ π (h.compl i π hπ)
example (h : PtFam D r ρ) (ht : 0 < D.R.t) (i : D.nd.Loc) (π : D.nd.X i) (hπ : π ∈ D.nd.Z i)
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (L' : FinExt (D.nd.l i)) (hL : (D.nbr i w hw).LL.1 ≤ L'.1) (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] ↥L'.1) :
    multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' hL (rTwO D.nd i (r i) π))) τ 0 =
      multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' hL (WpO D.nd i (ρ i) π))) τ 0 + 1 ∧
    multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' hL (rTwO D.nd i (r i) π))) τ (-1) =
      multV (Br.PD D.loc D.nbr i w hw) (matRep (locE D i w hw L' hL (WpO D.nd i (ρ i) π))) τ (-1) := by
  have h0 := (h.block i π hπ w hw L' hL τ).1
  refine ⟨?_, ?_⟩
  · rw [h0 0, if_pos ⟨le_rfl, by exact_mod_cast ht⟩]
  · rw [h0 (-1), if_neg (by omega), add_zero]
end PtFam
end GlobalTheory.PtCore
end


