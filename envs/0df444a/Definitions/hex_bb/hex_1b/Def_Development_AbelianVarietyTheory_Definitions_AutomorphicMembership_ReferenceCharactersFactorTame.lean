-- Prove2me | Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:11:17.460353+00:00
-- url     : https://prove2.me/theorems/bb1b1e46-b0f5-5d6e-9eb2-7f4061de8aa2
-- title:
--   Reference Characters Factor Tame
-- statement:
--   Definitions and structural lemmas for Reference Characters Factor Tame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ReferenceCharactersFactorTame.lean

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_81.hex_5c.Thm_GlobalTheory_CharValCompare_isFr_frameAt
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_1e.hex_17.Thm_GlobalTheory_Mem_Chr_ordSub_detSub_lattice
import Theorems.hex_53.hex_71.Thm_GlobalTheory_Mem_Col2_KDq_anti
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_TopStep_liftFr_spec
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF OverP)
open Formalism.HermitianLatticesTheory (localization₂ gmap)
open GlobalTheory.CharValCompare (IsFr)
open GlobalTheory.TopStep (IsLiftFr)
open scoped TensorProduct
namespace GlobalTheory.Mem.Col2
section Frames
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
open Classical in

def latFr (P : HeightOneSpectrum (𝓞 E)) (N : Submodule (𝓞 E) (Sp E n)) : Sp E n ≃ₗ[E] Sp E n :=
  if localization₂ P.asIdeal N = stdAt E n P then 1 else frameAt P N
theorem isFr_latFr (P : HeightOneSpectrum (𝓞 E)) {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    IsFr P N (latFr P N) := by
  unfold latFr
  split_ifs with h
  · intro x
    rw [h]
    rfl
  · exact CharValCompare.isFr_frameAt (CharValCompare.exists_isFr P hN)
open Classical in

def ptFr (p : DecoF E n ST SG Q) (P : HeightOneSpectrum (𝓞 E)) : Sp E n ≃ₗ[E] Sp E n :=
  if h : P ∈ SG then p.deco.1.liftFr ⟨P, h⟩ else if h' : P ∈ Q then p.fr ⟨P, h'⟩ else latFr P p.deco.1.N
theorem isLiftFr_ptFr (p : DecoF E n ST SG Q) (w : SG) : IsLiftFr p.deco.1 w (ptFr p w.1) := by
  unfold ptFr
  rw [dif_pos w.2]
  exact TopStep.liftFr_spec p.deco.2 w
theorem ptFr_of_mem (p : DecoF E n ST SG Q) {P : HeightOneSpectrum (𝓞 E)} (h : P ∉ SG) (h' : P ∈ Q) :
    ptFr p P = p.fr ⟨P, h'⟩ := by
  unfold ptFr
  rw [dif_neg h, dif_pos h']
theorem isFr_ptFr (p : DecoF E n ST SG Q) (P : HeightOneSpectrum (𝓞 E)) : IsFr P p.deco.1.N (ptFr p P) := by
  by_cases h : P ∈ SG
  · exact (isLiftFr_ptFr p ⟨P, h⟩).1
  by_cases h' : P ∈ Q
  · rw [ptFr_of_mem p h h']
    exact p.2 ⟨P, h'⟩
  · unfold ptFr
    rw [dif_neg h, dif_neg h']
    exact isFr_latFr P p.deco.2.lat
def extTo (SQ : Finset (HeightOneSpectrum (𝓞 E))) (p : DecoF E n ST SG Q) : DecoF E n ST SG SQ :=
  ⟨(p.deco, fun P => ptFr p P.1), fun P => isFr_ptFr p P.1⟩
open Classical in

def detIdl (SB : Finset (HeightOneSpectrum (𝓞 E))) (N : Submodule (𝓞 E) (Sp E n))
    (fr : HeightOneSpectrum (𝓞 E) → Sp E n ≃ₗ[E] Sp E n) : Ideles E :=
  (∏ P ∈ SB, localIdele E P (atFin P (LinearEquiv.det (fr P)))) *
    ∏ᶠ w : HeightOneSpectrum (𝓞 E),
      if w ∈ SB ∨ conjPrime₂ w ∈ SB then 1 else localIdele E w (atFin w (unif w)) ^ (ordSub w (detSub N)).toNat
omit [StarRing E] in

theorem finite_ordSub {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    {w | ordSub w (detSub N) ≠ 0}.Finite :=
  (ordSub_detSub_lattice E n N hN.fg hN.span_eq_top).1
open Classical in

theorem finite_detIdl (SB : Finset (HeightOneSpectrum (𝓞 E))) {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) :
    Function.HasFiniteMulSupport fun w : HeightOneSpectrum (𝓞 E) =>
      if w ∈ SB ∨ conjPrime₂ w ∈ SB then 1 else localIdele E w (atFin w (unif w)) ^ (ordSub w (detSub N)).toNat := by
  refine (finite_ordSub hN).subset fun w hw h0 => hw ?_
  simp [h0]
open Classical in

theorem compAt_detIdl (SB : Finset (HeightOneSpectrum (𝓞 E))) {N : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (fr : HeightOneSpectrum (𝓞 E) → Sp E n ≃ₗ[E] Sp E n) (w : HeightOneSpectrum (𝓞 E)) :
    compAt w (detIdl SB N fr) =
      if w ∈ SB then algebraMap E _ ((LinearEquiv.det (fr w) : Eˣ) : E)
      else if conjPrime₂ w ∈ SB then 1 else algebraMap E _ ((unif w : Eˣ) : E) ^ (ordSub w (detSub N)).toNat := by
  unfold detIdl
  rw [map_mul, map_prod, MonoidHom.map_finprod _ (finite_detIdl SB hN), finprod_eq_single _ w]
  · by_cases h : w ∈ SB
    · rw [Finset.prod_eq_single_of_mem w h fun Q _ hQ => compAt_localIdele_ne hQ.symm _, compAt_localIdele_self,
        if_pos (Or.inl h), if_pos h, map_one, mul_one]
      rfl
    · rw [Finset.prod_eq_one fun Q hQ => compAt_localIdele_ne (ne_of_mem_of_not_mem hQ h).symm _, one_mul, if_neg h]
      by_cases h' : conjPrime₂ w ∈ SB
      · rw [if_pos (Or.inr h'), if_pos h', map_one]
      · rw [if_neg (not_or.2 ⟨h, h'⟩), if_neg h', map_pow, compAt_localIdele_self]
        rfl
  · intro v hv
    split_ifs
    · exact map_one _
    · rw [map_pow, compAt_localIdele_ne hv.symm, one_pow]
end Frames
section Val
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x y : K}
end Val
section Points
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def adAt (P : HeightOneSpectrum (𝓞 E)) : AfE F E →+* P.adicCompletion E :=
  (Formalism.UG.evalV E P).toRingHom.comp (afIso F E).toRingHom
variable {F}
def HasRes (P : HeightOneSpectrum (𝓞 E)) (z : P.adicCompletion E) (c : 𝓞 E ⧸ P.asIdeal) : Prop :=
  ∃ r : 𝓞 E, Ideal.Quotient.mk P.asIdeal r = c ∧ Valued.v (z - algebraMap E _ (algebraMap (𝓞 E) E r)) < 1
def pullV {n : ℕ} (g : GL (Fin n) (AfE F E)) (x : Sp E n) : Fin n → AfE F E :=
  ((g⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)).mulVec
    fun i => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i)
variable [StarRing E] (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
structure IsPtOf (g : GL (Fin n) (AfE F E)) (p : DecoF E n ST SG Q) : Prop where
  uni : g ∈ Formalism.L2.Herm.UstdAf hc n
  lat : Formalism.L2.Herm.Carries g (stdLat E n) p.deco.1.N
  f : ∀ (P : ST), ∀ x ∈ p.deco.1.N, ∀ i : Fin n, i.1 + 1 = n → HasRes P.1 (adAt F P.1 (pullV g x i)) (p.deco.1.f P x)
  be : ∀ (w : SG), ∀ x ∈ p.deco.1.N, ∀ i, HasRes w.1 (adAt F w.1 (pullV g x i)) (p.deco.1.be w x i)
  fr : ∀ (P : Q) (i j : Fin n), adAt F P.1 ((g : Matrix (Fin n) (Fin n) (AfE F E)) i j) =
    algebraMap E _ (p.fr P (Pi.single j 1) i)
def IsDetLift (g : GL (Fin n) (AfE F E)) (a : Ideles E) : Prop :=
  h90 hc.sig (finAf F E a) = Matrix.GeneralLinearGroup.det g
variable {hc}
def ratAd (F : Type) [Field F] [NumberField F] [Algebra F E] (γ : UF E n) : GL (Fin n) (AfE F E) :=
  Formalism.UG.bc (Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (ufGL E n γ)
end Points
section Conj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
variable (hc : Formalism.BasicNotions.CMData F E)
end Conj
section Kernel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SG SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
structure LevOk : Prop where
  cover : ∀ k v, OverP H (H.g k) v → v ∈ SG ∨ conjPrime₂ v ∈ SG
  split : ∀ P ∈ uSG SG SQ, conjPrime₂ P ∉ uSG SG SQ
variable {H SG SQ}
end Kernel
section Det
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 H.E))}
def ptIdl (p : DecoF H.E n ST SG Q) : Ideles H.E := detIdl (uSG SG SQ) p.deco.1.N (ptFr p)
def detPt (p : DecoF H.E n ST SG Q) : DtQ H SQ := QuotientGroup.mk (ptIdl H SQ p)
def xiDet (ξ : HChar H.E) (p : DecoF H.E n ST SG Q) : ℂˣ := tildeQ H SQ ξ (detPt H SQ p)
variable {H} {e : Fin R.m → R.Psi → ℚ} (C : HFrame H e)
def rhoAt (ξ : HChar H.E) (i : ℕ) (p : DecoF H.E n ST SG Q) : ℂˣ :=
  (muTilQ H SQ C.mu0 (i + 1) (detPt H SQ p))⁻¹ * (xiDet H SQ ξ p)⁻¹ *
    tildeQ H SQ C.chiPsi (detPt H SQ p) ^ (-((R.N (i + 1) / 2 : ℕ) : ℤ))
def rhoAt' (ξ : HChar H.E) (i : ℕ) (p : DecoF H.E n ST SG Q) : ℂˣ :=
  muTilQ H SQ C.mu0 (i + 1) (detPt H SQ p) * xiDet H SQ ξ p *
    tildeQ H SQ C.chiPsi (detPt H SQ p) ^ ((R.N i / 2 : ℕ) : ℤ)
variable (H) in

def toDtQ {SQ : Finset (HeightOneSpectrum (𝓞 H.E))} (h : Q ⊆ SQ) : DtQ H SQ →* DtQ H Q :=
  QuotientGroup.map (KDq H SQ) (KDq H Q) (MonoidHom.id _) (KDq_anti H h)
end Det
section OverBase
example (B : Base) (X : PreX B.toPre) (I : ColIn B X) (a : I.ι) (u : B.Word) (i : ℕ)
    (p : ChPt (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u i) : ℂˣ := rhoAt I.SQ I.C (I.xi a) i p
example {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (f : Sp E 1 ≃ₗ[E] Sp E 1) :
    compAt P (detIdl {P} (stdLat E 1) fun _ => f) = algebraMap E _ ((LinearEquiv.det f : Eˣ) : E) := by
  rw [compAt_detIdl _ stdLat_lattice, if_pos (Finset.mem_singleton_self P)]
end OverBase
end GlobalTheory.Mem.Col2


