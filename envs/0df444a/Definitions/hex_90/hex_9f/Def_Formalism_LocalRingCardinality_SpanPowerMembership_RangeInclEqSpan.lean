-- Prove2me | Definitions.hex_90.hex_9f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_RangeInclEqSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:09:47.391087+00:00
-- url     : https://prove2.me/theorems/909f293d-5ada-504a-8071-b0f22defcd8f
-- title:
--   Range Incl Eq Span
-- statement:
--   Definitions and structural lemmas for Range Incl Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/RangeInclEqSpan.lean

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_ef.hex_83.Def_Formalism_LocalRingCardinality_SpanPowerMembership_BasisOfBasisF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
def scalAct {Γ : Type} [Group Γ] (K V : Type) [Field K] [AddCommGroup V] [Module K V] (ψ : Γ →* Kˣ) :
    Γ →* (V ≃ₗ[K] V) := (DistribMulAction.toModuleAut K V).comp ψ
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
set_option synthInstance.maxHeartbeats 400000 in

structure NzIn (C : TwCore R H what₂ LL0 N) : Type 1 where
  eA : ∀ i, Bool → MonoidAlgebra (FractionRing (C.O i)) (G0g N)
  eL : G0g N → LL0
  eA_def : ∀ i b (g : G0g N), (eA i b).coeff g =
    IsFractionRing.map (A := C.O0 i) (B := C.O i) (K := FractionRing (C.O0 i))
      (L := FractionRing (C.O i)) (C.O_inj i) ((if b then C.emb0 i else C.emb0b i) (eL g))
  eA_idem : ∀ i b, eA i b * eA i b = eA i b
  eA_central : ∀ i b x, eA i b * x = x * eA i b
  Psi : ∀ i, G0g N →* (FractionRing (C.O i))ˣ
  hPsi : ∀ i b (V : Type) [AddCommGroup V] [Module (FractionRing (C.O i)) V],
    MonoidAlgebra.lift (FractionRing (C.O i)) (Module.End (FractionRing (C.O i)) V) (G0g N)
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (scalAct _ V (Psi i))) (eA i b) = 1
  ix : ℕ → Type
  [ixF : ∀ j, Fintype (ix j)]
  [ixD : ∀ j, DecidableEq (ix j)]
  ix_out : ∀ j, Nonempty (ix j) → 1 ≤ j ∧ j ≤ R.m
  ixM : ℕ → Type
  [ixMF : ∀ j, Fintype (ixM j)]
  [ixMD : ∀ j, DecidableEq (ixM j)]
  rM : ∀ j, ix j → ixM j
attribute [instance] NzIn.ixF NzIn.ixD NzIn.ixMF NzIn.ixMD
namespace TwCore
variable (C : TwCore R H what₂ LL0 N) (I : NzIn C)
def SigN : Type := {p : Fin (R.m + 1) × Bool // 1 ≤ p.1.1 ∧ Nonempty (I.ix p.1.1)}
instance : Finite (SigN C I) := inferInstanceAs (Finite {p : Fin (R.m + 1) × Bool // _})
open Classical in
set_option synthInstance.maxHeartbeats 400000 in

abbrev toTwN [hL : IsEmpty N.Loc] : NTw R H what₂ LL0 N where
  cc := C.cc
  cc_cm := C.cc_cm
  Tw := C.Tw
  l := C.l
  lPrime := C.lPrime
  O0 := C.O0
  crO0 := C.crO0
  twistBaseCoefficientRing_isDomain := C.twistBaseCoefficientRing_isDomain
  twistBaseCoefficientRing_isDVR := C.twistBaseCoefficientRing_isDVR
  algO0 := C.algO0
  twistBaseCoefficientRing_finite_padic := C.twistBaseCoefficientRing_finite_padic
  twistBaseCoefficientRing_residueField_finite := C.twistBaseCoefficientRing_residueField_finite
  topO0 := C.topO0
  twistBaseCoefficientRing_topologicalRing := C.twistBaseCoefficientRing_topologicalRing
  twistBaseCoefficientRing_isAdic := C.twistBaseCoefficientRing_isAdic
  emb0 := C.emb0
  emb0b := C.emb0b
  restX_coefficientEmbedding_conj := C.restX_coefficientEmbedding_conj
  O := C.O
  crO := C.crO
  domO := C.domO
  dvrO := C.dvrO
  algO := C.algO
  O_inj := C.O_inj
  O_l := C.O_l
  topO := C.topO
  trO := C.trO
  O_adic := C.O_adic
  resO_ac := C.resO_ac
  O_complete := C.O_complete
  Ok := C.Ok
  crOk := C.crOk
  domOk := C.domOk
  dvrOk := C.dvrOk
  algOk := C.algOk
  Ok_inj := C.Ok_inj
  Ok_fin := C.Ok_fin
  zk := C.zk
  zk_prim := C.zk_prim
  Ok_gen := C.Ok_gen
  pD := C.pD
  pD_eq := C.pD_eq
  delta := C.delta
  delta_open := C.delta_open
  delta_anti := C.delta_anti
  delta_ram := C.delta_ram
  delta_15 := C.delta_15
  delta_tame := C.delta_tame
  RCG := C.RCG
  grpRCG := C.grpRCG
  finRCG := C.finRCG
  RCG_l := C.RCG_l
  art := C.art
  art_surj := C.art_surj
  art_cont := C.art_cont
  art_anti := C.art_anti
  art_unr := C.art_unr
  art_univ := C.art_univ
  res := C.res
  res_art := C.res_art
  chi1 i _ b := C.chi i b
  twistCharacterFamily_continuous i _ b := C.chi_cont i b
  twistCharacterFamily_unramified i _ b v _ _ hv A hA σ hσ := by rw [chi_apply, C.delta_unr i v hv A hA σ hσ]; simp
  twistCharacterFamily_at_auxiliaryPlaces i _ b _ _ _ _ σ _ := C.chi_apply i b σ
  twistCharacterFamily_tame i _ b k v hv _ A hA σ hσ := by
    rw [chi_apply, C.delta_unr i v (C.g_not_pD i k v hv) A hA σ hσ]; simp
  Sig _ := SigN C I
  finSig _ := Fintype.ofFinite _
  jS _ s := s.1.1.1
  jS_range _ s := ⟨s.2.1, Nat.lt_succ_iff.mp s.1.1.2⟩
  side _ s := s.1.2
  rhoS _ _ := 1
  rhoS_cont _ _ := continuous_const
  hEig _ _ _ _ := 1
  S0 i := (placesOver_finite H.E (C.l i) (C.lPrime i).out.ne_zero).toFinset ∪
    (placesOver_finite H.E (H.g 0) (H.g_prime 0).ne_zero).toFinset ∪
    (placesOver_finite H.E (H.g 1) (H.g_prime 1).ne_zero).toFinset ∪ C.pD i
  twistExcludedPlaces_contains_residueChar i v hv := by simp [hv]
  placesOver_subset_exceptional i k v hv := by fin_cases k <;> simp_all
  primes_subset_exceptional i := Finset.subset_union_right
  B i j _ := I.ix j → C.O i
  Theta _ _ _ := ⊤
  ThetaPsi _ _ _ _ _ _ := ⊤
  ThetaPsi_one _ _ _ _ := (Submodule.baseChange_top _).symm
  hk _ _ _ _ _ := 1
  hk_zero _ _ _ _ := rfl
  abelian₂ _ := Empty
  jL _ s := s.elim
  sideL _ s := s.elim
  s2 _ s := s.elim
  jL_range _ s := s.elim
  lamG _ s := s.elim
  lamG_cont _ s := s.elim
  lamG_unr _ s := s.elim
  lamG_pD _ s := s.elim
  lamG_anti _ s := s.elim
  Xv _ s := s.elim
  Xv_def _ s := s.elim
  qs _ s := s.elim
  qs_sq _ s := s.elim
  qs_conj _ s := s.elim
  th _ _ s := s.elim
  twOf a := hL.elim a
  twSide a := hL.elim a
  twOf_l a := hL.elim a
  twist₂ a := hL.elim a
  twO_emb a := hL.elim a
  psiL a := hL.elim a
  psiL_ord a := hL.elim a
  psiL_open a := hL.elim a
  psiL_anti a := hL.elim a
  psiL_ram a := hL.elim a
  psiL_l a := hL.elim a
  chi_tw a := hL.elim a
variable [hL : IsEmpty N.Loc]
def incl (A K : Type) [CommRing A] [CommRing K] [Algebra A K] (ι : Type) : (ι → A) →ₗ[A] (ι → K) :=
  (Algebra.linearMap A K).compLeft ι
theorem mem_range_incl {A K : Type} [CommRing A] [CommRing K] [Algebra A K] {ι : Type} (f : ι → K) :
    f ∈ LinearMap.range (incl A K ι) ↔ ∀ y, f y ∈ (algebraMap A K).range := by
  constructor
  · rintro ⟨g, rfl⟩ y
    exact ⟨g y, rfl⟩
  · intro h
    choose g hg using h
    exact ⟨g, funext hg⟩
theorem single_mem_incl {A K : Type} [CommRing A] [CommRing K] [Algebra A K] {ι : Type} [DecidableEq ι] (a : ι) :
    (Pi.single a 1 : ι → K) ∈ LinearMap.range (incl A K ι) :=
  ⟨Pi.single a 1, funext fun y => by
    show algebraMap A K ((Pi.single a 1 : ι → A) y) = _
    by_cases h : y = a
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]⟩
theorem span_incl_top (A K : Type) [CommRing A] [Field K] [Algebra A K] (ι : Type) [Fintype ι] [DecidableEq ι] :
    Submodule.span K (LinearMap.range (incl A K ι) : Set (ι → K)) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, rfl⟩
  rw [Pi.basisFun_apply]
  exact single_mem_incl a
instance (i k) : Algebra.IsIntegral (C.O i) (C.Ok i k) :=
  haveI := C.Ok_fin i k
  inferInstance
set_option synthInstance.maxHeartbeats 400000 in

abbrev toExpN : NExp R H what₂ LL0 N (C.toTwN I) where
  Fm (i : C.Tw) j _ := I.ix j → FractionRing (C.O i)
  actG (i : C.Tw) j _ := scalAct _ _ (I.Psi i)
  U := ⊥
  psiU _ _ := 1
  eAlg := I.eA
  eLL0 := I.eL
  eAlg_def := I.eA_def
  eAlg_idem := I.eA_idem
  eAlg_central := I.eA_central
  Bsup (i : C.Tw) j _ := LinearMap.range (incl (C.O i) (FractionRing (C.O i)) (I.ix j))
  Dat _ j _ := I.ix j
  th (i : C.Tw) j _ (d : I.ix j) := (Pi.single d 1 : I.ix j → FractionRing (C.O i))
  lev _ _ _ _ := ∅
  thPsi (i : C.Tw) j _ k _ _ (d : I.ix j) := {(1 : C.Ok i k) ⊗ₜ[C.O i] (Pi.single d 1 : I.ix j → FractionRing (C.O i))}
  thPsi_one _ _ _ _ _ := rfl
  thU (i : C.Tw) j _ _ _ (d : I.ix j) := (Pi.single d 1 : I.ix j → FractionRing (C.O i)) ⊗ₜ[C.O i] 1
  twPsi (i : C.Tw) j _ k _ := TensorProduct.mk (C.O i) (C.Ok i k) (I.ix j → FractionRing (C.O i)) 1
  twPsi_one _ _ _ _ _ := rfl
  twDel (i : C.Tw) j _ _ _ := (TensorProduct.mk (C.O i) (I.ix j → FractionRing (C.O i)) _).flip 1
  delU _ _ _ := 1
  delU_unr := by intros; rfl
  delU_l := by intros; rfl
  delU_anti _ _ _ _ _ _ := by simp
  delU_open _ _ _ := by simp [MonoidHom.ker_one]
  delU_res := by intros; rfl
  delU_conj _ _ _ _ _ _ _ _ := ⟨1, fun _ => by simp⟩
  MtV (i : C.Tw) j _ k _ _ := I.ixM j → FractionRing (C.Ok i k)
  MtLat (i : C.Tw) j _ k _ _ := LinearMap.range (incl (C.Ok i k) (FractionRing (C.Ok i k)) (I.ixM j))
  MtLat_fg (i : C.Tw) j _ k _ _ := by
    rw [LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  MtLat_span (i : C.Tw) j _ k _ _ := span_incl_top _ _ _
  thP (i : C.Tw) j _ k _ _ := (NZ.vecE (C.O i) (C.Ok i k) (I.ix j) (C.Ok_inj i k)).toLinearMap ∘ₗ
    LinearMap.funLeft (C.Ok i k) (FractionRing (C.Ok i k)) (I.rM j)
  hkF _ _ _ _ _ := 1
  embB (i : C.Tw) j _ := incl (C.O i) (FractionRing (C.O i)) (I.ix j)
  embB_inj (i : C.Tw) j _ (x y : I.ix j → C.O i) h := funext fun a => IsFractionRing.injective (C.O i) (FractionRing (C.O i)) (congrFun h a)
  eH _ _ _ := 1
  eH_idem _ _ _ := mul_one _
open Classical in
set_option synthInstance.maxHeartbeats 400000 in

def toThN : NTh R H what₂ LL0 N (C.toTwN I) (C.toExpN I) where
  iC := C.iC
  iC_int := C.iC_int
  aL (i : C.Tw) := if ∃ k, C.l i = H.g k then 1 else 0
  aL_g (i : C.Tw) k h := if_pos ⟨k, h⟩
  aL_off (i : C.Tw) h := if_neg fun ⟨k, hk⟩ => h k hk
  Pt _ j := I.ix j
  ev (i : C.Tw) j _ :=
    { toFun := fun (f : I.ix j → FractionRing (C.O i)) y => C.iC i (f y)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun (f g : I.ix j → FractionRing (C.O i)) => funext fun _ => map_add _ _ _ }
  ev_smul (i : C.Tw) j _ a (f : I.ix j → FractionRing (C.O i)) y := map_mul (C.iC i) a (f y)
  ev_inj (i : C.Tw) j _ (f g : I.ix j → FractionRing (C.O i)) h := funext fun y => (C.iC i).injective (congrFun h y)
  Lt _ j := I.ix j → 𝓞 H.E
  Let _ _ := Empty
  Harm _ _ := Set.univ
  Ctr _ _ := Empty
  ctrC _ _ κ := κ.elim
  Harm_def _ _ _ := ⟨fun _ κ => κ.elim, fun _ => trivial⟩
  thV (i : C.Tw) j (φ : (I.ix j → 𝓞 H.E) → FractionRing (C.O i)) (P : MvPolynomial Empty (C.O i)) (y : I.ix j) :=
    C.iC i (φ (Pi.single y 1)) *
    C.iC i (algebraMap (C.O i) (FractionRing (C.O i)) (MvPolynomial.constantCoeff P))
  thV_add (i : C.Tw) j (φ φ' : (I.ix j → 𝓞 H.E) → FractionRing (C.O i)) P y := by
    show C.iC i (φ _ + φ' _) * _ = _
    rw [map_add, add_mul]
  thV_smul (i : C.Tw) j a (φ : (I.ix j → 𝓞 H.E) → FractionRing (C.O i)) P y := by
    show C.iC i (a * φ _) * _ = _
    rw [map_mul, mul_assoc]
  thV_addP (i : C.Tw) j φ (P P' : MvPolynomial Empty (C.O i)) y := by
    show _ * C.iC i (algebraMap _ _ (MvPolynomial.constantCoeff (P + P'))) = _
    rw [map_add, map_add, map_add, mul_add]
  thV_smulP (i : C.Tw) j (c : C.O i) φ (P : MvPolynomial Empty (C.O i)) y := by
    show _ * C.iC i (algebraMap _ _ (MvPolynomial.constantCoeff (c • P))) = _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C, map_mul, map_mul]
    ring
  datPhi (i : C.Tw) j _ (d : I.ix j) (z : I.ix j → 𝓞 H.E) := if z = Pi.single d 1 then (1 : FractionRing (C.O i)) else 0
  datP _ _ _ _ := 1
  recDet _ _ _ := 1
  Kq _ _ _ := PUnit
  actK _ _ _ _ y := y
  actK_one _ _ _ _ := rfl
  actK_mul _ _ _ _ _ _ := rfl
  recDetq _ _ _ _ := 1
  recDetq_mem _ _ _ _ := one_mem _
  recDet_act := by intros; rfl
  recDetq_act := by intros; rfl
  hkIdx _ _ _ _ := Unit
  hkMove _ _ _ _ _ y := y
  hkU _ _ _ _ _ _ _ := 1
  hk_ev (i : C.Tw) j b k P _ _ _ _ (f : I.ix j → FractionRing (C.O i)) y := by
    rw [Finset.univ_unique, Finset.sum_singleton, one_mul]
    rfl
  MaximalUnramifiedExtension _ := ⊤
  FmUr _ _ _ := ⊤
  FmUr_smul := by intros; trivial
  FmUr_span _ _ _ := eq_top_iff.mpr fun x _ => Submodule.subset_span trivial
  Bsup_def (i : C.Tw) j _ := by
    have e : {f : I.ix j → FractionRing (C.O i) | f ∈ (⊤ : AddSubgroup _) ∧ ∀ y, ‖C.iC i (f y)‖ ≤ 1} =
        (LinearMap.range (incl (C.O i) (FractionRing (C.O i)) (I.ix j)) : Set _) := by
      ext f
      simp only [Set.mem_setOf_eq, AddSubgroup.mem_top, true_and, SetLike.mem_coe, mem_range_incl, C.iC_int]
    exact (Submodule.span_eq _).symm.trans (congrArg _ e.symm)
end TwCore
end Formalism.BasicNotions.Examples₂


