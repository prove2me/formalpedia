-- Prove2me | Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:46:20.711295+00:00
-- url     : https://prove2.me/theorems/2c2c332a-f6a0-5622-92ea-8c0a7ca347ac
-- title:
--   Example Newtypes Idempotent Zero
-- statement:
--   Definitions and structural lemmas for Example Newtypes Idempotent Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleNewtypesIdempotentZero.lean

import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_7c.hex_a7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitsPowSurjective
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
import Theorems.hex_fe.hex_f0.Thm_P2M_Formalism_BasicNotions_Examples__teichIota_inj_2f136bef1054
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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


set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] Classical.propDecidable
def jetToy (R : Ranks) (H : Host R) : ThetaJet R H where
  Sit := Empty
  loc := fun i => i.elim
  l_inert := fun i => i.elim
  jOf := fun i => i.elim
  j_mem := fun i => i.elim
  N0_eq := fun i => i.elim
  N1_eq_exponentN1 := fun i => i.elim
  Sit1 := Empty
  loc1 := fun i => i.elim
  l_inert1 := fun i => i.elim
  j1Of := fun i => i.elim
  firstJetIndex_mem_range := fun i => i.elim
  firstJet_lowerRank_eq := fun i => i.elim
  firstJet_upperRank_eq := fun i => i.elim
section Series
variable (r g : ℕ)
def lab0 : (ZMod g)[X] := (X + C 1) ^ r
theorem labelPolynomial_monic_degree [Fact g.Prime] (hr : r ≠ 0) :
    (lab0 r g).Monic ∧ (lab0 r g).natDegree = r ∧ (lab0 r g).coeff 0 ≠ 0 := by
  refine ⟨(monic_X_add_C 1).pow r, ?_, ?_⟩
  · rw [lab0, (monic_X_add_C 1).natDegree_pow, natDegree_X_add_C, mul_one]
  · rw [coeff_zero_eq_eval_zero]; simp [lab0]
def trivialSeriesIdempotent (f : (ZMod g)[X]) : MonoidAlgebra ℂ (GL (Fin r) (ZMod g)) :=
  if f = lab0 r g then 1 else 0
theorem exists_sum_trivialSeriesIdempotent_eq_one [Fact g.Prime] (hr : r ≠ 0) : ∃ S : Finset (ZMod g)[X],
    (∀ f, f ∈ S ↔ f.Monic ∧ f.natDegree = r ∧ f.coeff 0 ≠ 0) ∧ ∑ f ∈ S, trivialSeriesIdempotent r g f = 1 := by
  have : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  have hfin : {f : (ZMod g)[X] | f.Monic ∧ f.natDegree = r ∧ f.coeff 0 ≠ 0}.Finite := by
    apply (Set.finite_range (fun a : Fin r → ZMod g => Formalism.CyclotomicNorms.monicOf a)).subset
    rintro f ⟨hm, hd, -⟩
    exact ⟨fun i => f.coeff i, Formalism.CyclotomicNorms.Sqf.monicOf_coeffs f hm hd⟩
  refine ⟨hfin.toFinset, fun f => by simp, ?_⟩
  unfold trivialSeriesIdempotent
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  simpa using labelPolynomial_monic_degree r g hr
end Series
section Types
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R) (h : NHyp H what₂)
theorem r_ne_zero (R : Ranks) : R.r ≠ 0 := by
  have := R.two_le_m
  unfold Ranks.r
  omega
structure THyp {R : Ranks} (H : Host R) : Prop where
  cond : ∀ k, H.g k % (H.QS * H.q * H.d) = 1
  bb : Disjoint (Formalism.CyclotomicNorms.BB R.r (H.g 0)) (Formalism.CyclotomicNorms.BB R.r (H.g 1))
  jac : ∀ k, H.g k ≠ 2 ∧ jacobiSym (-(H.d : ℤ)) (H.g k) = 1
def TameHyp {R : Ranks} (H : Host R) : Prop :=
  ∀ k, ∀ w ∈ placesOver H.E (H.g k), ∃ γ : Formalism.ConjugateSelfDual.G H.E AlgC,
    TameGenAt (ReciprocityTheory.Gal.placeOf AlgC w) γ
theorem discr_prime {R : Ranks} (H : Host R) (p : ℕ) (hp : p.Prime) (h : (p : ℤ) ∣ discr H.E) :
    p ∣ H.QS * H.q * H.d :=
  H.der.discr_primes.1 p hp h
theorem galK_comm {R : Ranks} (H : Host R) (σ τ : H.E ≃ₐ[H.K] H.E) : σ * τ = τ * σ := by
  have h : σ.restrictScalars ℚ * τ.restrictScalars ℚ = τ.restrictScalars ℚ * σ.restrictScalars ℚ := by
    apply (H.gal).injective
    rw [map_mul, map_mul, mul_comm]
  ext x
  exact AlgEquiv.congr_fun h x
set_option synthInstance.maxHeartbeats 400000 in

def toyNtypes (ht : THyp H) (htm : TameHyp H)
    (teichC : ∀ k, Fb (H.g k) (H.g_prime k) →* ℂ)
    (teichC_inj : ∀ k, ∀ x y : Fb (H.g k) (H.g_prime k), x ≠ 0 → y ≠ 0 →
      teichC k x = teichC k y → x = y)
    (iota : ∀ k (w : what₂.places.Pl), Fb (H.g k) (H.g_prime k) →*
      Fb (what₂.places.resChar w) (what₂.places.resChar_prime w))
    (iota_inj : ∀ k w, ∀ x y : Fb (H.g k) (H.g_prime k), x ≠ 0 → y ≠ 0 →
      (orderOf x).Coprime (what₂.places.resChar w) → (orderOf y).Coprime (what₂.places.resChar w) →
      iota k w x = iota k w y → x = y) :
    NTypes (nautToy H what₂ h) where
  Mray := H.E
  Mray_gal := IsGalois.tower_top_of_isGalois ℚ H.K H.E
  Mray_ab := galK_comm H
  Mray_unr := discr_prime H
  g_Mray := h.hg
  g_cond := ht.cond
  BB_disj := ht.bb
  bc := fun _ => {(R.r, 1)}
  bc_pos := fun _ p hp => by
    rw [Multiset.mem_singleton.mp hp]; exact ⟨Nat.pos_of_ne_zero (r_ne_zero R), one_pos⟩
  bc_sum := fun _ => by simp
  rbar := fun _ _ => 1
  rbar_open := fun _ _ => by simp
  tg := fun k v => (htm k _ ((nautToy H what₂ h).plGw_over k v)).choose
  tg_mem := fun k v => (htm k _ ((nautToy H what₂ h).plGw_over k v)).choose_spec.1
  tg_gen := fun k v => (htm k _ ((nautToy H what₂ h).plGw_over k v)).choose_spec
  inertiaCharpoly_type := fun k v L hL => by
    have : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    have h0 : Multiset.card (L : Multiset ℂˣ) = 0 := hL.symm.trans natDegree_one
    show (X - 1 : ℂ[X]) ^ Multiset.card (L : Multiset ℂˣ) =
      ((Formalism.CyclotomicNorms.rootsBar (1 : (ZMod (H.g k))[X])).map fun x => X - C (teichC k x)).prod
    rw [h0]
    simp [Formalism.CyclotomicNorms.rootsBar]
  chiT_tg := fun i => i.elim
  heckeLoc_gamma_places := fun i => i.elim
  iota := fun k _ w => iota k w
  iota_inj := fun k _ w => iota_inj k w
  teichC := teichC
  teichC_inj := teichC_inj
  eSer := fun k f => trivialSeriesIdempotent R.r (H.g k) f
  eSer_idem := fun k f => by unfold trivialSeriesIdempotent; split_ifs <;> simp
  eSer_central := fun k f a => by unfold trivialSeriesIdempotent; split_ifs <;> simp
  eSer_orth := fun k f f' hff => by
    unfold trivialSeriesIdempotent
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hff
    all_goals simp
  eSer_zero := fun k f hf => by
    have : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    unfold trivialSeriesIdempotent
    rw [if_neg]
    rintro rfl
    exact hf (labelPolynomial_monic_degree R.r (H.g k) (r_ne_zero R))
  eSer_sum := fun k => by
    have : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    exact exists_sum_trivialSeriesIdempotent_eq_one R.r (H.g k) (r_ne_zero R)
  cenAmb := fun μ => (Representation.trivial ℂ _ _).asAlgebraHom.comp (Subalgebra.val _)
  cenMt := fun μ j => (Representation.trivial ℂ _ _).asAlgebraHom.comp (Subalgebra.val _)
  Par := Empty
  labPar := fun _ σ => σ.elim
  labPar_monic := fun _ σ => σ.elim
  locPar := fun σ => σ.elim
  locPar_dim := fun σ => σ.elim
  labPar_def := fun _ σ => σ.elim
  MtPar := fun _ _ σ => σ.elim
  AmbPar := fun _ σ => σ.elim
def ntypesT (ht : THyp H) (htm : TameHyp H) : NTypes (nautToy H what₂ h) :=
  toyNtypes H what₂ h ht htm
    (fun k => @teichToC (H.g k) ⟨H.g_prime k⟩)
    (fun k _ _ _ _ e => @teichToC_injective (H.g k) ⟨H.g_prime k⟩ _ _ e)
    (fun k w => @teichIota (H.g k) (what₂.places.resChar w) ⟨H.g_prime k⟩ ⟨what₂.places.resChar_prime w⟩)
    (fun k w => @teichIota_inj (H.g k) (what₂.places.resChar w) ⟨H.g_prime k⟩
      ⟨what₂.places.resChar_prime w⟩)
end Types
section Theta
variable {R : Ranks} (H : Host R) {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  (LL0 : IntermediateField ℚ what₂.LL) (h : NHyp H what₂)
set_option synthInstance.maxHeartbeats 400000 in

def nthToy : NTh R H what₂ LL0 (ndToy H what₂ h) (ntwToy H LL0 h) (nexpToy H LL0 h) where
  iC := fun i => i.elim
  iC_int := fun i => i.elim
  aL := fun i => i.elim
  aL_g := fun i => i.elim
  aL_off := fun i => i.elim
  Pt := fun i => i.elim
  ev := fun i => i.elim
  ev_smul := fun i => i.elim
  ev_inj := fun i => i.elim
  Lt := fun i => i.elim
  acgLt := fun i => i.elim
  modLt := fun i => i.elim
  freeLt := fun i => i.elim
  finLt := fun i => i.elim
  Let := fun i => i.elim
  finLet := fun i => i.elim
  Harm := fun i => i.elim
  thV := fun i => i.elim
  datPhi := fun i => i.elim
  datP := fun i => i.elim
  recDet := fun i => i.elim
  Ctr := fun i => i.elim
  ctrC := fun i => i.elim
  Harm_def := fun i => i.elim
  thV_add := fun i => i.elim
  thV_smul := fun i => i.elim
  thV_addP := fun i => i.elim
  thV_smulP := fun i => i.elim
  actK_one := fun i => i.elim
  actK_mul := fun i => i.elim
  recDet_act := fun i => i.elim
  recDetq_act := fun i => i.elim
  hkIdx := fun i => i.elim
  finHk := fun i => i.elim
  hkMove := fun i => i.elim
  hkU := fun i => i.elim
  hk_ev := fun i => i.elim
  MaximalUnramifiedExtension := fun i => i.elim
  FmUr := fun i => i.elim
  FmUr_smul := fun i => i.elim
  FmUr_span := fun i => i.elim
  Bsup_def := fun i => i.elim
  Kq := fun i => i.elim
  grpKq := fun i => i.elim
  actK := fun i => i.elim
  recDetq := fun i => i.elim
  recDetq_mem := fun i => i.elim
end Theta
end Formalism.BasicNotions.Examples₂


