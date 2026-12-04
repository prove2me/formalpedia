-- Prove2me | Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:36:28.754735+00:00
-- url     : https://prove2.me/theorems/373f315e-8e9d-5e9c-abab-8c1475271205
-- title:
--   Red Surjective
-- statement:
--   Definitions and structural lemmas for Red Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RedSurjective.lean

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
namespace GlobalTheory.Dieu
section Isogeny
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {G H : PDivGroup p k}
def IsIsog (f : G ⟶ H) : Prop :=
  ∃ (n : ℕ) (g : H ⟶ G), f ≫ g = (p : ℤ_[p]) ^ n • 𝟙 G ∧ g ≫ f = (p : ℤ_[p]) ^ n • 𝟙 H
def HasLogDeg (f : G ⟶ H) (e : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n, N ≤ n → Module.finrank k (G.A n ⧸ kerIdeal (f.app n)) = p ^ e
end Isogeny
structure IsDM {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {N : Type} [AddCommGroup N] [Module (WittVector p k) N]
    (F : N →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] N)
    (V : N →ₛₗ[((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k)] N) : Prop where
  free : Module.Free (WittVector p k) N
  finite : Module.Finite (WittVector p k) N
  F_V : ∀ x, F (V x) = p • x
  V_F : ∀ x, V (F x) = p • x
theorem p_eq_zero (p : ℕ) (k : Type) [Field k] [CharP k p] : (p : k) = 0 := CharP.cast_eq_zero k p
structure Base (p : ℕ) [Fact p.Prime] (P : ∀ (k : Type) [CommRing k], PDivGroup p k → Prop) : Type 1 where

  M : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), P k G →
    ModuleCat.{0} (WittVector p k)

  smap : ∀ {k k' : Type} [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p] [PerfectRing k' p]
    {σ : k →+* k'} {G' : PDivGroup p k'} {G : PDivGroup p k} (h' : P k' G') (h : P k G),
    SemiHom σ G' G → (M G h →+ M G' h')

  red : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G),
    M G h →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.RigExt
  free : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G),
    Module.Free (WittVector p k) (M G h)
  finite : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G),
    Module.Finite (WittVector p k) (M G h)
  red_surjective : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G),
    Function.Surjective (red G h)
  red_eq_zero : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G)
    (m : M G h), red G h m = 0 ↔ ∃ n, m = p • n
  smap_smul : ∀ {k k' : Type} [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p] [PerfectRing k' p]
    {σ : k →+* k'} {G' : PDivGroup p k'} {G : PDivGroup p k} (h' : P k' G') (h : P k G) (s : SemiHom σ G' G)
    (a : WittVector p k) (m : M G h), smap h' h s (a • m) = WittVector.map σ a • smap h' h s m
  smap_id : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G) (m : M G h),
    smap h h (SemiHom.ofHom (𝟙 G)) m = m
  smap_add : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] {G H : PDivGroup p k} (hG : P k G) (hH : P k H)
    (f g : G ⟶ H) (m : M H hH),
    smap hG hH (SemiHom.ofHom (f + g)) m = smap hG hH (SemiHom.ofHom f) m + smap hG hH (SemiHom.ofHom g) m
  smap_comp : ∀ {k k' k'' : Type} [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p]
    [PerfectRing k' p] [Field k''] [CharP k'' p] [PerfectRing k'' p] {σ : k →+* k'} {τ : k' →+* k''}
    {υ : k →+* k''} {G'' : PDivGroup p k''} {G' : PDivGroup p k'} {G : PDivGroup p k} (h'' : P k'' G'')
    (h' : P k' G') (h : P k G) (s : SemiHom σ G' G) (t : SemiHom τ G'' G') (u : SemiHom υ G'' G),
    (∀ n a, u.app n a = t.app n (s.app n a)) → ∀ m : M G h, smap h'' h u m = smap h'' h' t (smap h' h s m)
  red_smap : ∀ {k k' : Type} [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p] [PerfectRing k' p]
    {σ : k →+* k'} {G' : PDivGroup p k'} {G : PDivGroup p k} (h' : P k' G') (h : P k G) (s : SemiHom σ G' G)
    (m : M G h), red G' h' (smap h' h s m) = s.rig (red G h m)
namespace Base
variable {p : ℕ} [Fact p.Prime] {P Q : ∀ (k : Type) [CommRing k], PDivGroup p k → Prop} (B : Base p P)
  {k : Type} [Field k] [CharP k p] [PerfectRing k p]
def map {G H : PDivGroup p k} (hG : P k G) (hH : P k H) (f : G ⟶ H) :
    B.M H hH →ₗ[WittVector p k] B.M G hG where
  toFun := B.smap hG hH (SemiHom.ofHom f)
  map_add' := map_add _
  map_smul' a m := by rw [B.smap_smul, WittVector.map_id]
def F (G : PDivGroup p k) (h : P k G) :
    B.M G h →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] B.M G h where
  toFun := B.smap h h (absFrob (p_eq_zero p k) G)
  map_add' := map_add _
  map_smul' a m := by
    rw [B.smap_smul, WittVector.frobenius_eq_map_frobenius]
    congr 3
    exact RingHom.ext fun r => frobRing_apply _ r
def Katz : Prop :=
  ∃ e : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G) {d : ℕ}
      (c : Katz.Chart G d) {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} (hμ : Katz.IsLaw μ), c.IsLawOf μ →
      (B.M G h ≃ₗ[WittVector p k] Katz.Mod p hμ),
    ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G) {d : ℕ}
      (c : Katz.Chart G d) {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} (hμ : Katz.IsLaw μ) (hc : c.IsLawOf μ),
      KatzF.IsF p hμ (fun x => e G h c hμ hc (B.F G h ((e G h c hμ hc).symm x))) ∧
      ∀ (H : PDivGroup p k) (h' : P k H) {d' : ℕ} (c' : Katz.Chart H d')
        {ν : Fin d' → MvPowerSeries (Fin d' ⊕ Fin d') k} (hν : Katz.IsLaw ν) (hc' : c'.IsLawOf ν) (f : G ⟶ H)
        (φ : Fin d' → MvPowerSeries (Fin d) k), (∀ j, MvPowerSeries.constantCoeff (φ j) = 0) → c.IsMapOf c' f φ →
        KatzF.IsPull p hμ hν φ (fun x => e G h c hμ hc (B.map h h' f ((e H h' c' hν hc').symm x)))
def EtDual (C : Base p Q) : Prop :=
  ∃ e : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G) (hd : Q k G.dual),
      G.IsEt → (B.M G h ≃ₗ[WittVector p k] Module.Dual (WittVector p k) (C.M G.dual hd)),
    ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G) (hd : Q k G.dual)
      (hG : G.IsEt),
      (∀ x y, e G h hd hG (B.F G h x) (C.F G.dual hd y) = p * WittVector.frobenius (e G h hd hG x y)) ∧
      ∀ (H : PDivGroup p k) (h' : P k H) (hd' : Q k H.dual) (hH : H.IsEt) (f : G ⟶ H) x y,
        e G h hd hG (B.map h h' f x) y = e H h' hd' hH x (C.map hd' hd (dualHom G H f) y)
end Base
structure Theory (p : ℕ) [Fact p.Prime] : Type 1 where

  base : Base p fun _ _ _ => True
  katz : base.Katz
  etDual : base.EtDual base

  V : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k),
    base.M G trivial →ₛₗ[((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k)]
      base.M G trivial
  F_V : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (m : base.M G trivial),
    base.F G trivial (V G m) = p • m
  V_F : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (m : base.M G trivial),
    V G (base.F G trivial m) = p • m
namespace Theory
variable {p : ℕ} [Fact p.Prime] (T : Theory p) {k k' : Type} [Field k] [CharP k p] [PerfectRing k p]
  [Field k'] [CharP k' p] [PerfectRing k' p]
abbrev M (G : PDivGroup p k) : Type := T.base.M G trivial
abbrev map {G H : PDivGroup p k} (f : G ⟶ H) : T.M H →ₗ[WittVector p k] T.M G := T.base.map trivial trivial f
abbrev smap {σ : k →+* k'} {G' : PDivGroup p k'} {G : PDivGroup p k} (s : SemiHom σ G' G) : T.M G →+ T.M G' :=
  T.base.smap trivial trivial s
abbrev F (G : PDivGroup p k) :
    T.M G →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] T.M G := T.base.F G trivial
abbrev red (G : PDivGroup p k) :
    T.M G →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] G.RigExt := T.base.red G trivial
def IsLat {G : PDivGroup p k} (L : Submodule (WittVector p k) (T.M G)) : Prop :=
  (∃ n : ℕ, ∀ m, p ^ n • m ∈ L) ∧ (∀ m ∈ L, T.F G m ∈ L) ∧ ∀ m ∈ L, T.V G m ∈ L
def Duality : Prop :=
  ∃ e : ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k),
      T.M G ≃ₗ[WittVector p k] Module.Dual (WittVector p k) (T.M G.dual),
    ∀ {k : Type} [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k),
      (∀ x y, e G (T.F G x) (T.F G.dual y) = p * WittVector.frobenius (e G x y)) ∧
      ∀ (H : PDivGroup p k) (f : G ⟶ H) x y, e G (T.map f x) y = e H x (T.map (dualHom G H f) y)
end Theory
section Examples
example {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (G : PDivGroup p k) : IsIsog (𝟙 G) :=
  ⟨0, 𝟙 G, by simp, by simp⟩
example (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] :
    IsDM ((WittVector.frobenius : WittVector p k →+* WittVector p k).toSemilinearMap)
      ((p : ℕ) • ((WittVector.frobeniusEquiv p k).symm : WittVector p k →+* WittVector p k).toSemilinearMap) where
  free := inferInstance
  finite := inferInstance
  F_V x := by
    change WittVector.frobenius ((p : ℕ) • (WittVector.frobeniusEquiv p k).symm x) = p • x
    rw [nsmul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    congr 1
    exact (WittVector.frobeniusEquiv p k).apply_symm_apply x
  V_F x := by
    change (p : ℕ) • (WittVector.frobeniusEquiv p k).symm (WittVector.frobenius x) = p • x
    congr 1
    exact (WittVector.frobeniusEquiv p k).symm_apply_apply x
example : ((2 : ℕ) : ZMod 2) = 0 := p_eq_zero 2 (ZMod 2)
end Examples
end GlobalTheory.Dieu


