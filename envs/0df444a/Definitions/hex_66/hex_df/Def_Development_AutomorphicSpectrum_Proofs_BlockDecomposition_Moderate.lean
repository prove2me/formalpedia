-- Prove2me | Definitions.hex_66.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Moderate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Moderate
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:37:00.309049+00:00
-- url     : https://prove2.me/theorems/66df1de1-33d6-57e5-ba26-4980ef053d08
-- title:
--   Moderate
-- statement:
--   Definitions and structural lemmas for Moderate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Moderate.lean

import Mathlib
import Definitions.hex_cd.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralsAgreeOf
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_99.hex_68.Thm_GlobalTheory_Mem_PosDirichlet_const
import Theorems.hex_aa.hex_b2.Thm_GlobalTheory_OddRank_const
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_29.hex_55.Thm_GlobalTheory_Orb_IsRegSS_reindex
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.SquareComm GlobalTheory.CompanionTheory.AgreeO
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.AgreeO.Sys
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Spc Model Rep Base Geo Chars RealMaps FinMaps pure PolMatch IsMatched Decay OneConst Coinv IsConst)
open GlobalTheory.WeilM (SB schA)
variable {D : D7}
def polSpan {n d : ℕ} {Y : Spc D.host.F D.host.E n} {Z : Spc D.host.F D.host.E d} (Mo : Model D.sp.cm.sig Y Z)
    (Bs : Base D.host.F D.host.E) : Submodule ℂ ((Fin n × Fin d → AF D.host.F) → ℂ) :=
  Submodule.span ℂ {Φ | ∃ f φ, (∀ v, φ v ∈ SB _) ∧ (∀ᶠ v in Filter.cofinite, φ v = Mo.vac v) ∧
    f ∈ Mo.Pol Bs.ψ Bs.emb ∧ Φ = pure f φ}
structure PairSit (ε : Bool) {M X : HSp D} (θ : InfFam D) (A : Fr M) (B : Fr X) {d : ℕ} (e : Fin X.rank ≃ Fin d)
    (Bs : Base D.host.F D.host.E) {Y : Spc D.host.F D.host.E M.rank} {Z : Spc D.host.F D.host.E d}
    (Mo : Model D.sp.cm.sig Y Z) (om : Rep D.sp.cm.sig Y Z) (c : D.host.E) (hY : Y.J = c • M.gram) (hZ : Z.J = skewJ X e)
    (χ₁ χ₂ : (AE D)ˣ →* Circle) (ω : WRep M X) : Prop where

  fam : IsInfFam θ

  base : Bs.IsGood D.sp.cm.sig

  good : Mo.IsGood Bs.ψ

  weilD : Mo.IsWeil Bs.ψ χ₁ χ₂ om

  weil : IsWeil Bs.ψ ε M X χ₁ χ₂ ω

  dict : IsDict (ε := ε) e Bs.ψ ω Mo om c hY hZ

  herm : ∃ r s, Y.IsHerm D.sp.cm.sig Bs r s

  skew : ∃ r s, Z.IsSkew D.sp.cm.sig Bs r s

  cart : ∀ w, ∃ τ, (∀ x, (Bs.emb w).1 x = conj (tauE D τ x)) ∧ Y.θ w = (if ε then (1 : ℂ) else -1) • A.cart τ ∧
    Z.θ w = (reindex e e (B.cart τ)).map conj
structure Sit {W W₁ X : HSp D} (θ : InfFam D) (A : Fr W) (A₁ : Fr W₁) (B : Fr X) (α β : (AE D)ˣ →* Circle)
    (e : Fin X.rank ≃ Fin (W.rank + W₁.rank)) (ν : Measure (GA D W)) (𝓕 : Set (GA D W)) (ν₁ : Measure (GA D W₁))
    (𝓕₁ : Set (GA D W₁)) (ωA : WRep W X) (ωB : WRep W₁ X) (Bs : Base D.host.F D.host.E)
    (Γ : Geo D.sp.cm.sig W.rank W₁.rank) (Xc : Chars D.host.F D.host.E) (om : Rep D.sp.cm.sig Γ.V Γ.W)
    (om' : Rep D.sp.cm.sig Γ.V' Γ.W) (R : RealMaps D.host.F W.rank W₁.rank) (Rf : FinMaps D.host.F W.rank W₁.rank) : Prop where

  fam : IsInfFam θ

  tri : IsTriple W W₁ X α β

  hν : IsHaarFD W ν 𝓕

  hν₁ : IsHaarFD W₁ ν₁ 𝓕₁

  weilA : IsWeil Bs.ψ true W X β (β / α) ωA

  weilB : IsWeil Bs.ψ false W₁ X α (α / β) ωB

  read : IsReading Bs.ψ A A₁ B α β e ν 𝓕 ν₁ 𝓕₁ Bs Γ Xc

  dictA : IsDict (ε := true) e Bs.ψ ωA Γ.M om 1 read.JW read.JX

  dictB : IsDict (ε := false) e Bs.ψ ωB Γ.M' om' (-1) read.JW₁ read.JX

  matched : IsMatched Bs Γ Xc om om' R Rf

  decay : Decay Bs Γ om om'

  const : OneConst Bs Γ Xc om om' R Rf

  coinv : Coinv Bs Γ Xc om om' Rf
def ThetaLin : Prop :=
  ∀ (D : D7) (ε : Bool) (M X : HSp D) (θ : InfFam D) (A : Fr M) (B : Fr X) (d : ℕ) (e : Fin X.rank ≃ Fin d)
    (Bs : Base D.host.F D.host.E) (Y : Spc D.host.F D.host.E M.rank) (Z : Spc D.host.F D.host.E d)
    (Mo : Model D.sp.cm.sig Y Z) (om : Rep D.sp.cm.sig Y Z) (c : D.host.E) (hY : Y.J = c • M.gram) (hZ : Z.J = skewJ X e)
    (χ₁ χ₂ : (AE D)ˣ →* Circle) (ω : WRep M X), PairSit ε θ A B e Bs Mo om c hY hZ χ₁ χ₂ ω →
    polSpan Mo Bs ≤ schA D.host.F (Fin M.rank × Fin d) ∧
    (∀ Φ₁ ∈ schA D.host.F (Fin M.rank × Fin d), ∀ Φ₂ ∈ schA D.host.F (Fin M.rank × Fin d),
      thetaOf (ε := ε) e Mo Bs.ψ (Φ₁ + Φ₂) = thetaOf (ε := ε) e Mo Bs.ψ Φ₁ + thetaOf (ε := ε) e Mo Bs.ψ Φ₂) ∧
    ∀ (s : ℂ), ∀ Φ ∈ schA D.host.F (Fin M.rank × Fin d),
      thetaOf (ε := ε) e Mo Bs.ψ (s • Φ) = s • thetaOf (ε := ε) e Mo Bs.ψ Φ
def AlgOf : Prop :=
  ∀ (D : D7) (ε : Bool) (M X : HSp D) (θ : InfFam D) (A : Fr M) (B : Fr X) (d : ℕ) (e : Fin X.rank ≃ Fin d)
    (Bs : Base D.host.F D.host.E) (Y : Spc D.host.F D.host.E M.rank) (Z : Spc D.host.F D.host.E d)
    (Mo : Model D.sp.cm.sig Y Z) (om : Rep D.sp.cm.sig Y Z) (c : D.host.E) (hY : Y.J = c • M.gram) (hZ : Z.J = skewJ X e)
    (χ₁ χ₂ : (AE D)ˣ →* Circle) (ω : WRep M X), PairSit ε θ A B e Bs Mo om c hY hZ χ₁ χ₂ ω →
    ∀ Φ ∈ polSpan Mo Bs, thetaOf (ε := ε) e Mo Bs.ψ Φ ∈ algF Bs.ψ θ ε A B
def AlgTo : Prop :=
  ∀ (D : D7) (ε : Bool) (M X : HSp D) (θ : InfFam D) (A : Fr M) (B : Fr X) (d : ℕ) (e : Fin X.rank ≃ Fin d)
    (Bs : Base D.host.F D.host.E) (Y : Spc D.host.F D.host.E M.rank) (Z : Spc D.host.F D.host.E d)
    (Mo : Model D.sp.cm.sig Y Z) (om : Rep D.sp.cm.sig Y Z) (c : D.host.E) (hY : Y.J = c • M.gram) (hZ : Z.J = skewJ X e)
    (χ₁ χ₂ : (AE D)ˣ →* Circle) (ω : WRep M X), PairSit ε θ A B e Bs Mo om c hY hZ χ₁ χ₂ ω →
    ∀ f ∈ algF Bs.ψ θ ε A B, ∃ Φ ∈ polSpan Mo Bs, thetaOf (ε := ε) e Mo Bs.ψ Φ = f
def Maps : Prop :=
  ∀ (D : D7) (W W₁ X : HSp D) (θ : InfFam D) (A : Fr W) (A₁ : Fr W₁) (B : Fr X) (α β : (AE D)ˣ →* Circle)
    (e : Fin X.rank ≃ Fin (W.rank + W₁.rank)) (ν : Measure (GA D W)) (𝓕 : Set (GA D W)) (ν₁ : Measure (GA D W₁))
    (𝓕₁ : Set (GA D W₁)) (ωA : WRep W X) (ωB : WRep W₁ X) (Bs : Base D.host.F D.host.E)
    (Γ : Geo D.sp.cm.sig W.rank W₁.rank) (Xc : Chars D.host.F D.host.E) (om : Rep D.sp.cm.sig Γ.V Γ.W)
    (om' : Rep D.sp.cm.sig Γ.V' Γ.W) (R : RealMaps D.host.F W.rank W₁.rank) (Rf : FinMaps D.host.F W.rank W₁.rank),
    Sit θ A A₁ B α β e ν 𝓕 ν₁ 𝓕₁ ωA ωB Bs Γ Xc om om' R Rf →
    ∃ (Pi : ModuleCat.{0} ℂ) (rf : GA D X → Module.End ℂ Pi)
      (rl : D.what₂.Tau → Matrix (Fin X.rank) (Fin X.rank) ℂ → Module.End ℂ Pi)
      (p : (WO W X → ℂ) →ₗ[ℂ] Pi) (p' : (WO W₁ X → ℂ) →ₗ[ℂ] Pi),
      IsMatch Bs.ψ θ A A₁ B α β ωA ωB Pi rf rl p p' ∧
      ∀ Φ ∈ polSpan Γ.M Bs, ∀ Φ' ∈ polSpan Γ.M' Bs,
        p (thetaOf (ε := true) e Γ.M Bs.ψ Φ) = p' (thetaOf (ε := false) e Γ.M' Bs.ψ Φ') → PolMatch Bs Γ Xc R Rf Φ Φ'
def Closure : Prop :=
  ∀ (D : D7) (W W₁ X : HSp D) (θ : InfFam D) (A : Fr W) (A₁ : Fr W₁) (B : Fr X) (α β : (AE D)ˣ →* Circle)
    (e : Fin X.rank ≃ Fin (W.rank + W₁.rank)) (ν : Measure (GA D W)) (𝓕 : Set (GA D W)) (ν₁ : Measure (GA D W₁))
    (𝓕₁ : Set (GA D W₁)) (ωA : WRep W X) (ωB : WRep W₁ X) (Bs : Base D.host.F D.host.E)
    (Γ : Geo D.sp.cm.sig W.rank W₁.rank) (Xc : Chars D.host.F D.host.E) (om : Rep D.sp.cm.sig Γ.V Γ.W)
    (om' : Rep D.sp.cm.sig Γ.V' Γ.W) (R : RealMaps D.host.F W.rank W₁.rank) (Rf : FinMaps D.host.F W.rank W₁.rank),
    Sit θ A A₁ B α β e ν 𝓕 ν₁ 𝓕₁ ωA ωB Bs Γ Xc om om' R Rf →
    ∀ Φ ∈ polSpan Γ.M' Bs, ∃ Φ₀ ∈ polSpan Γ.M' Bs ⊓ Γ.M'.So Bs.ψ Bs.τ₁,
      thetaOf (ε := false) e Γ.M' Bs.ψ Φ - thetaOf (ε := false) e Γ.M' Bs.ψ Φ₀ ∈ finRel ωB (algF Bs.ψ θ false A₁ B)
def Moderate : Prop :=
  ∀ (D : D7) (W W₁ X : HSp D) (θ : InfFam D) (A : Fr W) (A₁ : Fr W₁) (B : Fr X) (α β : (AE D)ˣ →* Circle)
    (e : Fin X.rank ≃ Fin (W.rank + W₁.rank)) (ν : Measure (GA D W)) (𝓕 : Set (GA D W)) (ν₁ : Measure (GA D W₁))
    (𝓕₁ : Set (GA D W₁)) (ωA : WRep W X) (ωB : WRep W₁ X) (Bs : Base D.host.F D.host.E)
    (Γ : Geo D.sp.cm.sig W.rank W₁.rank) (Xc : Chars D.host.F D.host.E) (om : Rep D.sp.cm.sig Γ.V Γ.W)
    (om' : Rep D.sp.cm.sig Γ.V' Γ.W) (R : RealMaps D.host.F W.rank W₁.rank) (Rf : FinMaps D.host.F W.rank W₁.rank),
    Sit θ A A₁ B α β e ν 𝓕 ν₁ 𝓕₁ ωA ωB Bs Γ Xc om om' R Rf →
    ∀ Φ ∈ polSpan Γ.M' Bs ⊓ Γ.M'.So Bs.ψ Bs.τ₁, ModInt θ ωB ν₁ 𝓕₁ (thetaOf (ε := false) e Γ.M' Bs.ψ Φ)
def ConstEq : Prop :=
  ∀ (D : D7) (W W₁ X : HSp D) (θ : InfFam D) (A : Fr W) (A₁ : Fr W₁) (B : Fr X) (α β : (AE D)ˣ →* Circle)
    (e : Fin X.rank ≃ Fin (W.rank + W₁.rank)) (ν : Measure (GA D W)) (𝓕 : Set (GA D W)) (ν₁ : Measure (GA D W₁))
    (𝓕₁ : Set (GA D W₁)) (ωA : WRep W X) (ωB : WRep W₁ X) (Bs : Base D.host.F D.host.E)
    (Γ : Geo D.sp.cm.sig W.rank W₁.rank) (Xc : Chars D.host.F D.host.E) (om : Rep D.sp.cm.sig Γ.V Γ.W)
    (om' : Rep D.sp.cm.sig Γ.V' Γ.W) (R : RealMaps D.host.F W.rank W₁.rank) (Rf : FinMaps D.host.F W.rank W₁.rank),
    Sit θ A A₁ B α β e ν 𝓕 ν₁ 𝓕₁ ωA ωB Bs Γ Xc om om' R Rf →
    ∀ c : ℂ, IsConst Bs Γ Xc om om' R Rf c → ∀ Φ ∈ polSpan Γ.M Bs, ∀ Φ' ∈ polSpan Γ.M' Bs ⊓ Γ.M'.So Bs.ψ Bs.τ₁,
      PolMatch Bs Γ Xc R Rf Φ Φ' →
      thetaInt ωA ν 𝓕 (thetaOf (ε := true) e Γ.M Bs.ψ Φ) = c • thetaInt ωB ν₁ 𝓕₁ (thetaOf (ε := false) e Γ.M' Bs.ψ Φ')
end GlobalTheory.CompanionTheory.AgreeO.Sys
end


