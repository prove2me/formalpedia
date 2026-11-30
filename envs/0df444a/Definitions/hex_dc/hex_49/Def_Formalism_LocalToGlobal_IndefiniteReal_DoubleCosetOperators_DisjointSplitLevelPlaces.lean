-- Prove2me | Definitions.hex_dc.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_DisjointSplitLevelPlaces
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_DisjointSplitLevelPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:21:00.356281+00:00
-- url     : https://prove2.me/theorems/dc49d7e9-8b20-578f-a4d8-03ee44190bbe
-- title:
--   Disjoint Split Level Places
-- statement:
--   Definitions and structural lemmas for Disjoint Split Level Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_48.hex_b0.Thm_Formalism_L2_DIV_isConjPl_conjPl
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum Formalism.IndefR.Lev
open scoped TensorProduct ComplexOrder
open Classical
namespace Formalism.IndefR.NX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
structure ExpSet (D : D7) where

  ψ : AddChar (AF D.host.F) ℂ

  θ : InfFam D

  V : HSp D

  W : HSp D

  sV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ
  sW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ

  BV : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ
  BW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ
  pV : D.what₂.Tau → ℕ
  pW : D.what₂.Tau → ℕ

  ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)
  ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)

  βV : GL (Fin V.rank) (Formalism.IndefR.Datum.EAf D)
  βW : GL (Fin W.rank) (Formalism.IndefR.Datum.EAf D)

  χV : (AE D)ˣ →* Circle
  χW : (AE D)ˣ →* Circle

  om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)

  f₀ : WO V W → ℂ

  gp : Fin 2 → ℕ
  pb : Fin 2 → 𝓞 D.host.E

  Pg : Finset (Formalism.L2.DIV.Pl D.host.E)

  Pd : Finset (Formalism.L2.DIV.Pl D.host.E)

  l : ℕ
  Pl : Finset (Formalism.L2.DIV.Pl D.host.E)

  pde : Fin 2 → ℕ

  e0 : AE D

  Φ0 : WO V W → ℂ

  φ0 : WO V W → ℂ

  ψg : ∀ PP : Formalism.L2.DIV.Pl D.host.E, AddChar (Formalism.L2.DIV.kP PP) ℂ

  fr : Formalism.IndefR.Lev.Frm
  posV : ∀ τ, (gramAt D V τ).PosDef
  cartV : ∀ τ, IsCartanInv (gramAt D V τ) (sV τ)
  cartW : ∀ τ, IsCartanInv (gramAt D W τ) (sW τ)
  onbV : ∀ τ, IsONBasis (gramAt D V τ) (sV τ) (BV τ) (pV τ)
  onbW : ∀ τ, IsONBasis (gramAt D W τ) (sW τ) (BW τ) (pW τ)
  frV : Formalism.L2.DIV.IsFrame βV ΛV
  frW : Formalism.L2.DIV.IsFrame βW ΛW
  sdV : IsSelfDualC V ΛV
  sdW : IsSelfDualC W ΛW
  weil : IsWeilDatumO ψ V W χV χW om
  vac : IsVacO ψ θ V W sV sW ΛV ΛW f₀
  typePl : IsTypePlaces (D := D) gp pb Pg
  genPsi : Formalism.L2.DIV.IsGenericPsi Pg ψg
  lPl : ∀ PP : Formalism.L2.DIV.Pl D.host.E, PP ∈ Pl ↔ ((l : 𝓞 D.host.E) ∈ PP.asIdeal)
  idempotent_sum : IsIdemSum e0 (Pg ∪ Pd)
  φ0_vec : IsThetaAt ψ (symplO V W) (heisO ψ V W) (cA D e0) (latO V W ΛV ΛW fun _ => True) 1 f₀ Φ0 φ0
namespace ExpSet
variable (S : ExpSet D)
def LW : Formalism.L2.DIV.LevDat D.host.E ℂ S.W.rank :=
  datW (D := D) S.W.rank S.Pg (Formalism.L2.DIV.P0 S.Pg S.W.rank S.ψg) S.fr
def KV : Subgroup (GA D S.V) := levA S.V (Formalism.L2.DIV.Kg D.sp.cm S.V.gram S.βV ∅)
def fock (f : WO S.V S.W → ℂ) : MvPolynomial (FVar D S.W.rank S.V.rank) ℂ →ₗ[ℂ] (WO S.V S.W → ℂ) :=
  pureTensorO S.ψ S.θ S.V S.W S.sV S.sW S.BV S.BW f
end ExpSet
def SplitLevPl (S : ExpSet D) (PP : Formalism.L2.DIV.Pl D.host.E) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p S.l ∧ (∀ i, p ≠ S.pde i) ∧ D.host.cls p = .splitK ∧
    ((p : 𝓞 D.host.E) ∈ PP.asIdeal)
theorem SplitLevPl.conjPl {S : ExpSet D} {PP : Formalism.L2.DIV.Pl D.host.E} (h : SplitLevPl S PP) :
    SplitLevPl S (Formalism.L2.DIV.conjPl PP) := by
  obtain ⟨p, hp, h2, hc, hde, hk, hm⟩ := h
  refine ⟨p, hp, h2, hc, hde, hk, ?_⟩
  exact (Formalism.L2.DIV.isConjPl_conjPl PP (p : 𝓞 D.host.E) (p : 𝓞 D.host.E) (by simp)).1 hm
def HasLevelType (S : ExpSet D) (f : WO S.V S.W → ℂ) : Prop :=
  ∀ κ ∈ levG S.W S.βW S.LW, S.om (1, κ) f = levChi S.W S.βW S.LW κ • f
structure CoefLat (S : ExpSet D) (O : Type) [CommRing O] where
  ι : O →+* ℂ
  Cf : Type
  [acg : AddCommGroup Cf]
  [md : Module O Cf]
  LL : GA D S.V → Submodule O Cf
  act : GA D S.V → (Cf ≃ₗ[O] Cf)
  rd : Cf →+ MvPolynomial (FVar D S.W.rank S.V.rank) ℂ
  rd_smul : ∀ (a : O) (x : Cf), rd (a • x) = MvPolynomial.C (ι a) * rd x
  LL_left : ∀ γ ∈ GQ S.V, ∀ h, (LL h).map (act γ).toLinearMap = LL (γ * h)
  LL_right : ∀ h, ∀ k ∈ S.KV, LL (h * k) = LL h
attribute [instance] CoefLat.acg CoefLat.md
def eTot (S : ExpSet D) (P1 : Finset (Formalism.L2.DIV.Pl D.host.E)) (es : Formalism.L2.DIV.Pl D.host.E → AE D) : AE D :=
  S.e0 + ∑ PP ∈ P1, es PP
section SuppHalf
variable {m n : ℕ}
def offHalf (e : AE D) : Submodule ℂ (Mx D m n → ℂ) where
  carrier := {g | ∀ t, ¬ IsHalf e t → g t = 0}
  add_mem' := by
    intro a b ha hb t ht
    simp [ha t ht, hb t ht]
  zero_mem' := by intro t _; rfl
  smul_mem' := by
    intro c a ha t ht
    simp [ha t ht]
theorem isHalf_of_add {e : AE D} {t x : Mx D m n} (h : IsHalf e (t + x)) (hx : IsHalf e x) : IsHalf e t := by
  intro i j
  have h1 := h i j
  have h2 := hx i j
  simp only [Matrix.add_apply, mul_add] at h1
  rw [h2] at h1
  exact add_right_cancel h1
theorem isThetaAt_supp_half {ψ : AddChar (AF D.host.F) ℂ} {B : Mx D m n → Mx D m n → AF D.host.F}
    {hs : Mx D m n → (Mx D m n → ℂ) → (Mx D m n → ℂ)} {e : AE D} {Λ : AddSubgroup (Mx D m n)} {c : ℂ}
    {f₀ Φ f : Mx D m n → ℂ} (h : IsThetaAt ψ B hs e Λ c f₀ Φ f) : ∀ t, ¬ IsHalf e t → Φ t = 0 := by
  classical
  by_contra hne
  have hΦ : Φ ∉ offHalf (D := D) (m := m) (n := n) e := hne
  obtain ⟨⟨T, hT⟩, hf⟩ := h
  have hq : (offHalf (D := D) (m := m) (n := n) e).mkQ Φ ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ ((Mx D m n → ℂ) ⧸ offHalf (D := D) (m := m) (n := n) e),
      φ ((offHalf (D := D) (m := m) (n := n) e).mkQ Φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hc)
  let lam : (Mx D m n → ℂ) →ₗ[ℂ] ℂ := φ ∘ₗ (offHalf (D := D) (m := m) (n := n) e).mkQ
  have hlam : ∀ g ∈ offHalf (D := D) (m := m) (n := n) e, lam g = 0 := by
    intro g hg
    simp [lam, (Submodule.Quotient.mk_eq_zero _).2 hg]
  let T1 : (Mx D m n → ℂ) →ₗ[ℂ] (Mx D m n → ℂ) := T + lam.smulRight (fun _ => (1 : ℂ))
  have hT1 : ∀ g ∈ offHalf (D := D) (m := m) (n := n) e, T1 g = T g := by
    intro g hg
    simp [T1, hlam g hg]
  have hSB : ∀ Φ', IsSBHalf e Λ Φ' → Φ' ∈ offHalf (D := D) (m := m) (n := n) e := by
    intro Φ' h t ht
    by_contra h0
    exact ht (h.1 t h0)
  have hP1 : IsPlaceModel ψ B hs e Λ c f₀ T1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro Φ' hΦ' x hx
      have hm : (fun t => Φ' (t + x)) ∈ offHalf (D := D) (m := m) (n := n) e := by
        intro t ht
        by_contra h0
        exact ht (isHalf_of_add (hΦ'.1 _ h0) hx)
      rw [hT1 _ hm, hT1 _ (hSB _ hΦ'), hT.trans Φ' hΦ' x hx]
    · intro Φ' hΦ' y hy
      have hm : (fun t => ψ (B t y) * Φ' t) ∈ offHalf (D := D) (m := m) (n := n) e := by
        intro t ht
        simp [hSB _ hΦ' t ht]
      rw [hT1 _ hm, hT1 _ (hSB _ hΦ'), hT.modul Φ' hΦ' y hy]
    · have hm : c • halfInd e Λ ∈ offHalf (D := D) (m := m) (n := n) e := by
        intro t ht
        simp [halfInd, ht]
      rw [hT1 _ hm, hT.vac]
  have e1 := hf T hT
  have e2 := hf T1 hP1
  have h3 : T1 Φ = T Φ := by rw [← e1, ← e2]
  have h4 := congrFun h3 0
  simp [T1, lam] at h4
  exact hφ h4
end SuppHalf
theorem ExpSet.Φ0_offHalf (S : ExpSet D) : ∀ x, ¬ IsHalf (cA D S.e0) x → S.Φ0 x = 0 :=
  isThetaAt_supp_half S.φ0_vec
def PhiTot (S : ExpSet D) (P1 : Finset (Formalism.L2.DIV.Pl D.host.E)) (es : Formalism.L2.DIV.Pl D.host.E → AE D)
    (Φl : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ) (x : WO S.V S.W) : ℂ :=
  if IsHalf (cA D (eTot S P1 es)) x then S.Φ0 (x.map (cA D S.e0 * ·)) * ∏ PP ∈ P1, Φl PP x else 0
theorem phiTot_empty (S : ExpSet D) (es : Formalism.L2.DIV.Pl D.host.E → AE D)
    (Φl : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ) : PhiTot S ∅ es Φl = S.Φ0 := by
  funext x
  simp only [PhiTot, eTot, Finset.sum_empty, add_zero, Finset.prod_empty, mul_one]
  split_ifs with h
  · congr 1
    ext i j
    simp [Matrix.map_apply, h i j]
  · exact (S.Φ0_offHalf x h).symm
structure RawDat (S : ExpSet D) {O : Type} [CommRing O] (C : CoefLat S O) where
  h : GA D S.V
  Ph : Finset (Formalism.L2.DIV.Pl D.host.E)
  eh : AE D
  hP : GA D S.V
  k : GA D S.V
  eh_idem : IsIdemSum eh Ph
  hP_mem_gfC : hP ∈ GfC S.V
  hP_supp : SuppAt eh S.V hP
  Ph_lev : ∀ PP ∈ Ph, SplitLevPl S PP
  Ph_disj : Disjoint Ph (S.Pg ∪ S.Pd)
  Ph_conj : ∀ PP ∈ Ph, ∀ QQ ∈ S.Pg ∪ S.Pd, ¬ IsConjPl (D := D) PP QQ
  k_mem : k ∈ S.KV
  h_eq : h = hP * k
  P : C.Cf
  P_mem : P ∈ C.LL h
  P1 : Finset (Formalism.L2.DIV.Pl D.host.E)
  es : Formalism.L2.DIV.Pl D.host.E → AE D
  Φl : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ
  φ : WO S.V S.W → ℂ
  es_at : ∀ PP ∈ P1, Formalism.L2.NTheta.IsIdemAt (es PP) PP
  e_idem : IsIdemSum (eTot S P1 es) (S.Pg ∪ S.Pd ∪ P1)
  disjoint_split_level_places : Disjoint P1 (S.Pg ∪ S.Pd ∪ S.Pl)
  split_level_places : ∀ PP ∈ P1, SplitLevPl S PP
  Φl_loc : ∀ PP ∈ P1, ∀ x : WO S.V S.W, Φl PP x = Φl PP (x.map (cA D (es PP) * ·))
  val0 : ∀ x, ∃ a : O, S.Φ0 x = C.ι a
  Rl : Subring ℂ
  Φl_O : ∀ PP ∈ P1, ∀ x, Φl PP x ∈ Rl
  vec : IsThetaAt S.ψ (symplO S.V S.W) (heisO S.ψ S.V S.W) (cA D (eTot S P1 es))
    (latO S.V S.W S.ΛV S.ΛW fun _ => True) 1 S.f₀ (PhiTot S P1 es Φl) φ
structure Dat (S : ExpSet D) {O : Type} [CommRing O] (C : CoefLat S O) extends RawDat S C where
  typ : HasLevelType S φ
  Rl_O : Rl = C.ι.range
variable {S : ExpSet D} {O : Type} [CommRing O] {C : CoefLat S O}
namespace RawDat
def levOne (d : RawDat S C) : Finset (Formalism.L2.DIV.Pl D.host.E) := S.Pg ∪ S.Pd ∪ d.P1 ∪ d.Ph
def lev (d : RawDat S C) : Finset (Formalism.L2.DIV.Pl D.host.E) := d.levOne ∪ d.levOne.image Formalism.L2.DIV.conjPl
def loc (d : RawDat S C) (PP : Formalism.L2.DIV.Pl D.host.E) : WO S.V S.W → ℂ :=
  if PP ∈ d.P1 then d.Φl PP else fun _ => 1
def serK (d : RawDat S C) (g : GA D S.W) : ℂ :=
  thetaKO S.om d.h g (S.fock d.φ (C.rd d.P))
def esR (d : RawDat S C) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (eQ : Formalism.L2.DIV.Pl D.host.E → AE D)
    (PP : Formalism.L2.DIV.Pl D.host.E) : AE D :=
  if PP ∈ Q then eQ PP else d.es PP
def ΦlR (d : RawDat S C) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (ΦQ : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ)
    (PP : Formalism.L2.DIV.Pl D.host.E) : WO S.V S.W → ℂ :=
  if PP ∈ Q then ΦQ PP else d.Φl PP
def repl (d : RawDat S C) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (eQ : Formalism.L2.DIV.Pl D.host.E → AE D)
    (ΦQ : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ)
    (hdisj : Disjoint Q (S.Pg ∪ S.Pd ∪ S.Pl))
    (hlev : ∀ PP ∈ Q, SplitLevPl S PP)
    (hat : ∀ PP ∈ Q, Formalism.L2.NTheta.IsIdemAt (eQ PP) PP)
    (hidem : IsIdemSum (eTot S (d.P1 ∪ Q) (d.esR Q eQ)) (S.Pg ∪ S.Pd ∪ (d.P1 ∪ Q)))
    (hloc : ∀ PP ∈ Q, ∀ x : WO S.V S.W, ΦQ PP x = ΦQ PP (x.map (cA D (eQ PP) * ·)))
    (R' : Subring ℂ) (hO : ∀ PP ∈ Q, ∀ x, ΦQ PP x ∈ R')
    (φ' : WO S.V S.W → ℂ)
    (hvec : IsThetaAt S.ψ (symplO S.V S.W) (heisO S.ψ S.V S.W) (cA D (eTot S (d.P1 ∪ Q) (d.esR Q eQ)))
      (latO S.V S.W S.ΛV S.ΛW fun _ => True) 1 S.f₀ (PhiTot S (d.P1 ∪ Q) (d.esR Q eQ) (d.ΦlR Q ΦQ)) φ') : RawDat S C where
  h := d.h
  Ph := d.Ph
  eh := d.eh
  hP := d.hP
  k := d.k
  eh_idem := d.eh_idem
  hP_mem_gfC := d.hP_mem_gfC
  hP_supp := d.hP_supp
  Ph_lev := d.Ph_lev
  Ph_disj := d.Ph_disj
  Ph_conj := d.Ph_conj
  k_mem := d.k_mem
  h_eq := d.h_eq
  P := d.P
  P_mem := d.P_mem
  P1 := d.P1 ∪ Q
  es := d.esR Q eQ
  Φl := d.ΦlR Q ΦQ
  φ := φ'
  es_at PP hPP := by
    unfold esR
    by_cases hq : PP ∈ Q
    · rw [if_pos hq]; exact hat PP hq
    · rw [if_neg hq]; exact d.es_at PP ((Finset.mem_union.1 hPP).resolve_right hq)
  e_idem := hidem
  disjoint_split_level_places := Finset.disjoint_union_left.2 ⟨d.disjoint_split_level_places, hdisj⟩
  split_level_places PP hPP := by
    rcases Finset.mem_union.1 hPP with h | h
    · exact d.split_level_places PP h
    · exact hlev PP h
  Φl_loc PP hPP x := by
    unfold ΦlR esR
    by_cases hq : PP ∈ Q
    · rw [if_pos hq, if_pos hq]; exact hloc PP hq x
    · rw [if_neg hq, if_neg hq]; exact d.Φl_loc PP ((Finset.mem_union.1 hPP).resolve_right hq) x
  val0 := d.val0
  Rl := d.Rl ⊔ R'
  Φl_O PP hPP x := by
    unfold ΦlR
    by_cases hq : PP ∈ Q
    · rw [if_pos hq]; exact (le_sup_right : R' ≤ d.Rl ⊔ R') (hO PP hq x)
    · rw [if_neg hq]; exact (le_sup_left : d.Rl ≤ d.Rl ⊔ R') (d.Φl_O PP ((Finset.mem_union.1 hPP).resolve_right hq) x)
  vec := hvec
end RawDat
section ReplLemmas
variable (d : RawDat S C) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (eQ : Formalism.L2.DIV.Pl D.host.E → AE D)
  (ΦQ : Formalism.L2.DIV.Pl D.host.E → WO S.V S.W → ℂ)
  (hdisj : Disjoint Q (S.Pg ∪ S.Pd ∪ S.Pl))
  (hlev : ∀ PP ∈ Q, SplitLevPl S PP)
  (hat : ∀ PP ∈ Q, Formalism.L2.NTheta.IsIdemAt (eQ PP) PP)
  (hidem : IsIdemSum (eTot S (d.P1 ∪ Q) (d.esR Q eQ)) (S.Pg ∪ S.Pd ∪ (d.P1 ∪ Q)))
  (hloc : ∀ PP ∈ Q, ∀ x : WO S.V S.W, ΦQ PP x = ΦQ PP (x.map (cA D (eQ PP) * ·)))
  (R' : Subring ℂ) (hO : ∀ PP ∈ Q, ∀ x, ΦQ PP x ∈ R')
  (φ' : WO S.V S.W → ℂ)
  (hvec : IsThetaAt S.ψ (symplO S.V S.W) (heisO S.ψ S.V S.W) (cA D (eTot S (d.P1 ∪ Q) (d.esR Q eQ)))
      (latO S.V S.W S.ΛV S.ΛW fun _ => True) 1 S.f₀ (PhiTot S (d.P1 ∪ Q) (d.esR Q eQ) (d.ΦlR Q ΦQ)) φ')
end ReplLemmas
def FockFinComm (S : ExpSet D) : Prop :=
  ∀ κ ∈ GfC S.W, ∀ (f : WO S.V S.W → ℂ) (c : ℂ) (Pp : MvPolynomial (FVar D S.W.rank S.V.rank) ℂ),
    S.om (1, κ) f = c • f → S.om (1, κ) (S.fock f Pp) = c • S.fock f Pp
def BaseVectorHasType (S : ExpSet D) : Prop := HasLevelType S S.φ0
def BaseValO (S : ExpSet D) (C : CoefLat S O) : Prop := ∀ x, ∃ a : O, S.Φ0 x = C.ι a
def Dat.base (hT : BaseVectorHasType S) (hO : BaseValO S C) (Ph : Finset (Formalism.L2.DIV.Pl D.host.E)) (eh : AE D)
    (hP k : GA D S.V) (heh : IsIdemSum eh Ph) (hfin : hP ∈ GfC S.V) (hsupp : SuppAt eh S.V hP)
    (hlev : ∀ PP ∈ Ph, SplitLevPl S PP) (hdj : Disjoint Ph (S.Pg ∪ S.Pd))
    (hcj : ∀ PP ∈ Ph, ∀ QQ ∈ S.Pg ∪ S.Pd, ¬ IsConjPl (D := D) PP QQ) (hk : k ∈ S.KV)
    (P : C.Cf) (hPm : P ∈ C.LL (hP * k)) : Dat S C where
  h := hP * k
  Ph := Ph
  eh := eh
  hP := hP
  k := k
  eh_idem := heh
  hP_mem_gfC := hfin
  hP_supp := hsupp
  Ph_lev := hlev
  Ph_disj := hdj
  Ph_conj := hcj
  k_mem := hk
  h_eq := rfl
  P := P
  P_mem := hPm
  P1 := ∅
  es := fun _ => 0
  Φl := fun _ _ => 1
  φ := S.φ0
  es_at _ h := absurd h (Finset.notMem_empty _)
  e_idem := by simp only [eTot, Finset.sum_empty, add_zero, Finset.union_empty]; exact S.idempotent_sum
  disjoint_split_level_places := Finset.disjoint_empty_left _
  split_level_places _ h := absurd h (Finset.notMem_empty _)
  Φl_loc _ _ _ := rfl
  val0 := hO
  Rl := C.ι.range
  Φl_O _ h := absurd h (Finset.notMem_empty _)
  vec := by
    rw [phiTot_empty]
    simp only [eTot, Finset.sum_empty, add_zero]
    exact S.φ0_vec
  typ := hT
  Rl_O := rfl
def ClassesSplit (S : ExpSet D) : Prop :=
  ∀ h ∈ GfC S.V, ∃ γ ∈ GQ S.V, ∃ (Ph : Finset (Formalism.L2.DIV.Pl D.host.E)) (eh : AE D) (hP k : GA D S.V),
    IsIdemSum eh Ph ∧ hP ∈ GfC S.V ∧ SuppAt eh S.V hP ∧ (∀ PP ∈ Ph, SplitLevPl S PP) ∧ Disjoint Ph (S.Pg ∪ S.Pd) ∧
    (∀ PP ∈ Ph, ∀ QQ ∈ S.Pg ∪ S.Pd, ¬ IsConjPl (D := D) PP QQ) ∧ k ∈ S.KV ∧ h = γ * (hP * k)
def RawDat.levConj (d : RawDat S C) : Set (Formalism.L2.DIV.Pl D.host.E) :=
  {PP | ∃ QQ ∈ d.lev, PP = QQ ∨ IsConjPl (D := D) PP QQ}
def CoefLat.triv (S : ExpSet D) (O : Type) [CommRing O] (ι : O →+* ℂ) : CoefLat S O where
  ι := ι
  Cf := O
  LL _ := ⊤
  act _ := LinearEquiv.refl O O
  rd := 0
  rd_smul _ _ := by simp
  LL_left _ _ _ := by simp
  LL_right _ _ _ := rfl
end Formalism.IndefR.NX


