-- Prove2me | Definitions.hex_bb.hex_8e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_CtFullSt
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_CtFullSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:40:38.473941+00:00
-- url     : https://prove2.me/theorems/bb8e9007-2a69-5265-81c6-ba822933e745
-- title:
--   Ct Full St
-- statement:
--   Definitions and structural lemmas for Ct Full St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/CtFullSt.lean

import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
namespace Formalism.IndefR.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def perpSub (S T : HSp D) {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E) :
    AddSubgroup (Matrix (Fin T.rank) (Fin S.rank) D.host.E) where
  carrier := {x | Formalism.IndefR.Eqv.IsPerpI S T C x}
  zero_mem' := by simp [Formalism.IndefR.Eqv.IsPerpI]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Formalism.IndefR.Eqv.IsPerpI] at ha hb ⊢
    rw [Matrix.mul_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Formalism.IndefR.Eqv.IsPerpI] at ha ⊢
    rw [Matrix.mul_neg, ha, neg_zero]
def uX (S T : HSp D) {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    (x : Matrix (Fin T.rank) (Fin S.rank) D.host.E) : Matrix (Fin S.rank) (Fin r) D.host.E :=
  S.gram⁻¹ * Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) x * T.gram * C
def gramX (S T : HSp D) {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    (x : Matrix (Fin T.rank) (Fin S.rank) D.host.E) : Matrix (Fin r) (Fin r) D.host.E :=
  Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (uX S T C x) * S.gram * uX S T C x
def jX (ψ : AddChar (AF D.host.F) ℂ) {S T : HSp D} {r : ℕ} (C : Matrix (Fin T.rank) (Fin r) D.host.E)
    (μ : Measure (Mx D r S.rank)) (𝓕L : Set (Mx D r S.rank)) (νN : Measure (NI T C)) (𝓕N : Set (NI T C))
    (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)) (f : WO S T → ℂ)
    (x : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (h : GA D S) (g : GA D T) : ℂ :=
  ∫ n in 𝓕N, Formalism.IndefR.Eqv.ellI S T C μ 𝓕L (heisO ψ S T (ratW T S x) (om (h, (n : GA D T) * g) f)) ∂νN
def KerExp (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle),
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (r : ℕ) (C : Matrix (Fin T.rank) (Fin r) D.host.E), IsIsoFrame T C →
      ∀ (μ : Measure (Mx D r S.rank)) (𝓕L : Set (Mx D r S.rank)), μ.IsAddHaarMeasure →
        IsAddFundamentalDomain (Formalism.IndefR.Eqv.ratMx D r S.rank) 𝓕L μ →
      ∀ (νN : Measure (NI T C)) (𝓕N : Set (NI T C)), νN.IsHaarMeasure → IsFundamentalDomain (NIQ T C) 𝓕N νN →
        ∃ κ : ℂ, κ ≠ 0 ∧ ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeilDatumO ψ S T χS χT om →
          ∀ (h : GA D S) (g : GA D T) (f : WO S T → ℂ), IsThetaFunO ψ S T f →
            HasSum (fun q : Matrix (Fin T.rank) (Fin S.rank) D.host.E ⧸ perpSub S T C =>
                κ * jX ψ C μ 𝓕L νN 𝓕N om f (Quotient.out q) h g)
              (∫ n in 𝓕N, thetaKO om h ((n : GA D T) * g) f ∂νN)
def JGramNZ (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle),
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (r : ℕ) (C : Matrix (Fin T.rank) (Fin r) D.host.E), IsIsoFrame T C →
      ∀ (μ : Measure (Mx D r S.rank)) (𝓕L : Set (Mx D r S.rank)), μ.IsAddHaarMeasure →
        IsAddFundamentalDomain (Formalism.IndefR.Eqv.ratMx D r S.rank) 𝓕L μ →
      ∀ (νN : Measure (NI T C)) (𝓕N : Set (NI T C)), νN.IsHaarMeasure → IsFundamentalDomain (NIQ T C) 𝓕N νN →
        ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeilDatumO ψ S T χS χT om →
          ∀ (f : WO S T → ℂ), IsThetaFunO ψ S T f → ∀ x : Matrix (Fin T.rank) (Fin S.rank) D.host.E,
            gramX S T C x ≠ 0 → ∀ (h : GA D S) (g : GA D T), jX ψ C μ 𝓕L νN 𝓕N om f x h g = 0
def JNU (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle),
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (r : ℕ) (C : Matrix (Fin T.rank) (Fin r) D.host.E), IsIsoFrame T C →
      ∀ (μ : Measure (Mx D r S.rank)) (𝓕L : Set (Mx D r S.rank)), μ.IsAddHaarMeasure →
        IsAddFundamentalDomain (Formalism.IndefR.Eqv.ratMx D r S.rank) 𝓕L μ →
      ∀ (νN : Measure (NI T C)) (𝓕N : Set (NI T C)), νN.IsHaarMeasure → IsFundamentalDomain (NIQ T C) 𝓕N νN →
        ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeilDatumO ψ S T χS χT om →
          ∀ (f : WO S T → ℂ), IsThetaFunO ψ S T f → ∀ x : Matrix (Fin T.rank) (Fin S.rank) D.host.E,
            gramX S T C x = 0 → ∀ u ∈ NI S (uX S T C x), ∀ (h : GA D S) (g : GA D T),
              jX ψ C μ 𝓕L νN 𝓕N om f x (u * h) g = jX ψ C μ 𝓕L νN 𝓕N om f x h g
def CuspUnfold : Prop :=
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (Γ : Subgroup H) [DiscreteTopology Γ] (𝓕 : Set H),
    IsFundamentalDomain Γ 𝓕 ν →
    ∀ (X : Type) [MulAction Γ X] [Countable X] (N : X → Subgroup H),
      (∀ x, IsClosed (N x : Set H)) →
      (∀ (γ : Γ) x, N (γ • x) = (N x).map (MulAut.conj (γ : H)).toMonoidHom) →
      (∀ x, ∃ K : Set H, IsCompact K ∧ ∀ u ∈ N x, ∃ γ ∈ Γ, γ ∈ N x ∧ γ * u ∈ K) →
      (∀ (γ : Γ) x, (γ : H) ∈ N x → γ • x = x) →
      ∀ F : H → ℂ, Continuous F → (∀ γ ∈ Γ, ∀ h, F (γ * h) = F h) →
      (∀ x (μx : Measure (N x)) (𝓕x : Set (N x)), μx.IsHaarMeasure →
        IsFundamentalDomain (Γ.subgroupOf (N x)) 𝓕x μx → ∀ h, ∫ u in 𝓕x, F ((u : H) * h) ∂μx = 0) →
      ∀ φ : X → H → ℂ, (∀ x, Measurable (φ x)) → (∀ (γ : Γ) x h, φ (γ • x) h = φ x ((γ : H)⁻¹ * h)) →
        (∀ x, ∀ u ∈ N x, ∀ h, φ x (u * h) = φ x h) → (∀ h, Summable fun x => ‖φ x h‖) →
        Integrable (fun h => ∑' x, ‖φ x h‖ * ‖F h‖) (ν.restrict 𝓕) →
        ∫ h in 𝓕, ∑' x, φ x h * F h ∂ν = 0
def CtFull (D : D7) : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle),
    Formalism.IndefR.Fin.SvNSchurO ψ S T →
    ∀ (r : ℕ) (C : Matrix (Fin T.rank) (Fin r) D.host.E), IsIsoFrame T C →
      ∀ (μ : Measure (Mx D r S.rank)) (𝓕L : Set (Mx D r S.rank)), μ.IsAddHaarMeasure →
        IsAddFundamentalDomain (Formalism.IndefR.Eqv.ratMx D r S.rank) 𝓕L μ →
      ∀ (νN : Measure (NI T C)) (𝓕N : Set (NI T C)), νN.IsHaarMeasure → IsFundamentalDomain (NIQ T C) 𝓕N νN →
        SFinite (νN.restrict 𝓕N) →
        ∃ κ : ℂ, κ ≠ 0 ∧ ∀ om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ), IsWeilDatumO ψ S T χS χT om →
          ∀ (ν : Measure (GA D S)) (𝓕 : Set (GA D S)), ν.IsHaarMeasure → IsFundamentalDomain (GQ S) 𝓕 ν →
            SFinite (ν.restrict 𝓕) →
            ∀ F : GA D S → ℂ, IsAutFun S F → IsCuspFun S F →
              ∀ (g : GA D T) (f : WO S T → ℂ), IsThetaFunO ψ S T f →
                Integrable (fun p : NI T C × GA D S => thetaKO om p.2 ((p.1 : GA D T) * g) f * F p.2)
                  ((νN.restrict 𝓕N).prod (ν.restrict 𝓕)) →
                Integrable (fun h => ∑' q : Matrix (Fin T.rank) (Fin S.rank) D.host.E ⧸ perpSub S T C,
                    ‖jX ψ C μ 𝓕L νN 𝓕N om f (Quotient.out q) h g‖ * ‖F h‖) (ν.restrict 𝓕) →
                (∀ x : Matrix (Fin T.rank) (Fin S.rank) D.host.E,
                  Measurable fun h => jX ψ C μ 𝓕L νN 𝓕N om f x h g) →
                ∫ n in 𝓕N, Formalism.IndefR.Lift.liftInt ν 𝓕
                    (fun (g' : GA D T) (h : GA D S) (s : WO S T → ℂ) => thetaKO om h g' s) f F ((n : GA D T) * g) ∂νN =
                  κ * ∫ h in 𝓕, Formalism.IndefR.Eqv.ellI S T C μ 𝓕L (om (h, g) f) * F h ∂ν
def CtFullOf (D : D7) : Prop :=
  Formalism.IndefR.Eqv.ParabN D → KerExp D → JGramNZ D → JNU D → CuspUnfold → Formalism.IndefR.Eqv.GATop D →
    Formalism.IndefR.Eqv.GQDiscrete D → (∀ V : HSp D, ∀ ν : Measure (GA D V), ν.IsHaarMeasure → ν.IsMulRightInvariant) →
    (∀ (V : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), IsIsoFrame V C →
      ∃ K : Set (NI V C), IsCompact K ∧ ∀ n : NI V C, ∃ γ ∈ NIQ V C, γ * n ∈ K) → CtFull D
end Formalism.IndefR.Tow
end


