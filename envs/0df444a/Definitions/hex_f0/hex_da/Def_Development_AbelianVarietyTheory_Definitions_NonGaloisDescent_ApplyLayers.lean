-- Prove2me | Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:40:35.697512+00:00
-- url     : https://prove2.me/theorems/f0dae612-eea1-5142-a25d-515ab4e2697b
-- title:
--   Apply Layers
-- statement:
--   Definitions and structural lemmas for Apply Layers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ApplyLayers.lean

import Mathlib
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Definitions.hex_ac.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichPow
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_Cyc_act_eq_gam
import Theorems.hex_12.hex_b7.Thm_GlobalTheory_Cyc_act_unique
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_4a.hex_8d.Thm_GlobalTheory_Fon_gam_l
import Theorems.hex_22.hex_5d.Thm_GlobalTheory_HWL_Ser_dvd_of_le_v
import Theorems.hex_60.hex_f5.Thm_GlobalTheory_HWL_Ser_evLaw_integers
import Theorems.hex_68.hex_0a.Thm_GlobalTheory_HWL_Ser_ev_gam
import Theorems.hex_1f.hex_d3.Thm_GlobalTheory_HWL_Ser_exists_padic_char
import Theorems.hex_94.hex_4c.Thm_GlobalTheory_HWL_Ser_ode_unique
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR
import Theorems.hex_eb.hex_41.Thm_GlobalTheory_TrivCrys_isCrys_lat_of_trivial
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_90.hex_d3.Thm_P2M_GlobalTheory_TorsionBoundCompare_ioE___27032ebbd787
import Theorems.hex_99.hex_9c.Thm_P2M_GlobalTheory_TorsionBoundCompare_ioE___8e398c9e3dbc
import Theorems.hex_37.hex_10.Thm_ReciprocityTheory_PGsh_Ainf_root_pow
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
namespace GlobalTheory.NL
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
def LevLaws (W : LocWach PD LL O v n) : Prop :=
  (∀ (g : W.Gam) (i : ZMod n) (ζ ζ' : LL) (j a : ℕ),
    IsPrimitiveRoot ζ (PD.p ^ j) → (j : WithTop ℚ) ≤ v (algebraMap O LL (W.χΓ g : O) - (a : LL)) →
    ζ' = ζ ^ a → ∀ f : LetA O n,
    W.lev i ζ (W.γA g f) = PowerSeries.rescale (algebraMap O LL (W.χΓ g : O)) (W.lev i ζ' f)) ∧
  ∀ (i : ZMod n) (ζ : LL), (∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) → ∀ f : LetA O n,
    W.lev i ζ (W.φA f) = PowerSeries.rescale (PD.p : LL) (W.lev (i - 1) (ζ ^ PD.p) f)
theorem root_pow {p : ℕ} (hp : p.Prime) {ζ : LL} (h : ∃ j : ℕ, IsPrimitiveRoot ζ (p ^ j)) (a : ℕ) :
    ∃ j : ℕ, IsPrimitiveRoot (ζ ^ a) (p ^ j) := by
  obtain ⟨j, hj⟩ := h
  have h1 : (ζ ^ a) ^ (p ^ j) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hj.pow_eq_one, one_pow]
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one h1)
  exact ⟨k, hk ▸ IsPrimitiveRoot.orderOf (ζ ^ a)⟩
def gamOf (W : LocWach PD LL O v n) {s : ℕ} (hs : W.s = s) : WGam PD LL O v n s :=
  { W with
    s_pos := hs ▸ W.s_pos
    s_two := hs ▸ W.s_two
    gam_gen := hs ▸ W.gam_gen
    gamK_eq_one := hs ▸ W.gamK_eq_one
    GKs_def := hs ▸ W.GKs_def }
open Classical in

def levOf (W : LocWach PD LL O v n) (i : ZMod n) (ζ : LL) : LetA O n →ₐ[O] PowerSeries LL :=
  if ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j) then W.lev i ζ else W.lev i 1
theorem levOf_root (W : LocWach PD LL O v n) (i : ZMod n) {ζ : LL} (h : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) :
    levOf W i ζ = W.lev i ζ := if_pos h
theorem levOf_cases (W : LocWach PD LL O v n) (i : ZMod n) (ζ : LL) : ∃ ζ', levOf W i ζ = W.lev i ζ' := by
  unfold levOf; split_ifs <;> exact ⟨_, rfl⟩
def serOf (W : LocWach PD LL O v n) {s : ℕ} (hs : W.s = s) (hp : PD.p.Prime) (hL : LevLaws W) :
    WSer (gamOf W hs) :=
  { W with
    lev := levOf W
    lev_letter := fun i ζ a ha => by
      obtain ⟨ζ', e⟩ := levOf_cases W i ζ
      rw [e]; exact W.lev_letter i ζ' a ha
    lev_π := fun i ζ h => by rw [levOf_root W i h]; exact W.lev_π i ζ h
    lev_cont := fun i ζ a k r => by
      obtain ⟨ζ', e⟩ := levOf_cases W i ζ
      rw [e]; exact W.lev_cont i ζ' a k r
    lev_Γ := fun g i ζ ζ' j a h1 h2 h3 f => by
      rw [levOf_root W i ⟨j, h1⟩, levOf_root W i (h3 ▸ root_pow hp ⟨j, h1⟩ a)]
      exact hL.1 g i ζ ζ' j a h1 h2 h3 f
    lev_φ := fun i ζ h f => by
      rw [levOf_root W i h, levOf_root W (i - 1) (root_pow hp h PD.p)]
      exact hL.2 i ζ h f
    lev_junk := fun i ζ h => by
      rw [levOf_root W i (ζ := 1) ⟨0, by simp⟩]; exact if_neg h }
variable {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
def IoLaws {W : LocWach PD LL O v n} (E : EtTie W RA RW inclR φR gR πA) : Prop :=
  (∀ e, E.ioE (W.φE e) = φR (E.ioE e)) ∧ ∀ (g : G) e, E.ioE (W.γE (W.resΓ g) e) = gR g (E.ioE e)
variable {W : LocWach PD LL O v n} (E : EtTie W RA RW inclR φR gR πA) {s : ℕ} (hs : W.s = s)
  (hp : PD.p.Prime) (hL : LevLaws W) (hI : IoLaws E)
def ioOf : WIo (serOf W hs hp hL) RA RW inclR φR gR πA :=
  { E with ioE_φ := hI.1, ioE_γ := hI.2 }
set_option maxHeartbeats 1000000 in

def etOf : WEt (ioOf E hs hp hL hI) := { W, E with }
set_option maxHeartbeats 1000000 in

def clOf : WCl (etOf E hs hp hL hI) := { W, E with }
open Classical in

def nOf (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) : Submodule (LetA O n) (W.DD T) :=
  if IsCrys PD T.ρ then W.N T else ⊥
theorem nOf_crys (W : LocWach PD LL O v n) {T : LocLat G Qp LL O} (h : IsCrys PD T.ρ) : nOf W T = W.N T := if_pos h
theorem nOf_ind (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (p : Submodule (LetA O n) (W.DD T) → Prop)
    (h1 : p (W.N T)) (h0 : p ⊥) : p (nOf W T) := by
  unfold nOf; split_ifs <;> assumption
set_option maxHeartbeats 1000000 in

def latOf {Zl : Type} [CommRing Zl] (zl : PowerSeries Zl →+* LetA O n) (h1 : IsCrys PD W.one.ρ)
    (hP : ∀ T, @Module.Projective (PowerSeries Zl) _ ↥(W.N T) _ (Module.compHom _ zl)) :
    WN (etOf E hs hp hL hI) zl where
  N := nOf W
  N_base := fun T hT => by
    have := W.N_base T hT
    rw [← nOf_crys W hT] at this
    exact this
  N_φ := fun T => by
    subst hs
    exact nOf_ind W T (fun S => ∀ x ∈ S, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ S) (W.N_φ T)
      (fun x hx => ⟨0, by rw [(Submodule.mem_bot _).1 hx]; simp⟩)
  N_φinv := fun T => by
    subst hs
    exact nOf_ind W T (fun S => ∀ y ∈ S, ∃ k : ℕ, W.Q ^ k • y ∈
      Submodule.span (LetA O n) (W.φD T '' (S : Set (W.DD T)))) (W.N_φinv T)
      (fun x hx => ⟨0, by rw [(Submodule.mem_bot _).1 hx]; simp⟩)
  N_fg := fun T => nOf_ind W T (fun S => S.FG) (W.N_fg T) Submodule.fg_bot
  N_Γ := fun T g => nOf_ind W T (fun S => ∀ x ∈ S, W.γD T g x ∈ S) (W.N_Γ T g)
      (fun x hx => by rw [(Submodule.mem_bot _).1 hx]; simp)
  N_π := fun T g => nOf_ind W T (fun S => ∀ x ∈ S, ∃ y ∈ S, W.γD T g x - x = (letπ : LetA O n) • y) (W.N_π T g)
      (fun x hx => ⟨0, Submodule.zero_mem _, by rw [(Submodule.mem_bot _).1 hx]; simp⟩)
  map_N := fun {T T'} f hT hT' x hx => by
    have hx' : x ∈ W.N T := (nOf_crys W hT) ▸ hx
    have := W.map_N f hT hT' x hx'
    rw [← nOf_crys W hT'] at this
    exact this
  one_e := by
    obtain ⟨e, e₀, a, b, c⟩ := E.one_e
    exact ⟨e, e₀, a, b, (nOf_crys W h1).trans c⟩
  N_proj := fun T => nOf_ind W T (fun S => @Module.Projective (PowerSeries Zl) _ ↥S _ (Module.compHom _ zl)) (hP T)
      (by
        letI : Module (PowerSeries Zl) ↥(⊥ : Submodule (LetA O n) (W.DD T)) := Module.compHom _ zl
        exact Module.Projective.of_free)
  N_junk := fun T hT => if_neg hT
end Generic
section Concrete
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) (F : LocFon l P AI H)
  {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
structure Laws : Prop where
  lev : LevLaws (H.W K s LL h)
  io : IoLaws (F.E K s LL h).tie
  one : IsCrys (P.PD K) (H.W K s LL h).one.ρ
theorem p_prime (P : LocPrime l) (K : FinExt l) : (P.PD K).p.Prime := (P.PD_p K).symm ▸ (Fact.out : l.Prime)
abbrev GamL := gamOf (H.W K s LL h) (H.W_s K s LL h)
variable (hL : Laws H F h)
set_option maxHeartbeats 400000 in

abbrev SerL := serOf (H.W K s LL h) (H.W_s K s LL h) (p_prime P K) hL.lev
set_option maxHeartbeats 400000 in

abbrev IoL := ioOf (F.E K s LL h).tie (H.W_s K s LL h) (p_prime P K) hL.lev hL.io
set_option maxHeartbeats 400000 in

abbrev EtL := etOf (F.E K s LL h).tie (H.W_s K s LL h) (p_prime P K) hL.lev hL.io
set_option maxHeartbeats 400000 in

abbrev ClL := clOf (F.E K s LL h).tie (H.W_s K s LL h) (p_prime P K) hL.lev hL.io
set_option maxHeartbeats 400000 in

abbrev LatL :=
  latOf (F.E K s LL h).tie (H.W_s K s LL h) (p_prime P K) hL.lev hL.io _ hL.one (H.W_proj K s LL h)
set_option maxHeartbeats 400000 in

theorem latL_N {T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)} (hT : IsCrys (P.PD K) T.ρ) :
    (LatL H F h hL).N T = (H.W K s LL h).N T := nOf_crys _ hT
end Concrete
namespace Holds
open PowerSeries GlobalTheory.HWL.Ser
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR}
    {l : ℕ} [Fact l.Prime] {O L : Type} [CommRing O] [Field L] [CharZero L] [Algebra ℚ L] [Algebra ℤ_[l] O]
    [Algebra ℤ_[l] L] [Algebra O L] [IsScalarTower ℤ_[l] O L] {v : AddValuation L (WithTop ℚ)}
    [Algebra Qp L] [TopologicalSpace L] {n : ℕ}
def evL (W : LocWach PD L O v n) (i : ZMod n) (ζ : L) : O⟦X⟧ →ₐ[O] L⟦X⟧ :=
  (W.lev i ζ).comp (AlgHom.pi fun _ => AlgHom.id O O⟦X⟧)
omit [CharZero L] [Algebra ℚ L] in

theorem lev_eq_evL (W : LocWach PD L O v n) (i : ZMod n) (ζ : L) (a : LetA O n) :
    W.lev i ζ a = evL W i ζ (a i) := by
  have := W.lev_letter i ζ (a - fun _ => a i) (by simp)
  rw [map_sub, sub_eq_zero] at this
  exact this
theorem evL_X (W : LocWach PD L O v n) (i : ZMod n) {ζ : L} (h : ∃ j : ℕ, IsPrimitiveRoot ζ (PD.p ^ j)) :
    evL W i ζ X = C ζ * exp L - 1 := by
  obtain ⟨E, h1, h2, h3⟩ := W.lev_π i ζ h
  have : E = exp L := ode_unique 1 (by simpa using h2) (by simpa using derivative_exp L) (by simpa using h1)
  rw [← this, ← h3, add_sub_cancel_left]
  rfl
theorem levLaws_of (W : LocWach PD L O v n) (hp : PD.p = l) (c : W.Gam → ℤ_[l])
    (hc : ∀ g, algebraMap ℤ_[l] O (c g) = (W.χΓ g : O)) (hγ : ∀ g, W.γ₀ g = GlobalTheory.Fon.gam O (c g))
    (hv : ∀ (c : ℤ_[l]) (j a : ℕ), (j : WithTop ℚ) ≤ v (algebraMap ℤ_[l] L c - (a : L)) →
      (l : ℤ_[l]) ^ j ∣ c - a) (H : EvLaw l (O := O) v inferInstance) : LevLaws W := by
  have hc' : ∀ g, algebraMap O L (W.χΓ g : O) = algebraMap ℤ_[l] L (c g) :=
    fun g => by rw [← hc, ← IsScalarTower.algebraMap_apply]
  have hφ : W.φ₀ = GlobalTheory.Fon.gam O (l : ℤ_[l]) := by
    have h0 : W.φ₀ X = (1 + X) ^ l - 1 := by rw [W.φ₀_X, W.q₀_def, hp]
    rw [GlobalTheory.Fon.gam_l]
    exact GlobalTheory.Fon.algHom_ext_X (by rw [h0, GlobalTheory.Fon.cyclotomicFrobeniusPowerSeries_X]) (by rw [h0]; simp)
  refine ⟨?_, ?_⟩
  · rintro g i ζ _ j a h hj rfl f
    rw [lev_eq_evL, lev_eq_evL, hc'] at *
    change evL W i ζ (W.γ₀ g (f i)) = _
    rw [hγ]
    exact ev_gam H (hp ▸ h.pow_eq_one) _ (hv _ j a hj) (evL_X W i ⟨j, h⟩)
      (evL_X W i (root_pow PD.hp ⟨j, h⟩ a)) (f i)
  · rintro i ζ ⟨j, h⟩ f
    rw [lev_eq_evL, lev_eq_evL]
    change evL W i ζ (W.φ₀ (f (i - 1))) = _
    have := ev_gam H (hp ▸ h.pow_eq_one) (l : ℤ_[l]) (a := l) (by simp) (evL_X W i ⟨j, h⟩)
      (evL_X W (i - 1) (root_pow PD.hp ⟨j, h⟩ l)) (f (i - 1))
    rw [map_natCast] at this
    rw [hφ, hp]
    exact this
end Generic
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) (F : LocFon l P AI H)
  {K : FinExt l} {s : ℕ} {LL : FinExt l} (h : Good K s LL)
theorem levLaws : LevLaws (H.W K s LL h) := by
  obtain ⟨c, hc⟩ := exists_padic_char (GamL H h)
  obtain ⟨_, _, hl0, hlu, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  refine levLaws_of _ (P.PD_p K) (fun g => (c g : ℤ_[l])) hc (fun g => ?_) (dvd_of_le_v P) ?_
  · have h0 : (H.W K s LL h).φ₀ X = (1 + X) ^ l - 1 := by
      rw [(H.W K s LL h).φ₀_X, (H.W K s LL h).q₀_def, P.PD_p]
    exact (GlobalTheory.Cyc.act_unique l ↥(OL LL) hl0 hlu ((H.W K s LL h).γ₀ g) (H.W K s LL h).φ₀ (c g) h0
      ((H.W K s LL h).γ₀_comm _) ((H.W K s LL h).γ₀_X _).1
      (((H.W K s LL h).γ₀_X _).2.trans (hc g).symm)).2.trans (GlobalTheory.Cyc.act_eq_gam _ _ _)
  · convert evLaw_integers P LL using 1
    exact Algebra.algebra_ext _ _ fun r => PowerSeries.algebraMap_apply
theorem laws : Laws H F h := by
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  exact ⟨levLaws H h, ⟨fun e => GlobalTheory.TorsionBoundCompare.ioE_φ _ Subtype.val_injective e,
    fun g e => GlobalTheory.TorsionBoundCompare.ioE_γ _ Subtype.val_injective g e⟩,
    GlobalTheory.TrivCrys.isCrys_lat_of_trivial _ (H.W K s LL h).one_triv⟩
set_option maxHeartbeats 1000000 in

example : (LatL H F h (laws H F h)).N (H.W K s LL h).one = (H.W K s LL h).N (H.W K s LL h).one :=
  latL_N H F h _ (laws H F h).one
set_option maxHeartbeats 1000000 in

example (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) :
    (EtL H F h (laws H F h)).φD T = (H.W K s LL h).φD T ∧ (ClL H F h (laws H F h)).cl T = (H.W K s LL h).cl T :=
  ⟨rfl, rfl⟩
end Holds
end GlobalTheory.NL


