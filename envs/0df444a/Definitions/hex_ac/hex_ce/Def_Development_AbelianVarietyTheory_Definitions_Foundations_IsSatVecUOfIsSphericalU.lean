-- Prove2me | Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:15:37.659651+00:00
-- url     : https://prove2.me/theorems/accef7d5-0a86-5fd4-ae36-874b451290a7
-- title:
--   Is Sat Vec UOf Is Spherical U
-- statement:
--   Definitions and structural lemmas for Is Sat Vec UOf Is Spherical U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ad.hex_1b.Thm_Formalism_UG_Final_TjMem
import Theorems.hex_ee.hex_ec.Thm_Formalism_UG_P_finite_support_cosets
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
namespace GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
section Hecke
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def heckeVec (ρ : Representation ℂ G V) (K : Subgroup G) (h : G → ℂ) (x : V) : V :=
  ∑ᶠ c : G ⧸ K, h c.out • ρ c.out x
variable {ρ : Representation ℂ G V} {K : Subgroup G} {h : G → ℂ} {x : V}
theorem finite_heckeVec (hK : IsCommensurated K) (hh : h ∈ Hecke ℂ K) (ρ : Representation ℂ G V) (x : V) :
    (Function.support fun c : G ⧸ K => h c.out • ρ c.out x).Finite :=
  (Formalism.UG.P.finite_support_cosets hK hh.2).subset fun c hc h0 => hc (by simp [h0])
theorem map_heckeVec (hK : IsCommensurated K) (hh : h ∈ Hecke ℂ K) {ρ' : Representation ℂ G W} (f : V →ₗ[ℂ] W)
    (hf : ∀ g y, f (ρ g y) = ρ' g (f y)) (x : V) : f (heckeVec ρ K h x) = heckeVec ρ' K h (f x) := by
  refine (f.toAddMonoidHom.map_finsum (finite_heckeVec hK hh ρ x)).trans (finsum_congr fun c => ?_)
  simp [hf]
end Hecke
def satEig (q n : ℕ) (B : Multiset ℂˣ) (j : ℕ) : ℂ :=
  (q : ℂ) ^ (((j : ℂ) * ((n : ℂ) - j)) / 2) * (B.map fun b : ℂˣ => (b : ℂ)).esymm j
section Linear
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (n) in

abbrev KGL : Subgroup (GL (Fin n) (w.adicCompletion E)) := GLint (Fin n) (Ov E w)
def IsSatVecGL (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (x : V) (B : Multiset ℂˣ) : Prop :=
  x ≠ 0 ∧ x ∈ fixed ρ (KGL w n) ∧ B.card = n ∧
    ∀ ϖ, IsUnifV E w ϖ → ∀ j ≤ n, heckeVec ρ (KGL w n) (Tj ℂ n (Ov E w) ϖ j) x = satEig (qV E w) n B j • x
def HasSatGL (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (B : Multiset ℂˣ) : Prop :=
  GlobalTheory.LGrp.IsSpherical ρ (KGL w n) ∧ ∀ x ∈ fixed ρ (KGL w n), x ≠ 0 → IsSatVecGL w ρ x B
variable {w}
theorem Tj_mem_hecke {ϖ : w.adicCompletion E} (h : IsUnifV E w ϖ) (j : ℕ) :
    Tj ℂ n (Ov E w) ϖ j ∈ Hecke ℂ (KGL w n) :=
  Final.TjMem _ _ ϖ ℂ n j fun h0 => by simp [IsUnifV, h0] at h
variable {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {x : V} {B B' : Multiset ℂˣ}
theorem IsSatVecGL.map (h : IsSatVecGL w ρ x B) {ρ' : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W}
    (f : V →ₗ[ℂ] W) (hf : ∀ g y, f (ρ g y) = ρ' g (f y)) (h0 : f x ≠ 0) : IsSatVecGL w ρ' (f x) B :=
  ⟨h0, GlobalTheory.LGrp.mem_fixed.2 fun k hk => by rw [← hf, GlobalTheory.LGrp.mem_fixed.1 h.2.1 k hk], h.2.2.1, fun ϖ hϖ j hj => by
    rw [← map_heckeVec (Final.GLintComm E w n) (Tj_mem_hecke hϖ j) f hf, h.2.2.2 ϖ hϖ j hj, map_smul]⟩
variable (w) in

def psSpaceGL (α : Fin n → ℂˣ) : Submodule ℂ (GL (Fin n) (w.adicCompletion E) → ℂ) where
  carrier := {φ | ∀ b g, IsUpperB E w b → φ (b * g) = chiDelta E w (fun i => (α i : ℂ)) b * φ g}
  add_mem' h h' b g hb := by simp [h b g hb, h' b g hb, mul_add]
  zero_mem' b g _ := by simp
  smul_mem' c φ h b g hb := by simp [h b g hb, mul_left_comm]
variable (w) in

def psFunGL (α : Fin n → ℂˣ) : Representation ℂ (GL (Fin n) (w.adicCompletion E)) (psSpaceGL w α) :=
  sub (rightReg ℂ _ ℂ) _ fun g φ h b y hb => by
    simpa [rightReg, LinearMap.funLeft, mul_assoc] using h b (y * g) hb
end Linear
section U
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def IsSatVecU (ϖ : L) (q : ℕ) (ρ : Representation ℂ (GU σ n) V) (x : V) (α : Fin (n / 2) → ℂˣ) : Prop :=
  x ≠ 0 ∧ x ∈ fixed ρ (KU σ n) ∧
    ∀ h ∈ Hecke ℂ (KU σ n), heckeVec ρ (KU σ n) h x = SatU ϖ q h (fun i => (α i : ℂ)) • x
def HasSatU (ϖ : L) (q : ℕ) (ρ : Representation ℂ (GU σ n) V) (α : Fin (n / 2) → ℂˣ) : Prop :=
  GlobalTheory.LGrp.IsSpherical ρ (KU σ n) ∧ ∀ x ∈ fixed ρ (KU σ n), x ≠ 0 → IsSatVecU ϖ q ρ x α
variable {ϖ ϖ' : L} {q : ℕ} {ρ : Representation ℂ (GU σ n) V} {x : V} {α : Fin (n / 2) → ℂˣ}
variable [CompleteSpace L]
variable (σ) in

def psSpaceU (q : ℕ) (α : Fin (n / 2) → ℂˣ) : Submodule ℂ (GU σ n → ℂ) where
  carrier := {φ | ∀ b g, IsBorelU b → φ (b * g) = chiDeltaU q (fun i => (α i : ℂ)) b * φ g}
  add_mem' h h' b g hb := by simp [h b g hb, h' b g hb, mul_add]
  zero_mem' b g _ := by simp
  smul_mem' c φ h b g hb := by simp [h b g hb, mul_left_comm]
variable (σ) in

def psFunU (q : ℕ) (α : Fin (n / 2) → ℂˣ) : Representation ℂ (GU σ n) (psSpaceU σ q α) :=
  sub (rightReg ℂ _ ℂ) _ fun g φ h b y hb => by
    simpa [rightReg, LinearMap.funLeft, mul_assoc] using h b (y * g) hb
end U
example (q : ℕ) (a b : ℂˣ) :
    satEig q 2 {a, b} 2 = a * b ∧ satEig q 2 {a, b} 1 = (q : ℂ) ^ (1 / 2 : ℂ) * (a + b) := by
  constructor
  · simp [satEig, Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one]
  · simp [satEig, Multiset.esymm, Multiset.powersetCard_one]; norm_num [add_comm]
example (a : ℂˣ) : GlobalTheory.LGrp.bcParam 3 (fun _ => a) = {a, a⁻¹, 1} := rfl
end GlobalTheory.LFun
end


