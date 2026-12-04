-- Prove2me | Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:41:27.96491+00:00
-- url     : https://prove2.me/theorems/498d47d9-2116-549b-a8e5-408a1d92ac7d
-- title:
--   Eq Of Pow Eq One Of Norm Sub Lt
-- statement:
--   Definitions and structural lemmas for Eq Of Pow Eq One Of Norm Sub Lt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqOfPowEqOneOfNormSubLt.lean

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c5.hex_43.Thm_GlobalTheory_MemLoc_exists_frobenius_Kur
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_ac.hex_8f.Thm_GlobalTheory_Pst_monSt_actSt
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_fd.hex_16.Thm_GlobalTheory_Pst_phiSt_actSt
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
namespace GlobalTheory.Pst
section Unram
variable {l : ℕ} [Fact l.Prime]
variable (l) in

def frobUr : ↥(MaximalUnramifiedExtension l) →ₐ[ℚ_[l]] ↥(MaximalUnramifiedExtension l) := (GlobalTheory.MemLoc.exists_frobenius_Kur l).choose
def adjExt (x : Om l) : FinExt l :=
  ⟨IntermediateField.adjoin ℚ_[l] {x},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
theorem mem_adjExt (x : Om l) : x ∈ (adjExt x).1 := IntermediateField.mem_adjoin_simple_self _ x
def supExt (K K' : FinExt l) : FinExt l :=
  ⟨K.1 ⊔ K'.1, haveI := K.2; haveI := K'.2; IntermediateField.finiteDimensional_sup _ _⟩
def mapExt (g : GQ l) (K : FinExt l) : FinExt l :=
  ⟨K.1.map (g : Om l →ₐ[ℚ_[l]] Om l),
    haveI := K.2; (K.1.equivMap (g : Om l →ₐ[ℚ_[l]] Om l)).toLinearEquiv.finiteDimensional⟩
theorem mem_GK {K : FinExt l} {g : GQ l} : g ∈ GK K ↔ ∀ x ∈ K.1, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff _ _
theorem conj_mem_GK {K : FinExt l} {g h : GQ l} (hh : h ∈ GK (mapExt g K)) : g⁻¹ * h * g ∈ GK K := by
  rw [mem_GK] at hh ⊢
  intro x hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hh (g x) ⟨x, hx, rfl⟩, ← AlgEquiv.mul_apply,
    inv_mul_cancel, AlgEquiv.one_apply]
variable (P : LocPrime l)
theorem actSt_algebraMap (g : GQ l) (c c' : ↥(MaximalUnramifiedExtension l)) (h : g (c : Om l) = (c' : Om l)) :
    actSt P g (algebraMap ↥(MaximalUnramifiedExtension l) (Bst P) c) = algebraMap ↥(MaximalUnramifiedExtension l) (Bst P) c' := by
  rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, actSt_C, P.actQ_Kur g c c' h]
end Unram
section Dst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
def onB : End ℚ_[l] (Bst P) →+* End LL (V ⊗[ℚ_[l]] Bst P) where
  toFun f := AlgebraTensorModule.map LinearMap.id f
  map_one' := by ext; simp
  map_mul' f g := by ext; simp
  map_zero' := by ext; simp
  map_add' f g := by ext; simp [tmul_add]
def phiV : End LL (V ⊗[ℚ_[l]] Bst P) := onB P LL V (phiSt P).toLinearMap
def monV : End LL (V ⊗[ℚ_[l]] Bst P) := onB P LL V (monSt P)
def mulV : ↥(MaximalUnramifiedExtension l) →+* End LL (V ⊗[ℚ_[l]] Bst P) :=
  (onB P LL V).comp (((Algebra.lmul ℚ_[l] (Bst P) : Bst P →ₐ[ℚ_[l]] End ℚ_[l] (Bst P)) :
    Bst P →+* End ℚ_[l] (Bst P)).comp (algebraMap ↥(MaximalUnramifiedExtension l) (Bst P)))
def crisIncl : V ⊗[ℚ_[l]] P.R.B →ₗ[LL] V ⊗[ℚ_[l]] Bst P :=
  AlgebraTensorModule.map LinearMap.id (CAlgHom : P.R.B →ₐ[ℚ_[l]] Bst P).toLinearMap
variable {LL V}
@[simp] theorem onB_tmul (f : End ℚ_[l] (Bst P)) (v : V) (b : Bst P) :
    onB P LL V f (v ⊗ₜ b) = v ⊗ₜ f b := rfl
@[simp] theorem phiV_tmul (v : V) (b : Bst P) : phiV P LL V (v ⊗ₜ b) = v ⊗ₜ phiSt P b := rfl
@[simp] theorem monV_tmul (v : V) (b : Bst P) : monV P LL V (v ⊗ₜ b) = v ⊗ₜ monSt P b := rfl
@[simp] theorem mulV_tmul (c : ↥(MaximalUnramifiedExtension l)) (v : V) (b : Bst P) :
    mulV P LL V c (v ⊗ₜ b) = v ⊗ₜ (algebraMap ↥(MaximalUnramifiedExtension l) (Bst P) c * b) := rfl
@[simp] theorem crisIncl_tmul (v : V) (b : P.R.B) : crisIncl P LL V (v ⊗ₜ b) = v ⊗ₜ C b := rfl
theorem end_ext {f g : End LL (V ⊗[ℚ_[l]] Bst P)} (h : ∀ v b, f (v ⊗ₜ b) = g (v ⊗ₜ b)) : f = g :=
  AlgebraTensorModule.ext h
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
def stRep : Representation LL ↥(GK K) (V ⊗[ℚ_[l]] Bst P) where
  toFun g := AlgebraTensorModule.map (ρ g) (actSt P (g : GQ l)).toLinearMap
  map_one' := by ext; simp
  map_mul' g h := end_ext P fun v b => by simp [AlgHom.mul_apply]
@[simp] theorem stRep_tmul (g : ↥(GK K)) (v : V) (b : Bst P) :
    stRep P ρ g (v ⊗ₜ b) = ρ g v ⊗ₜ actSt P (g : GQ l) b := rfl
theorem phiV_stRep (g : ↥(GK K)) : phiV P LL V * stRep P ρ g = stRep P ρ g * phiV P LL V :=
  end_ext P fun v b => by simp only [End.mul_apply, phiV_tmul, stRep_tmul, phiSt_actSt]
theorem monV_stRep (g : ↥(GK K)) : monV P LL V * stRep P ρ g = stRep P ρ g * monV P LL V :=
  end_ext P fun v b => by simp only [End.mul_apply, monV_tmul, stRep_tmul, monSt_actSt]
theorem stRep_mulV (g : ↥(GK K)) (c c' : ↥(MaximalUnramifiedExtension l)) (h : (g : GQ l) (c : Om l) = (c' : Om l)) :
    stRep P ρ g * mulV P LL V c = mulV P LL V c' * stRep P ρ g :=
  end_ext P fun v b => by
    simp only [End.mul_apply, stRep_tmul, mulV_tmul, map_mul, actSt_algebraMap P _ c c' h]
def Dst : Submodule LL (V ⊗[ℚ_[l]] Bst P) := ⨅ g, LinearMap.ker (stRep P ρ g - LinearMap.id)
theorem mem_Dst {x : V ⊗[ℚ_[l]] Bst P} : x ∈ Dst P ρ ↔ ∀ g, stRep P ρ g x = x := by
  simp [Dst, sub_eq_zero]
def IsSst : Prop := finrank LL ↥(Dst P ρ) = finrank ℚ_[l] ↥(K0 K) * finrank LL V
abbrev resTo {K' : FinExt l} (h : K.1 ≤ K'.1) : Representation LL ↥(GK K') V :=
  ρ.comp (Subgroup.inclusion (GK_le h))
theorem mem_Dst_resTo {K' : FinExt l} (h : K.1 ≤ K'.1) {x : V ⊗[ℚ_[l]] Bst P} :
    x ∈ Dst P (resTo ρ h) ↔ ∀ g : ↥(GK K), (g : GQ l) ∈ GK K' → stRep P ρ g x = x := by
  rw [mem_Dst]
  exact ⟨fun hx g hg => hx ⟨g, hg⟩, fun hx g => hx ⟨g, GK_le h g.2⟩ g.2⟩
def Dpst : Submodule LL (V ⊗[ℚ_[l]] Bst P) where
  carrier := {x | ∃ (K' : FinExt l) (h : K.1 ≤ K'.1), x ∈ Dst P (resTo ρ h)}
  zero_mem' := ⟨K, le_rfl, zero_mem _⟩
  add_mem' := by
    rintro x y ⟨K₁, h₁, hx⟩ ⟨K₂, h₂, hy⟩
    rw [mem_Dst_resTo] at hx hy
    refine ⟨supExt K₁ K₂, h₁.trans le_sup_left, (mem_Dst_resTo P ρ _).mpr fun g hg => ?_⟩
    rw [map_add, hx g (GK_le (K' := supExt K₁ K₂) le_sup_left hg),
      hy g (GK_le (K' := supExt K₁ K₂) le_sup_right hg)]
  smul_mem' := by
    rintro c x ⟨K₁, h₁, hx⟩
    exact ⟨K₁, h₁, Submodule.smul_mem _ c hx⟩
theorem mem_Dpst {x : V ⊗[ℚ_[l]] Bst P} : x ∈ Dpst P ρ ↔
    ∃ K' : FinExt l, ∀ g : ↥(GK K), (g : GQ l) ∈ GK K' → stRep P ρ g x = x := by
  constructor
  · rintro ⟨K', h, hx⟩
    exact ⟨K', (mem_Dst_resTo P ρ h).mp hx⟩
  · rintro ⟨K', hx⟩
    exact ⟨supExt K K', le_sup_left, (mem_Dst_resTo P ρ _).mpr fun g hg =>
      hx g (GK_le (K' := supExt K K') le_sup_right hg)⟩
theorem mem_Dpst_of_commute {T : End LL (V ⊗[ℚ_[l]] Bst P)}
    (hT : ∀ g, T * stRep P ρ g = stRep P ρ g * T) (x : V ⊗[ℚ_[l]] Bst P) (hx : x ∈ Dpst P ρ) :
    T x ∈ Dpst P ρ := by
  obtain ⟨K', hx⟩ := (mem_Dpst P ρ).mp hx
  refine (mem_Dpst P ρ).mpr ⟨K', fun g hg => ?_⟩
  rw [← End.mul_apply, ← hT, End.mul_apply, hx g hg]
theorem stRep_mem_Dpst (g : ↥(GK K)) (x : V ⊗[ℚ_[l]] Bst P) (hx : x ∈ Dpst P ρ) :
    stRep P ρ g x ∈ Dpst P ρ := by
  obtain ⟨K', hx⟩ := (mem_Dpst P ρ).mp hx
  refine (mem_Dpst P ρ).mpr ⟨mapExt g K', fun h hh => ?_⟩
  have := congrArg (stRep P ρ g) (hx (g⁻¹ * h * g) (conj_mem_GK hh))
  rwa [← End.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul,
    End.mul_apply] at this
theorem mulV_mem_Dpst (c : ↥(MaximalUnramifiedExtension l)) (x : V ⊗[ℚ_[l]] Bst P) (hx : x ∈ Dpst P ρ) :
    mulV P LL V c x ∈ Dpst P ρ := by
  obtain ⟨K', hx⟩ := (mem_Dpst P ρ).mp hx
  refine (mem_Dpst P ρ).mpr ⟨supExt K' (adjExt (c : Om l)), fun g hg => ?_⟩
  have h1 : (g : GQ l) (c : Om l) = c :=
    mem_GK.mp (GK_le (K := adjExt (c : Om l)) le_sup_right hg) _ (mem_adjExt _)
  rw [← End.mul_apply, stRep_mulV P ρ g c c h1, End.mul_apply, hx g (GK_le (K := K') le_sup_left hg)]
def phiD : End LL ↥(Dpst P ρ) := (phiV P LL V).restrict (mem_Dpst_of_commute P ρ (phiV_stRep P ρ))
def monD : End LL ↥(Dpst P ρ) := (monV P LL V).restrict (mem_Dpst_of_commute P ρ (monV_stRep P ρ))
def actD : Representation LL ↥(GK K) ↥(Dpst P ρ) where
  toFun g := (stRep P ρ g).restrict (stRep_mem_Dpst P ρ g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp)
def mulD : ↥(MaximalUnramifiedExtension l) →+* End LL ↥(Dpst P ρ) where
  toFun c := (mulV P LL V c).restrict (mulV_mem_Dpst P ρ c)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp)
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' g h := LinearMap.ext fun x => Subtype.ext (by simp)
@[simp] theorem coe_phiD (x : ↥(Dpst P ρ)) : (phiD P ρ x : V ⊗[ℚ_[l]] Bst P) = phiV P LL V x := rfl
@[simp] theorem coe_monD (x : ↥(Dpst P ρ)) : (monD P ρ x : V ⊗[ℚ_[l]] Bst P) = monV P LL V x := rfl
@[simp] theorem coe_actD (g : ↥(GK K)) (x : ↥(Dpst P ρ)) :
    (actD P ρ g x : V ⊗[ℚ_[l]] Bst P) = stRep P ρ g x := rfl
@[simp] theorem coe_mulD (c : ↥(MaximalUnramifiedExtension l)) (x : ↥(Dpst P ρ)) :
    (mulD P ρ c x : V ⊗[ℚ_[l]] Bst P) = mulV P LL V c x := rfl
def DpstUr : Type := ↥(Dpst P ρ)
instance : AddCommGroup (DpstUr P ρ) := inferInstanceAs (AddCommGroup ↥(Dpst P ρ))
instance : Module ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) := Module.compHom ↥(Dpst P ρ) (mulD P ρ)
def toUr : ↥(Dpst P ρ) ≃+ DpstUr P ρ := AddEquiv.refl _
def urEnd (T : End LL ↥(Dpst P ρ)) (hT : ∀ c, T * mulD P ρ c = mulD P ρ c * T) :
    End ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) where
  toFun x := toUr P ρ (T ((toUr P ρ).symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := LinearMap.congr_fun (hT c) x
def IsPst : Prop := Module.rank ↥(MaximalUnramifiedExtension l) (DpstUr P ρ) = Module.rank ℚ_[l] V
variable [FiniteDimensional ℚ_[l] V]
variable {P ρ}
end Dst
end GlobalTheory.Pst


