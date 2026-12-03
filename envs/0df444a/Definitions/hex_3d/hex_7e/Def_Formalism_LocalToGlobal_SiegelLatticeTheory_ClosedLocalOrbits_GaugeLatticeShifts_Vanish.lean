-- Prove2me | Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:50:13.888821+00:00
-- url     : https://prove2.me/theorems/3d7e90e4-9b23-5254-ba83-f36896a7bcd6
-- title:
--   Vanish
-- statement:
--   Definitions and structural lemmas for Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/Vanish.lean

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1a.hex_82.Thm_Formalism_L2_SG_Pf_nlamPf_inv
import Theorems.hex_b2.hex_49.Thm_Formalism_L2_SG_Pf_nlamPf_mul
import Theorems.hex_0c.hex_c5.Thm_Formalism_L2_SG_TermDef_one_mem_NLam
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.TermOp.Vanish
section Core
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def IsSF (S : Set G) (Ω : Set G) : Prop :=
  MeasurableSet Ω ∧ (∀ x, ∃ s ∈ S, s * x ∈ Ω) ∧ ∀ x ∈ Ω, ∀ s ∈ S, s * x ∈ Ω → s = 1
end Core
section RO
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
theorem ratLink_mul {x y : X.B.I.GA} {m n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x m)
    (hy : RatLink X y n) : RatLink X (x * y) (m * n) := by
  obtain ⟨M, hM, h1, h2, h3⟩ := hx
  obtain ⟨N, hN, g1, g2, g3⟩ := hy
  refine ⟨M * N, Subgroup.mul_mem _ hM hN, fun v => ?_, ?_, fun z => ?_⟩
  · have hdet : IsUnit (X.B.I.P v).det := (Matrix.isUnit_iff_isUnit_det _).mp (X.B.I.P_unit v)
    have e : uMat ((x * y).1 v) = uMat (x.1 v) * uMat (y.1 v) := rfl
    rw [e, h1, g1, Units.val_mul, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  · have e : X.B.I.fmat (x * y).2 = X.B.I.fmat x.2 * X.B.I.fmat y.2 := rfl
    rw [e, h2, g2, Units.val_mul, Matrix.map_mul]
  · have e : (m * n) z = m (n z) := rfl
    rw [e, h3, g3, Units.val_mul, Matrix.mulVec_mulVec]
theorem ratLink_inv {x : X.B.I.GA} {m : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x m) :
    RatLink X x⁻¹ m⁻¹ := by
  obtain ⟨M, hM, h1, h2, h3⟩ := hx
  refine ⟨M⁻¹, Subgroup.inv_mem _ hM, fun v => ?_, ?_, fun z => ?_⟩
  · have hdet : IsUnit (X.B.I.P v).det := (Matrix.isUnit_iff_isUnit_det _).mp (X.B.I.P_unit v)
    have e : uMat (x⁻¹.1 v) = (uMat (x.1 v))⁻¹ := Matrix.coe_units_inv _
    rw [e]
    apply Matrix.inv_eq_left_inv
    rw [h1]
    simp only [Matrix.mul_assoc]
    have hMM : ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) *
        (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hdet, ← Matrix.mul_assoc _ _ (X.B.I.P v), hMM, Matrix.one_mul, Matrix.nonsing_inv_mul _ hdet]
  · have e : X.B.I.fmat x⁻¹.2 = (X.B.I.fmat x.2)⁻¹ := Matrix.coe_units_inv _
    rw [e]
    apply Matrix.inv_eq_left_inv
    rw [h2, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  · have e : m (m⁻¹ z) = z := m.apply_symm_apply z
    have h := h3 (m⁻¹ z)
    rw [e] at h
    rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
variable {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
def ROsub (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : Subgroup X.B.I.Ginf where
  carrier := ROset X F0 F0' Λ Λ' γ
  one_mem' := ⟨1, 1, ratLink_one X, rfl, Formalism.L2.SG.TermDef.one_mem_NLam Λ _, by
    simpa using Formalism.L2.SG.TermDef.one_mem_NLam Λ' (lf D F0')⟩
  mul_mem' := by
    rintro _ _ ⟨x, n, hx, rfl, hn, hn'⟩ ⟨y, m, hy, rfl, hm, hm'⟩
    refine ⟨x * y, n * m, ratLink_mul X hx hy, rfl, Formalism.L2.SG.Pf.nlamPf_mul hn hm, ?_⟩
    have e : γ⁻¹ * (n * m) * γ = (γ⁻¹ * n * γ) * (γ⁻¹ * m * γ) := by group
    rw [e]
    exact Formalism.L2.SG.Pf.nlamPf_mul hn' hm'
  inv_mem' := by
    rintro _ ⟨x, n, hx, rfl, hn, hn'⟩
    refine ⟨x⁻¹, n⁻¹, ratLink_inv X hx, rfl, Formalism.L2.SG.Pf.nlamPf_inv hn, ?_⟩
    have e : γ⁻¹ * n⁻¹ * γ = (γ⁻¹ * n * γ)⁻¹ := by group
    rw [e]
    exact Formalism.L2.SG.Pf.nlamPf_inv hn'
end RO
section Indep
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
def NLamNinf : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (x : X.B.I.GA)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), RatLink X x n → n ∈ NLam Λ (lf D (X.Fu u)) → x.1 ∈ X.NinfU u
def ChiTrivialC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V),
    Λ ∈ Y.what₂ u → Λ' ∈ Y.what₂ u' → ∀ p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ',
      ∀ s ∈ ROset X (X.Fu u) (X.Fu u') Λ Λ' p.1.2, X.psiInfU u s = X.psiInfU u' (p.1.1.1⁻¹ * s * p.1.1.1)
end Indep
section Amp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)
variable {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
  {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
end Amp
section AmpC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
def RatPt : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT →
    ∃ x : X.B.I.GA, RatLink X x n
def NLamNfin : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (x : X.B.I.GA)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), RatLink X x n → n ∈ NLam Λ (lf D (X.Fu u)) → x.2 ∈ X.NfinU u
def NilradicalConjLevel : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word) (ρ : (Y.cs u).Cl) (x : X.B.I.GA)
    (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), n ∈ NLam ((Y.cs u).lamOf ρ) (lf D (X.Fu u)) → RatLink X x n →
    (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * x.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) ∈ X.K2 ∧
    X.chi2 ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * x.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)) =
      X.psiFinU u x.2 ∧
    ∀ k ∈ X.K2,
      chiN X ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * x.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u) * k) =
          X.psiFinU u x.2 * chiN X k ∧
      chiN X (k * ((((Y.cs u).h ρ : X.B.I.Gf) * X.xu u)⁻¹ * x.2 * (((Y.cs u).h ρ : X.B.I.Gf) * X.xu u))) =
          chiN X k * X.psiFinU u x.2
end AmpC
section LemV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
def AvgCore : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (R Γ : Subgroup G) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (χ : G → ℂ) (f : G → V) (Ω : Set G),
    IsClosed (R : Set G) → Γ ≤ R → DiscreteTopology Γ →
    (∃ K : Set G, IsCompact K ∧ ∀ r ∈ R, ∃ s ∈ Γ, s * r ∈ K) →
    ContinuousOn χ R → (∀ r ∈ R, ∀ r' ∈ R, χ (r * r') = χ r * χ r') → (∀ s ∈ Γ, χ s = 1) →
    (∃ r ∈ R, χ r ≠ 1) → (∀ r ∈ R, ∀ x, f (r * x) = χ r • f x) →
    IsSF (Γ : Set G) Ω → ∫ x in Ω, f x ∂μ = 0
def GinfUnimod : Prop := ∀ I : Formalism.MainNotions.S.AutInst, (Formalism.L2.SG.ProjRows.muInf I).IsMulRightInvariant
def PsiInfChar : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word),
    (1 : X.B.I.Ginf) ∈ X.NinfU u ∧ (∀ s ∈ X.NinfU u, ∀ t ∈ X.NinfU u, s * t ∈ X.NinfU u ∧
      X.psiInfU u (s * t) = X.psiInfU u s * X.psiInfU u t) ∧ ∀ s ∈ X.NinfU u, s⁻¹ ∈ X.NinfU u
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word} {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
def Rset (t : GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') : Set X.B.I.Ginf :=
  {y | y ∈ X.NinfU u ∧ t.pt.1⁻¹ * y * t.pt.1 ∈ X.NinfU u'}
def Rsub (hG : PsiInfChar) (t : GTerm X u u' (X.Fu u) (X.Fu u') what₂ rows') : Subgroup X.B.I.Ginf where
  carrier := Rset t
  one_mem' := ⟨(hG D X u).1, by simpa using (hG D X u').1⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨((hG D X u).2.1 a ha b hb).1, ?_⟩
    have e : t.pt.1⁻¹ * (a * b) * t.pt.1 = (t.pt.1⁻¹ * a * t.pt.1) * (t.pt.1⁻¹ * b * t.pt.1) := by group
    rw [e]
    exact ((hG D X u').2.1 _ ha' _ hb').1
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(hG D X u).2.2 a ha, ?_⟩
    have e : t.pt.1⁻¹ * a⁻¹ * t.pt.1 = (t.pt.1⁻¹ * a * t.pt.1)⁻¹ := by group
    rw [e]
    exact (hG D X u').2.2 _ ha'
def RClosedC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')), IsClosed (Rset t)
def RODiscreteC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')),
    DiscreteTopology (ROsub X (X.Fu u) (X.Fu u') t.lam t.lam' t.lin)
def RCocompactC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')),
    ∃ K : Set X.B.I.Ginf, IsCompact K ∧ ∀ r ∈ Rset t, ∃ s ∈ ROinf t, s * r ∈ K
def NonRelCharC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word)
    (t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')), ¬ t.relevant →
    ∃ r ∈ Rset t, X.psiInfU u r ≠ X.psiInfU u' (t.pt.1⁻¹ * r * t.pt.1)
end LemV
section Chi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
def ColPass : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V),
    Λ ∈ Y.what₂ u → Λ' ∈ Y.what₂ u' → ∀ p : GCar X u u' (X.Fu u) (X.Fu u') Λ Λ',
      ∃ (ρ : (Y.cs u).Cl) (ρ' : (Y.cs u').Cl), (Y.cs u).lamOf ρ = Λ ∧ (Y.cs u').lamOf ρ' = Λ' ∧
        kOf X u u' ((Y.cs u).h ρ : X.B.I.Gf) ((Y.cs u').h ρ' : X.B.I.Gf) p.1.1 ∈ X.K2
end Chi
section Leaf
open Formalism.L2.SG.Full
end Leaf
end Formalism.L2.SG.TermOp.Vanish


