-- Prove2me | Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:10:52.173651+00:00
-- url     : https://prove2.me/theorems/bccbea30-090b-503d-84d1-936364382041
-- title:
--   Small Points Substitution Alg Hom Single Point
-- statement:
--   Definitions and structural lemmas for Small Points Substitution Alg Hom Single Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SmallPointsSubstitutionAlgHomSinglePoint.lean

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModule
import Definitions.hex_50.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RegularSectionIntegralGermUniqueScale
import Definitions.hex_09.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPref
import Definitions.hex_2a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TruncationFramesLocalSeries
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_36.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_mul
import Theorems.hex_0d.hex_fa.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_one
import Theorems.hex_5e.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psTrunc_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_6f.hex_63.Thm_GlobalTheory_FrameBiextId_psJet_zero
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_0e.hex_11.Thm_GlobalTheory_PlaceInt_FormalPts_act_addV
import Theorems.hex_2d.hex_a1.Thm_GlobalTheory_PlaceInt_FormalPts_addV_assoc
import Theorems.hex_0e.hex_38.Thm_GlobalTheory_PlaceInt_FormalPts_addV_comm
import Theorems.hex_a1.hex_96.Thm_GlobalTheory_PlaceInt_FormalPts_addV_neg_actV
import Theorems.hex_a0.hex_30.Thm_GlobalTheory_PlaceInt_FormalPts_addV_zero
import Theorems.hex_70.hex_93.Thm_GlobalTheory_PlaceInt_FormalPts_small_evV
import Theorems.hex_ec.hex_c3.Thm_GlobalTheory_PlaceInt_FormalPts_small_one
import Theorems.hex_da.hex_39.Thm_GlobalTheory_PlaceInt_FormalPts_small_two
import Theorems.hex_49.hex_75.Thm_GlobalTheory_PlaceInt_FormalPts_zero_addV
import Theorems.hex_8d.hex_81.Thm_GlobalTheory_PlaceInt_constantCoeff_evC_mem
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_PlaceInt_evC_eq_algHom
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_PlaceInt_exists_algHom_evC
import Theorems.hex_c7.hex_f2.Thm_GlobalTheory_RegularGerm_psJet_smul
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ce.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_sub
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Alg
variable {Γ Γ' U U' : Type*} [CommGroup Γ] [CommGroup Γ'] [CommGroup U] [CommGroup U']
def c3 (q : Γ → U) (x y z : Γ) : U := q (x * y * z) * q x * q y * q z / (q (x * y) * q (x * z) * q (y * z))
def quadT (p₁ p₂ : Γ → Γ → Γ → U) (w : Γ → Γ) (x y : Γ) : U :=
  p₁ x y (w (x * y)) * p₂ x (w x) (w y) * p₂ y (w x) (w y)
def quadQ (p₁ p₂ : Γ → Γ → Γ → U) (w : Γ → Γ) (x y z : Γ) : U :=
  quadT p₁ p₂ w (x * y) z / (quadT p₁ p₂ w x z * quadT p₁ p₂ w y z) * p₁ x y (w z) * p₂ z (w x) (w y)
def quadN (p₁ p₂ : Γ → Γ → Γ → U) (w : Γ → Γ) (x : Γ) : U := p₂ x⁻¹ (w x) (w x)⁻¹ / p₁ x x⁻¹ (w x)
def LiftLaws (θ : Γ → Γ → Γ → U) (ρ φ : Γ → U) (w : Γ → Γ) (a : Γ) (k : ℕ) : Prop :=
  (∀ x, ∏ j ∈ Finset.range k, φ (a ^ j * x) = 1) ∧
  φ 1 * φ a⁻¹ * (ρ a / ρ a⁻¹ * quadN θ θ w a) ^ k = 1 ∧
  ∀ x y, φ (x * y) * φ 1 * (c3 ρ x y a / ρ 1 * quadQ θ θ w x y a) ^ k = φ x * φ y
end Alg
section Jet
variable {V : Type} [CommRing V]
def jetA (κ : Type) [Fintype κ] [DecidableEq κ] (m : ℕ) : MvPowerSeries κ V →ₐ[V] Jet V κ m where
  toFun := psJet m
  map_one' := FBIdJet.psJet_one m
  map_mul' := FBIdJet.psJet_mul m
  map_zero' := FrameBiextId.psJet_zero m
  map_add' f g := by simp only [psJet, FBIdJet.psTrunc_eq, map_add]
  commutes' c := by
    have := RegularGerm.psJet_smul (κ := κ) m c 1
    rw [FBIdJet.psJet_one, _root_.mul_one] at this
    rw [Algebra.algebraMap_eq_smul_one, this]
variable (V) in

abbrev limO (d n : ℕ) : Over (Sp V) := overAt (𝟙 (Sp V)) (PS V n d)
def IsLimit {G : Over (Sp V)} {d : ℕ} (x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ G) (X : limO V d 1 ⟶ G) : Prop :=
  ∀ m, Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetA (Fin 1 × Fin d) m) ≫ X = x m
end Jet
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
def Sm (_B : FB V d O) (n : ℕ) : Type := {x : Pt V n d // SmallPt x}
variable {B : FB V d O} {l m n : ℕ}
instance : CommGroup (Sm B n) :=
  { mul := fun x y => ⟨addV B.G.F x.1 y.1, fun i => small_evV _ (small_two x.2 y.2) _ (B.G.const i)⟩
    one := ⟨0, fun i => by simp⟩
    inv := fun x => ⟨compV (B.A.act (-1)) x.1, fun i => small_evV _ (small_one x.2) _ (B.A.const _ i)⟩
    mul_assoc := fun x y z => Subtype.ext (addV_assoc B.G x.2 y.2 z.2)
    one_mul := fun x => Subtype.ext (zero_addV B.G x.2)
    mul_one := fun x => Subtype.ext (addV_zero B.G x.2)
    mul_comm := fun x y => Subtype.ext (addV_comm B.G x.2 y.2)
    inv_mul_cancel := fun x => Subtype.ext ((addV_comm B.G
      (fun i => small_evV _ (small_one x.2) _ (B.A.const _ i)) x.2).trans (addV_neg_actV B.A x.2)) }
variable (B) in

def Sm.act (o : O) : Sm B n →* Sm B n :=
  MonoidHom.mk' (fun x => ⟨compV (B.A.act o) x.1, fun i => small_evV _ (small_one x.2) _ (B.A.const _ i)⟩)
    fun x y => Subtype.ext (act_addV B.A o x.2 y.2)
variable (B) in

def Sm.gen (j : Fin n) : Sm B n := ⟨pt V d j, fun i => by simp [pt]⟩
variable (B) in

def Sm.const (α : Fin d → V) (hα : Small α) : Sm B n := ⟨cpt α, fun i => by simpa [cpt] using hα i⟩
def evA (a : Fin m → Sm B n) : PS V m d →ₐ[V] PS V n d :=
  (exists_algHom_evC (fun p : Fin m × Fin d => (a p.1).1 p.2) (fun p => (a p.1).2 p.2)).choose
theorem evA_X (a : Fin m → Sm B n) (p : Fin m × Fin d) : evA a (MvPowerSeries.X p) = (a p.1).1 p.2 := (exists_algHom_evC (fun p : Fin m × Fin d => (a p.1).1 p.2) (fun p => (a p.1).2 p.2)).choose_spec p
theorem evA_apply (a : Fin m → Sm B n) (f : PS V m d) : evA a f = evV (fun j => (a j).1) f := (evC_eq_algHom (fun p : Fin m × Fin d => (a p.1).1 p.2) (fun p => (a p.1).2 p.2) (evA a) (evA_X a) f).symm
theorem smallPointsSubstitutionAlgHom_two_points (x y : Sm B n) (f : PS V 2 d) : evA ![x, y] f = evV ![x.1, y.1] f := by
  rw [evA_apply]
  exact congrArg (evV · f) (funext fun j => by fin_cases j <;> rfl)
def Sm.subFun (b : Fin m → Sm B n) (x : Sm B m) : Sm B n :=
  ⟨fun i => evA b (x.1 i), fun i =>
    (congrArg (fun q => MvPowerSeries.constantCoeff q ∈ maximalIdeal V) (evA_apply b (x.1 i))).mpr
      (constantCoeff_evC_mem (fun p : Fin m × Fin d => (b p.1).1 p.2) (fun p => (b p.1).2 p.2) _ (x.2 i))⟩
theorem evA_evA' (b : Fin m → Sm B n) (a : Fin l → Sm B m) (f : PS V l d) :
    evA b (evA a f) = evA (fun j => Sm.subFun b (a j)) f := by
  rw [evA_apply (fun j => Sm.subFun b (a j))]
  exact (evC_eq_algHom (fun p : Fin l × Fin d => (Sm.subFun b (a p.1)).1 p.2) (fun p => (Sm.subFun b (a p.1)).2 p.2)
    ((evA b).comp (evA a)) (fun p => by rw [AlgHom.comp_apply, evA_X]; rfl) f).symm
def Sm.sub (b : Fin m → Sm B n) : Sm B m →* Sm B n :=
  MonoidHom.mk' (Sm.subFun b) fun x y => Subtype.ext (funext fun i => by
    show evA b (evV ![x.1, y.1] (B.G.F i)) = evV ![(Sm.subFun b x).1, (Sm.subFun b y).1] (B.G.F i)
    rw [← smallPointsSubstitutionAlgHom_two_points, ← smallPointsSubstitutionAlgHom_two_points, evA_evA']
    exact congrArg (evA · (B.G.F i)) (funext fun j => by fin_cases j <;> rfl))
def evU (a : Fin m → Sm B n) : (PS V m d)ˣ →* (PS V n d)ˣ := Units.map (evA a : PS V m d →* PS V n d)
def u1 (f : (PS V 1 d)ˣ) (x : Sm B n) : (PS V n d)ˣ := evU ![x] f
def u2 (f : (PS V 2 d)ˣ) (x y : Sm B n) : (PS V n d)ˣ := evU ![x, y] f
def u3 (f : (PS V 3 d)ˣ) (x y z : Sm B n) : (PS V n d)ˣ := evU ![x, y, z] f
def ptOf {G : Over (Sp V)} (X : limO V d 1 ⟶ G) (a : Sm B n) : limO V d n ⟶ G :=
  Formalism.L2.Pj.homAt (𝟙 (Sp V)) (evA ![a]) ≫ X
end Small
end GlobalTheory.TransUnit


