-- Prove2me | Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:19:32.818998+00:00
-- url     : https://prove2.me/theorems/96eb86eb-e473-5f38-b937-f0049a8392e0
-- title:
--   Is Place Model Place Map
-- statement:
--   Definitions and structural lemmas for Is Place Model Place Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsPlaceModelPlaceMap.lean

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4a.hex_7c.Thm_GlobalTheory_Member_isDetRoot_laws
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Det
variable {A : Type} [CommGroup A]
def detRoot (V : HSp D) (g : GA D V) : (AE D)ˣ := ((GlobalTheory.Member.isDetRoot_laws D V).1 g).choose
def detChar (V : HSp D) (χ : (AE D)ˣ →* A) (g : GA D V) : A := χ (detRoot V g)
@[simp] theorem detChar_one (V : HSp D) (g : GA D V) : detChar V (1 : (AE D)ˣ →* A) g = 1 := rfl
def twistBy (V : HSp D) (χ : (AE D)ˣ →* Circle) : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ) :=
  LinearMap.mulLeft ℂ fun g => ((detChar V χ g : Circle) : ℂ)
theorem twistBy_apply (V : HSp D) (χ : (AE D)ˣ →* Circle) (φ : GA D V → ℂ) (g : GA D V) :
    twistBy V χ φ g = ((detChar V χ g : Circle) : ℂ) * φ g := rfl
@[simp] theorem twistBy_one (V : HSp D) (φ : GA D V → ℂ) : twistBy V 1 φ = φ := by
  funext g; simp [twistBy_apply]
end Det
def idemAt (PP : Pl D.host.E) : AE D := Classical.epsilon fun e => IsIdemAt e PP
def idem (P : Finset (Pl D.host.E)) : AE D := ∑ PP ∈ P, idemAt PP
def SplitSet (P : Finset (Pl D.host.E)) : Prop := ∃ e : AE D, IsIdemSum e P
@[simp] theorem idem_empty : idem (∅ : Finset (Pl D.host.E)) = 0 := Finset.sum_empty
section Twist
variable {A : Type} [CommGroup A]
abbrev ResChars (D : D7) (A : Type) [CommGroup A] : Type := ∀ PP : Pl D.host.E, (kP PP)ˣ →* A
def IsResAt (χ : (AE D)ˣ →* A) (PP : Pl D.host.E) (c : (kP PP)ˣ →* A) : Prop :=
  ∀ x : (AE D)ˣ, (1 - idemAt PP) * (x : AE D) = 1 - idemAt PP →
    ∀ (hx : toEAf D (x : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (u : (kP PP)ˣ),
      resS D.host.F PP ⟨_, hx⟩ = u → χ x = c u
def UnramOutside (χ : (AE D)ˣ →* A) (Q : Finset (Pl D.host.E)) : Prop :=
  ∀ x : (AE D)ˣ, infPart D (x : AE D) = 1 → finPart D (x : AE D) ∈ intAE D → finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D →
    (idem Q + cA D (idem Q)) * (x : AE D) = idem Q + cA D (idem Q) → χ x = 1
structure Twist (D : D7) (A : Type) [CommGroup A] where
  Q : Finset (Pl D.host.E)
  chi : (AE D)ˣ →* A
  res : ResChars D A
structure Twist.Good (t : Twist D A) : Prop where
  isOpen : IsOpen (t.chi.ker : Set (AE D)ˣ)
  rat : ∀ x : D.host.Eˣ, t.chi (Units.map (incA D).toMonoidHom x) = 1
  real : ∀ a, t.chi (idF D a) = 1
  split : SplitSet t.Q
  unram : UnramOutside t.chi t.Q
  res : ∀ PP ∈ t.Q, IsResAt t.chi PP (t.res PP)
def Twist.triv (A : Type) [CommGroup A] (Q : Finset (Pl D.host.E)) : Twist D A := ⟨Q, 1, fun _ => 1⟩
def Twist.resC (t : Twist D Circle) : ResChars D ℂˣ := fun PP => Circle.toUnits.comp (t.res PP)
open Classical in

def Twist.locC (t : Twist D Circle) : ResChars D ℂˣ := fun PP => if PP ∈ t.Q then t.resC PP else 1
structure UnivTwist (D : D7) (C : Type) [AddCommGroup C] where
  del : Pl D.host.E → ((AE D)ˣ →* Multiplicative C)
  kap : ResChars D (Multiplicative C)
variable {C : Type} [AddCommGroup C]
def UnivTwist.Good (u : UnivTwist D C) (Q : Finset (Pl D.host.E)) : Prop :=
  SplitSet Q ∧ ∀ PP ∈ Q, (⟨{PP}, u.del PP, u.kap⟩ : Twist D (Multiplicative C)).Good
def UnivTwist.delQ (u : UnivTwist D C) (Q : Finset (Pl D.host.E)) : (AE D)ˣ →* Multiplicative (↥Q → C) where
  toFun x := Multiplicative.ofAdd fun PP => Multiplicative.toAdd (u.del PP.1 x)
  map_one' := by ext PP; simp
  map_mul' x y := by ext PP; simp
open Classical in

def UnivTwist.spec (u : UnivTwist D C) (Q : Finset (Pl D.host.E)) (χ : Multiplicative (↥Q → C) →* A) : Twist D A where
  Q := Q
  chi := χ.comp (u.delQ Q)
  res PP := if h : PP ∈ Q then
      χ.comp ((AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ : ↥Q => C) ⟨PP, h⟩)).comp (u.kap PP))
    else 1
end Twist
structure Frame (S T : HSp D) where
  ψ : AddChar (AF D.host.F) ℂ
  θ : InfFam D
  sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ
  BS : GLR D S.rank
  BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ
  ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)
  ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)
  βS : GL (Fin S.rank) (EAf D)
  βT : GL (Fin T.rank) (EAf D)
  f₀ : WO S T → ℂ
variable {S T : HSp D}
structure Frame.Good (F : Frame S T) : Prop where
  rank_le : T.rank ≤ S.rank
  onbS : ∀ τ, IsONBasis (gramAt D S τ) 1 (F.BS τ).val S.rank
  cartT : ∀ τ, IsCartanInv (gramAt D T τ) (F.sT τ)
  onbT : ∀ τ, IsONBasis (gramAt D T τ) (F.sT τ) (F.BT τ) (T.sig (tauE D τ)).1
  sdS : IsSelfDualC S F.ΛS
  sdT : IsSelfDualC T F.ΛT
  frS : IsFrame F.βS F.ΛS
  frT : IsFrame F.βT F.ΛT
  vac : IsVacO F.ψ F.θ S T (fun _ => 1) F.sT F.ΛS F.ΛT F.f₀
namespace Frame
variable (F : Frame S T)
abbrev lat : AddSubgroup (WO S T) := latO S T F.ΛS F.ΛT fun _ => True
def fock (f : WO S T → ℂ) : PolF D T.rank S.rank →ₗ[ℂ] (WO S T → ℂ) :=
  pureTensorO F.ψ F.θ S T (fun _ => 1) F.sT (fun τ => (F.BS τ).val) F.BT f
def placeMap (a : AE D) : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ) :=
  Classical.epsilon (IsPlaceModel F.ψ (symplO S T) (heisO F.ψ S T) a F.lat 1 F.f₀)
end Frame
structure TypeDat (D : D7) (r : ℕ) where
  Pg : Finset (Pl D.host.E)
  P : LevelP Pg r ℂ
  mu : ResChars D Circle
def TypeDat.muC {r : ℕ} (G : TypeDat D r) : ResChars D ℂˣ := fun PP => Circle.toUnits.comp (G.mu PP)
def TypeDat.IsFor {r : ℕ} (G : TypeDat D r) (μ : (AE D)ˣ →* Circle) : Prop := ∀ PP ∈ G.Pg, IsResAt μ PP (G.mu PP)
def TypeDat.levT {r : ℕ} (G : TypeDat D r) : LevDat D.host.E ℂ r :=
  { r := r, hr := le_rfl, t := 1, s := 0, Pg := G.Pg, Q := ∅, P := G.P, cg := fun _ _ => 1, xq := fun _ => 1 }
def TypeDat.empty (D : D7) (r : ℕ) : TypeDat D r := ⟨∅, LevelP.triv ∅ r ℂ, fun _ => 1⟩
structure PlacesOK (Pg Q : Finset (Pl D.host.E)) : Prop where
  split : ∃ P, Pg ⊆ P ∧ Q ⊆ P ∧ SplitSet P
  disj : Disjoint Pg Q
  prime : ∀ PP, PP ∈ Pg ∨ PP ∈ Q → ∀ PP', PP' = PP ∨ Lev.IsConjPl PP PP' → FractionalIdeal.count D.host.E PP' D.host.AA = 0
def halfIdem (Pg Q : Finset (Pl D.host.E)) : AE D := cA D (idem Pg) + idem Q
abbrev Reds (D : D7) (r n : ℕ) : Type := ∀ PP : Pl D.host.E, Matrix (Fin r) (Fin n) (kP PP)
namespace Frame
variable (F : Frame S T) (G : TypeDat D T.rank)
open Classical in

def datumFn (Q : Finset (Pl D.host.E)) (ω : Reds D T.rank S.rank → ℂ) : WO S T → ℂ := fun x =>
  (if IsHalf (halfIdem G.Pg Q) x ∧ IsIntM (frMapAdj S T F.βS F.βT x) then
      omegaG G.levT G.muC (fun PP => redM PP (frMapAdj S T F.βS F.βT x)) else 0) *
    (if IsHalf (halfIdem G.Pg Q) x ∧ IsIntM (frMapO S T F.βS F.βT x) then
      ω (fun PP => redM PP (frMapO S T F.βS F.βT x)) else 0)
def vec (Q : Finset (Pl D.host.E)) (ω : Reds D T.rank S.rank → ℂ) : WO S T → ℂ :=
  F.placeMap (halfIdem G.Pg Q) (F.datumFn G Q ω)
theorem datumFn_add (Q : Finset (Pl D.host.E)) (ω ω' : Reds D T.rank S.rank → ℂ) :
    F.datumFn G Q (ω + ω') = F.datumFn G Q ω + F.datumFn G Q ω' := by
  funext x
  simp only [datumFn, Pi.add_apply]
  split_ifs <;> ring
theorem datumFn_smul (Q : Finset (Pl D.host.E)) (c : ℂ) (ω : Reds D T.rank S.rank → ℂ) :
    F.datumFn G Q (c • ω) = c • F.datumFn G Q ω := by
  funext x
  simp only [datumFn, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring
def vecL (Q : Finset (Pl D.host.E)) : (Reds D T.rank S.rank → ℂ) →ₗ[ℂ] (WO S T → ℂ) where
  toFun := F.vec G Q
  map_add' ω ω' := by rw [vec, datumFn_add, LinearMap.map_add]; rfl
  map_smul' c ω := by rw [vec, datumFn_smul, LinearMap.map_smul]; rfl
end Frame
namespace Frame
variable {F : Frame S T} {G : TypeDat D T.rank} {Q : Finset (Pl D.host.E)} {ω : Reds D T.rank S.rank → ℂ}
end Frame
end GlobalTheory.ExportSeries
end


