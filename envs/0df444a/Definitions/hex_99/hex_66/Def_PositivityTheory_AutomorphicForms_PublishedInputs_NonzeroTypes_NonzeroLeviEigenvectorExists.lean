-- Prove2me | Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T09:37:38.892762+00:00
-- url     : https://prove2.me/theorems/996663cf-9f86-546d-a3ac-d0f3818cb733
-- title:
--   Nonzero Levi Eigenvector Exists
-- statement:
--   Definitions and structural lemmas for Nonzero Levi Eigenvector Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/NonzeroLeviEigenvectorExists.lean

import Definitions.hex_ef.hex_45.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CIface
import Definitions.hex_08.hex_da.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def IsUnif (ϖ : kˣ) : Prop := ∃ w : 𝒪[k], Irreducible w ∧ algebraMap 𝒪[k] k w = ϖ
namespace Grp
variable {n : ℕ} (G : Grp k n)
def Nbar : Set (GL (Fin n) k) :=
  {g | ∀ i j, (G.bl i < G.bl j → (g : Matrix (Fin n) (Fin n) k) i j = 0) ∧
    (G.bl i = G.bl j → (g : Matrix (Fin n) (Fin n) k) i j = if i = j then 1 else 0)}
def NO : Subgroup (GL (Fin n) k) := unipRad k G.e ⊓ KO k (Fin n)
def zEl (ϖ : kˣ) : GL (Fin n) k :=
  leviEmb k G.e fun a => Units.map (Matrix.scalar (Fin (G.d a)) : k →+* Matrix (Fin (G.d a)) (Fin (G.d a)) k).toMonoidHom
    (ϖ ^ (G.s - 1 - (a : ℕ)))
def zN (ϖ : kˣ) (m : ℕ) : Subgroup ↥G.NO := (G.NO.map (MulAut.conj (G.zEl ϖ ^ m)).toMonoidHom).subgroupOf G.NO
def Eig {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) : Set V :=
  {x | ∀ g ∈ G.JSet, π g x = G.lam g • x}
def Tz {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (ϖ : kˣ) (m : ℕ) (x : V) : V :=
  ∑ᶠ c : ↥G.NO ⧸ G.zN ϖ m, π ((Quotient.out c : ↥G.NO) : GL (Fin n) k) (π (G.zEl ϖ ^ m) x)
def PJ {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (r : ℕ) (v : V) : V :=
  ∑ᶠ c : ↥G.Jg ⧸ (KCg k n r).subgroupOf G.Jg,
    (G.lam ((Quotient.out c : ↥G.Jg) : GL (Fin n) k))⁻¹ • π ((Quotient.out c : ↥G.Jg) : GL (Fin n) k) v
def eta (m : Levi k fun a : Fin G.s => Fin (G.d a)) : ℂ := ∏ a, ((G.μ a (GeneralLinearGroup.det (m a)) : ℂˣ) : ℂ)
def CompactConductorBasicProp : Prop :=
  ∀ (s : ℕ) (μ : Fin s → kˣ →* ℂˣ),
    (∀ a b : Fin s, ∃ c : ℕ, ∀ u : 𝒪[k]ˣ, (u : 𝒪[k]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ c → res (μ a / μ b) u = 1) →
    ∀ a b c : Fin s, cc μ a a = 0 ∧ cc μ a b = cc μ b a ∧ cc μ a c ≤ max (cc μ a b) (cc μ b c)
def CompactConductorBoundProp : Prop :=
  (∀ a b : Fin G.s, a ≠ b → 1 ≤ cc G.μ a b) ∧ (∀ a b : Fin G.s, cc G.μ a b < G.lev) ∧
    (∀ a : Fin G.s, cond (res (G.μ a)) < G.lev) ∧
    ∀ a b : Fin G.s, ∀ u : 𝒪[k]ˣ, (u : 𝒪[k]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ cc G.μ a b →
      res (G.μ a / G.μ b) u = 1
def JacquetOneProp : Prop := (1 : GL (Fin n) k) ∈ G.JSet ∧ G.PO ⊆ G.JSet
def JacquetMultiplicativeProp : Prop := CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ∀ g ∈ G.JSet, ∀ h ∈ G.JSet, g * h ∈ G.JSet
def JacquetInverseProp : Prop := CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ∀ g ∈ G.JSet, g⁻¹ ∈ G.JSet
def CompactOpenKernelProp : Prop :=
  CompactConductorBoundProp G → ∀ r : ℕ, ((KCg k n r : Set (GL (Fin n) k)) = KC k n r) ∧
    (∀ g ∈ KO k (Fin n), ∀ u ∈ KC k n r, g * u * g⁻¹ ∈ KC k n r) ∧ IsOpen (KC k n r) ∧ KC k n r ⊆ (KO k (Fin n) : Set _) ∧
    (G.lev ≤ r → KC k n r ⊆ G.JSet)
def ModulusOnUnitsProp : Prop := CompactConductorBoundProp G → ∀ g ∈ G.JSet, ∀ a, ∃ u : 𝒪[k]ˣ, G.Δ a g = algebraMap 𝒪[k] k u
def ModulusMultiplicativeProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ∀ g ∈ G.JSet, ∀ h ∈ G.JSet, ∀ (a : Fin G.s) (h1 : (a : ℕ) + 1 < G.s),
    ∃ u : 𝒪[k]ˣ, (u : 𝒪[k]) - 1 ∈ IsLocalRing.maximalIdeal 𝒪[k] ^ cc G.μ a ⟨a + 1, h1⟩ ∧
      G.Δ a (g * h) = G.Δ a g * G.Δ a h * algebraMap 𝒪[k] k u
def LambdaMultiplicativeProp : Prop :=
  CompactConductorBasicProp (k := k) → ModulusOnUnitsProp G → ModulusMultiplicativeProp G → CompactConductorBoundProp G → ∀ g ∈ G.JSet, ∀ h ∈ G.JSet, G.lam (g * h) = G.lam g * G.lam h
def LambdaBasicProp : Prop :=
  CompactConductorBoundProp G → G.lam 1 = 1 ∧ (∀ g, G.lam g ≠ 0) ∧ ∀ g ∈ KC k n G.lev, G.lam g = 1
def LambdaUnipotentProp : Prop :=
  (∀ u ∈ G.NO, (u : GL (Fin n) k) ∈ G.JSet ∧ G.lam u = 1) ∧ ∀ u ∈ G.Nbar, u ∈ G.JSet → G.lam u = 1
def IwahoriDecompositionProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → JacquetMultiplicativeProp G → JacquetInverseProp G → ∀ g ∈ G.JSet, ∃ v ∈ G.Nbar, v ∈ G.JSet ∧
    ∃ m : Levi k (fun a : Fin G.s => Fin (G.d a)), m ∈ leviK k (m := fun a : Fin G.s => Fin (G.d a)) ∧
      ∃ u ∈ G.NO, g = v * leviEmb k G.e m * u
def FixedSubspaceStableProp : Prop :=
  CompactConductorBoundProp G → CompactOpenKernelProp G → ∀ g : ↥(KO k (Fin n)), ∀ φ ∈ G.V0sp, Rreg (k := k) (n := n) g φ ∈ G.V0sp
def FixedSubspaceFiniteProp : Prop := CompactConductorBoundProp G → CompactOpenKernelProp G → FiniteDimensional ℂ G.V0sp
def NonzeroLeviEigenvectorExists : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetOneProp G → JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → LambdaBasicProp G → CompactOpenKernelProp G →
    G.v0 ∈ G.V0sp ∧ G.v0 ≠ 0 ∧ ∀ j : ↥(KO k (Fin n)), (j : GL (Fin n) k) ∈ G.JSet → Rreg (k := k) (n := n) j G.v0 = G.lam j • G.v0
def ParabolicJacquetProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetOneProp G → JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → LambdaBasicProp G → CompactOpenKernelProp G →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (r : ℕ), G.lev ≤ r →
    Finite (↥G.Jg ⧸ (KCg k n r).subgroupOf G.Jg) ∧
    ∀ v : V, (∀ u ∈ KC k n r, π u v = v) →
      G.PJ π r v ∈ G.Eig π ∧ (∀ j ∈ G.JSet, G.PJ π r (π j v) = G.lam j • G.PJ π r v) ∧
      (v ∈ G.Eig π → G.PJ π r v = (Nat.card (↥G.Jg ⧸ (KCg k n r).subgroupOf G.Jg) : ℂ) • v)
def AnnihilationProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetOneProp G → JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → LambdaBasicProp G → CompactOpenKernelProp G →
  ParabolicJacquetProp G → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V) (r : ℕ), G.lev ≤ r →
    ∀ x ∈ G.Eig π, ∀ y : GL (Fin n) k, (∀ u ∈ KC k n r, π u (π y x) = π y x) →
      (∃ j ∈ G.JSet, y⁻¹ * j * y ∈ G.JSet ∧ G.lam (y⁻¹ * j * y) ≠ G.lam j) → G.PJ π r (π y x) = 0
def NonIntegralProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ∀ y ∈ unipRad k G.e, y ∉ KO k (Fin n) →
    ∃ j ∈ G.JSet, y⁻¹ * j * y ∈ G.JSet ∧ G.lam (y⁻¹ * j * y) ≠ G.lam j
def TorusCentreEigenProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → LambdaUnipotentProp G → IwahoriDecompositionProp G →
  ∀ (ϖ : kˣ), IsUnif ϖ → ∀ m : ℕ, Finite (↥G.NO ⧸ G.zN ϖ m) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
      ∀ x ∈ G.Eig π, G.Tz π ϖ m x ∈ G.Eig π
def TorusPowerProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → LambdaUnipotentProp G → IwahoriDecompositionProp G → TorusCentreEigenProp G → ∀ (ϖ : kˣ), IsUnif ϖ → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    ∀ x ∈ G.Eig π, ∀ m : ℕ, G.Tz π ϖ m x = (G.Tz π ϖ 1)^[m] x
def JacquetKernelProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → IwahoriDecompositionProp G → TorusCentreEigenProp G → LambdaUnipotentProp G → ∀ (ϖ : kˣ), IsUnif ϖ → ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → ∀ x ∈ G.Eig π,
      (Submodule.Quotient.mk x : Jacquet π (unipRad k G.e)) = 0 → ∃ m : ℕ, G.Tz π ϖ m x = 0
def TorusCentreInjectiveProp : Prop :=
  CompactConductorBasicProp (k := k) → CompactConductorBoundProp G → ModulusOnUnitsProp G → ModulusMultiplicativeProp G →
  JacquetOneProp G → JacquetMultiplicativeProp G → JacquetInverseProp G → LambdaMultiplicativeProp G → LambdaBasicProp G → LambdaUnipotentProp G →
  IwahoriDecompositionProp G → ParabolicJacquetProp G → AnnihilationProp G → NonIntegralProp G → TorusCentreEigenProp G → CompactOpenKernelProp G → ∀ (ϖ : kˣ), IsUnif ϖ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π →
      ∀ x ∈ G.Eig π, G.Tz π ϖ 1 x = 0 → x = 0
def JacquetImageProp : Prop :=
  LeviSubgroupRestriction → JacquetOneProp G → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    ∀ x ∈ G.Eig π, ∀ m ∈ leviK k (m := fun a : Fin G.s => Fin (G.d a)),
      jacU G.e π m (Submodule.Quotient.mk x : Jacquet π (unipRad k G.e)) = G.eta m • Submodule.Quotient.mk x
def UniformizerProp : Prop := ∃ ϖ : kˣ, IsUnif ϖ
def JacquetProductProp : Prop :=
  GlobalTheory.Mem.LiteralAutomorphy.LitN → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    IsSmooth π → π.IsIrreducible →
    (∃ y : Jacquet π (unipRad k G.e), y ≠ 0 ∧ ∀ m ∈ leviK k (m := fun a : Fin G.s => Fin (G.d a)), jacU G.e π m y = G.eta m • y) →
    IsTwSphProd π G.d G.hd G.μ
def CMainFor : Prop :=
  GlobalTheory.Mem.LiteralAutomorphy.LitN → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    IsSmooth π → π.IsIrreducible → (∃ x : V, x ≠ 0 ∧ x ∈ G.Eig π) → IsTwSphProd π G.d G.hd G.μ
end Grp
end UpperTheory.TNZ


