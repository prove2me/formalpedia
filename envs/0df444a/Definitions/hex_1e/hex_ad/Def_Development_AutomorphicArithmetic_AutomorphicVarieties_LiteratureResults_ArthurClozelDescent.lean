-- Prove2me | Definitions.hex_1e.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ArthurClozelDescent
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ArthurClozelDescent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T10:07:44.618291+00:00
-- url     : https://prove2.me/theorems/1eada44c-a90a-5877-a7e2-615ddb7626f1
-- title:
--   Arthur Clozel Descent
-- statement:
--   Definitions and structural lemmas for Arthur Clozel Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/ArthurClozelDescent.lean

import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_25.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Hypotheses2
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b5.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_blk
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_00.hex_25.Thm_Formalism_L2_SG_Pf_OrderedProducts_expo
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_ec.hex_bc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_scalar
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.MainNotions.N GlobalTheory.CuspRep UpperTheory.V.Published
namespace UpperTheory.V.Lit
section Defs
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
def IsUnitaryR (π : TR.CuspSub E a) : Prop :=
  ∃ ω : HChar E, ω.IsUnitary ∧ ∀ φ ∈ π.V, ∀ (z : Ideles E) (g : GA E a),
    φ.1 (Matrix.GeneralLinearGroup.scalar (Fin a) z * g) = ((ω.1 z : ℂˣ) : ℂ) * φ.1 g
omit [IsTotallyReal E] in

def IsAdExt (σ : E →+* E) (s : AdeleRing (𝓞 E) E →+* AdeleRing (𝓞 E) E) : Prop :=
  Continuous s ∧ ∀ x : E, s (algebraMap E _ x) = algebraMap E _ (σ x)
def IsPull (s : AdeleRing (𝓞 E) E →+* AdeleRing (𝓞 E) E) (π π' : TR.CuspSub E a) : Prop :=
  ∀ φ : TR.Sm E a, φ ∈ π'.V ↔ ∃ ψ ∈ π.V, ∀ g : GA E a, φ.1 g = ψ.1 (Matrix.GeneralLinearGroup.map s g)
def Isotyp (π : TR.CuspSub E a) (w : InfinitePlace E) {W : Type} [AddCommGroup W] [Module ℂ W] (A : Fin a → Fin a → Module.End ℂ W) : Prop :=
  ⨆ f : {f : π.V →ₗ[ℂ] W // ∀ (i j : Fin a) (φ ψ : π.V), ψ.1 = TR.Eop w i j φ.1 → f ψ = A i j (f φ)}, LinearMap.range f.1 = ⊤
def blk (a : ℕ) : Fin a ⊕ Fin a ≃ Fin (2 * a) := finSumFinEquiv.trans (finCongr (two_mul a).symm)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def IsIndAt (P : TR.CuspSub F (2 * a)) (v : InfinitePlace F) (π π' : TR.CuspSub E a) (w : InfinitePlace E) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (A B : Fin a → Fin a → Module.End ℂ W) (L : P.V →ₗ[ℂ] W), L ≠ 0 ∧
    (∀ i j k l, A i j * B k l = B k l * A i j) ∧ Isotyp π w A ∧ Isotyp π' w B ∧ ∀ (i j : Fin a) (φ ψ : P.V),
      (ψ.1 = TR.Eop v (blk a (.inl i)) (blk a (.inr j)) φ.1 → L ψ = 0) ∧
      (ψ.1 = TR.Eop v (blk a (.inl i)) (blk a (.inl j)) φ.1 → L ψ = A i j (L φ) + (if i = j then (a : ℂ) / 2 else 0) • L φ) ∧
      (ψ.1 = TR.Eop v (blk a (.inr i)) (blk a (.inr j)) φ.1 → L ψ = B i j (L φ) - (if i = j then (a : ℂ) / 2 else 0) • L φ)
variable [Algebra F E]
def LiftsTo (P : TR.CuspSub F (2 * a)) (π π' : TR.CuspSub E a) : Prop :=
  WeakBC P.HasSat fun w B => ∃ B₁ B₂, π.HasSat w B₁ ∧ π'.HasSat w B₂ ∧ B = B₁ + B₂
end Defs
def ArthurClozelDescent : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyReal E] [Algebra F E],
    Module.finrank F E = 2 → ∀ σ : E ≃ₐ[F] E, σ ≠ 1 → ∀ s, IsAdExt (σ : E →+* E) s → ∀ a : ℕ, 1 ≤ a → ∀ π : TR.CuspSub E a, IsUnitaryR π →
      ∃ π' : TR.CuspSub E a, IsPull s π π' ∧ (π.Iso π' ∨ ∃ P : TR.CuspSub F (2 * a), IsUnitaryR P ∧ LiftsTo P π π' ∧
        ∀ η : HChar F, IsNormChar E η → P.Iso (P.twist η))
def Henniart4 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyReal E] [Algebra F E],
    Module.finrank F E = 2 → ∀ a : ℕ, 1 ≤ a → ∀ (P : TR.CuspSub F (2 * a)) (π π' : TR.CuspSub E a), IsUnitaryR P → IsUnitaryR π →
      IsUnitaryR π' → LiftsTo P π π' → ∀ w : InfinitePlace E, IsIndAt P (w.comap (algebraMap F E)) π π' w
def AdExtEx : Prop := ∀ (E : Type) [Field E] [NumberField E] (σ : E ≃+* E), ∃ s, IsAdExt (σ : E →+* E) s
def PullPar : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (σ : E ≃+* E) s, IsAdExt (σ : E →+* E) s → ∀ (a : ℕ) (π π' : TR.CuspSub E a),
    IsPull s π π' → (IsUnitaryR π → IsUnitaryR π') ∧
      (∀ (w : InfinitePlace E) m, π.HasInfChar w m → π'.HasInfChar (w.comap (σ : E →+* E)) m) ∧
      ∀ (w w' : HeightOneSpectrum (𝓞 E)), (∀ x y : 𝓞 E, (y : E) = σ x → (x ∈ w'.asIdeal ↔ y ∈ w.asIdeal)) →
        ∀ B, π.HasSat w B → π'.HasSat w' B
def IndInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ) (P : TR.CuspSub F (2 * a))
    (v : InfinitePlace F) (π π' : TR.CuspSub E a) (w : InfinitePlace E), IsIndAt P v π π' w → ∀ m m' M, π.HasInfChar w m →
    π'.HasInfChar w m' → P.HasInfChar v M → M = m + m'
def InfEx : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (π : TR.CuspSub F a) (v : InfinitePlace F), ∃ m, π.HasInfChar v m
def UnitTw : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyReal E] [Algebra F E] (a : ℕ), 1 ≤ a →
    ∀ π : TR.CuspSub E a, ∃ (s : ℝ) (χ : HChar E) (χ₀ : HChar F), IsUnitaryR (π.twist χ) ∧ (∀ v, TR.expo χ v = s) ∧ (∀ v, TR.expo χ₀ v = s) ∧
      (∀ w, χ.UnrAt w ∧ ((χ.val w : ℂˣ) : ℂ) = (((normV w : ℝ) ^ (-s) : ℝ) : ℂ)) ∧
      ∀ w, χ₀.UnrAt w ∧ ((χ₀.val w : ℂˣ) : ℂ) = (((normV w : ℝ) ^ (-s) : ℝ) : ℂ)
end UpperTheory.V.Lit


