-- Prove2me | Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteGeneralOfOld
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteGeneralOfOld
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:47:39.957599+00:00
-- url     : https://prove2.me/theorems/430174da-285c-53b1-bda7-fed9a0e3ff15
-- title:
--   Base Change Definite General Of Old
-- statement:
--   Definitions and structural lemmas for Base Change Definite General Of Old, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangeDefiniteGeneralOfOld.lean

import Mathlib
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProdRecSatakeLL
import Definitions.hex_1d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToralOfIsSphericalLocProd
import Definitions.hex_d2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodToralTwistStable
import Definitions.hex_f8.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehShapeIffOfDiscreteSpectrum
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_5b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistRecCompatible
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BzfinHolds
import Definitions.hex_fe.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonFactorRecCompatible
import Definitions.hex_9f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneCharpolyTwistSpecial
import Definitions.hex_70.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProductStatement
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProduct
import Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
import Definitions.hex_a0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalOfLocalLanglands
import Definitions.hex_f2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DivisibleGroupTowerCompatibility
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspReadGIffCuspReadT
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a0.hex_86.Thm_GlobalTheory_HCParam_Transposable_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC GlobalTheory.RecT
namespace GlobalTheory.DefiniteBCGood
section Local
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocGL
variable {E : Type} [Field E] [NumberField E]
end Local
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
attribute [local instance] host_isCMField
section Statements
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {A : NAut N}
def GoodSplitU {n : ℕ} (U : Submodule ℂ (UA H.E n → ℂ)) : Prop :=
  ∀ w : PlE H, IsSplitPl H w → ∀ σ : LocIrr w n,
    IsCompAlong U (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ → Good (GlobalTheory.BCSupport.clsOf σ)
def UnitaryReadG (B : NBC A) (rc : RecMap A) (S : ∀ j, B.AU j → Prop) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ R.m → ∀ π : B.AU j, S j π → ∃ U : Submodule ℂ (UA H.E R.nV → ℂ), IsAutRepU U ∧ GoodSplitU U ∧
    (∀ w : PlE H, IsSplitPl H w → ∀ σ : LocIrr w R.nV,
      IsCompAlong U (locU R.nV w) ((cLoc w).comp (locU R.nV w).subtype) σ.ρ → B.locAU j π w = rc w R.nV σ) ∧
    (∀ w : PlE H, ¬ IsSplitPl H w → B.sphAU j π w →
      ∃ α, IsSatAt U w α ∧ B.satAU j π w = Finset.univ.val.map fun i => (α i : ℂ)) ∧
    ∀ τ : H.E →+* ℂ, ∃ lam, HasWeightAt U τ lam ∧ B.infW j (B.wtAU j π) τ = infOfWeight lam
def BaseChangeDefiniteG (B : NBC A) (S : ∀ j, B.AU j → Prop) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ R.m → ∀ π : B.AU j, S j π → GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeDistinctness.SphericalInert B j π →
    ∃ Pa : List (Part A.CG), GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeDistinctness.IsBaseChange B j π Pa
end Statements
section Proof
variable {A : NAut N}
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
end Proof
section Frozen
open Formalism.MainNotions
def BaseChangeDefiniteGood (D : D7) (S : ∀ j, D.nbc.AU j → Prop) : Prop :=
  SphericalInertData.HypEFK D → SphericalInertData.HypCM D → ∀ j, 1 ≤ j → j ≤ D.R.m → 1 ≤ D.R.nV →
    (letI := D.host.cmStar; (D.sp.V j).IsDefinite) →
    ∀ π : D.nbc.AU j, S j π → SphericalInertData.SphInert D.nd D.naut D.nbc j π → ∃ Pa, SphericalInertData.IsBC D.nd D.naut D.nbc j π Pa
end Frozen
section LawsCore
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {ar : Weil h →* (w.adicCompletion E)ˣ} {ha : IsLocalArtin h ar} {rc : IrrGL (w.adicCompletion E) → WD h}
end LawsCore
section LawsSpeh
open GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.NuShift
end LawsSpeh
section SatCore
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {ar : Weil h →* (w.adicCompletion E)ˣ} {ha : IsLocalArtin h ar} {rc : IrrGL (w.adicCompletion E) → WD h}
end SatCore
section RecordLaws
open GlobalTheory.LocGL GlobalTheory.WeilDeligne Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {A : NAut N} (T : GlobalTheory.RowTie.WDTie N A)
  {rec : ∀ w : PlE H, IrrGL (w.adicCompletion H.E) → WD (E := H.E) (A := N.plOm.1 w) (w := w) (N.plOm.2 w)}
open GlobalTheory.RecLaws GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands Formalism.ConjugateSelfDual ReciprocityTheory.Gal
end RecordLaws
section Top
open GlobalTheory.LocGL GlobalTheory.WeilDeligne Formalism.ConjugateSelfDual ReciprocityTheory.Gal
end Top
section RecordLawsFam
open GlobalTheory.LocGL GlobalTheory.WeilDeligne Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SmGL GlobalTheory.LocLanglands GlobalTheory.RecLaws
variable {A : NAut N} (T : GlobalTheory.RowTie.WDTie N A) {rc : GlobalTheory.RecT.RecFam}
end RecordLawsFam
end GlobalTheory.DefiniteBCGood
end


