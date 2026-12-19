-- Prove2me | Definitions.hex_a5.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PrimeNotMemSectionBasePlace
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PrimeNotMemSectionBasePlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:24:00.811953+00:00
-- url     : https://prove2.me/theorems/a50a9d09-9bd4-5da5-a1d5-6e09e8ca7a00
-- title:
--   Prime Not Mem Section Base Place
-- statement:
--   Definitions and structural lemmas for Prime Not Mem Section Base Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PrimeNotMemSectionBasePlace.lean

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_4e.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PlaceBetween
import Definitions.hex_43.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasWeightAtOfTensorDualIntertwiner
import Definitions.hex_67.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InjectiveInfinitePlaceOfEmbAtSplitPlaces
import Definitions.hex_3f.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemMaximalCompactOfUnderEq
import Definitions.hex_b5.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProdStatement
import Definitions.hex_4e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAll
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl)
open UpperTheory.V.HV (Coef)
open UpperTheory.V.Z.Mult (Cp)
open UpperTheory.V.Z.J.D
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
section Alg
variable {G H W W' : Type} [Group G] [Group H] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
end Alg
section Loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.BCT (UL KL IsCompU)
open GlobalTheory.PRep (fixed)
end Loc
section Glob
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω]
  [IsAlgClosure L Ω] {n : ℕ}
variable (s : HidaSetting l L Ω)
variable {s} (V : s.Lev)
variable {V} (ι : Qbar l ≃+* ℂ) {lam : Wt L l n} {d : ℕ}
  (e : (Fin d → ℂ) ≃ₗ[ℂ] ⨂[ℂ] e : Emb l (fun v : V.frame.Vl => s.w v.1), nablaSq ℂ n (lam e.res))
end Glob
section Model
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω]
  [IsAlgClosure L Ω] {n : ℕ} {s : HidaSetting l L Ω} {V : s.Lev} {σ : Submodule ℂ (UA L n → ℂ)} (C : Comps V σ)
end Model


