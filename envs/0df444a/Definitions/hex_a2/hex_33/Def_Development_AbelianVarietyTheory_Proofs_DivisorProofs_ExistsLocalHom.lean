-- Prove2me | Definitions.hex_a2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:41.722499+00:00
-- url     : https://prove2.me/theorems/a233ef89-741e-548a-b0ab-1964367feaa6
-- title:
--   Exists Local Hom
-- statement:
--   Definitions and structural lemmas for Exists Local Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalHom.lean

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_95.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryCommutingHeisenbergActsFibrewiseStatement
import Definitions.hex_40.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMemStatement
import Definitions.hex_1a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruhStatement
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_ba.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicAddCharNontrivialFinitePlaceStatement
import Definitions.hex_1d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEqStatement
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_2c.hex_57.Thm_GlobalTheory_Mem_VolExists_mat_one
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_VolPairExists_mat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
section LocalHomAux
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix Filter Topology
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.VacAny
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.ThK.LocalHom
end GlobalTheory.ThK.LocalHom
end LocalHomAux
section LocalHomAux2
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
namespace GlobalTheory.ThK.LocalHom
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
section Grp
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
theorem mat_mul {J : Matrix (Fin n) (Fin n) E} (a b : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ J) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (a * b) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a * GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat b := rfl
theorem mat_one {J : Matrix (Fin n) (Fin n) E} : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (1 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ J) = 1 := rfl
variable (σ) in

def uAtSub (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Spc F E n) (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) : Subgroup (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ X.J) where
  carrier := GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ X (evFin F v)
  one_mem' := by
    show ∀ u, evFin F v u = 0 → u • (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (1 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ X.J) - 1) = 0
    intro u _
    rw [mat_one, sub_self, smul_zero]
  mul_mem' := by
    intro a b ha hb
    have ha' : ∀ u, evFin F v u = 0 → u • (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a - 1) = 0 := ha
    have hb' : ∀ u, evFin F v u = 0 → u • (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat b - 1) = 0 := hb
    show ∀ u, evFin F v u = 0 → u • (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (a * b) - 1) = 0
    intro u hu
    have e : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat (a * b) - 1 = (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a - 1) * (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat b - 1) +
        (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a - 1) + (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat b - 1) := by
      rw [mat_mul]; noncomm_ring
    rw [e, smul_add, smul_add, ← Matrix.smul_mul, ha' u hu, hb' u hu, Matrix.zero_mul, add_zero, add_zero]
  inv_mem' := by
    intro a ha
    have ha' : ∀ u, evFin F v u = 0 → u • (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a - 1) = 0 := ha
    show ∀ u, evFin F v u = 0 → u • (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a⁻¹ - 1) = 0
    intro u hu
    have hinv : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a⁻¹ * GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a = 1 := by
      rw [← mat_mul, inv_mul_cancel, mat_one]
    have e : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a⁻¹ - 1 = -(GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a⁻¹ * (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.mat a - 1)) := by
      rw [Matrix.mul_sub, hinv, Matrix.mul_one]; abel
    rw [e, smul_neg, ← Matrix.mul_smul, ha' u hu, Matrix.mul_zero, neg_zero]
end Grp
end GlobalTheory.ThK.LocalHom
end LocalHomAux2
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end


