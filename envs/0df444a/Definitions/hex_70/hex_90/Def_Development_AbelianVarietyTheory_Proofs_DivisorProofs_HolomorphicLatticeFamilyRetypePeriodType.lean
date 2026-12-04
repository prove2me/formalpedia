-- Prove2me | Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLatticeFamilyRetypePeriodType
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:23:48.335706+00:00
-- url     : https://prove2.me/theorems/709038c5-16ba-52db-a68f-68105720955d
-- title:
--   Holomorphic Lattice Family Retype Period Type
-- statement:
--   Definitions and structural lemmas for Holomorphic Lattice Family Retype Period Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicLatticeFamilyRetypePeriodType.lean

import Mathlib
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFamilyConjConstantStatement
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemisimpleRingOfPosFormAdjointClosedStatement
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
noncomputable section
namespace GlobalTheory.PELU.Retype
section Hol
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Hol
section Alg
variable {g r : ℕ}
theorem restr_key (V : Matrix (Fin g) (Fin r) ℂ) (R : Matrix (Fin r) (Fin g) ℂ) (S : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ))
    (hVR : V * R = 1) (hS : ∀ s ∈ S, ∃ M : Matrix (Fin g) (Fin g) ℂ, V * s = M * V) (s : S) :
    V * (s : Matrix (Fin r) (Fin r) ℂ) * R * V = V * (s : Matrix (Fin r) (Fin r) ℂ) := by
  obtain ⟨M, hM⟩ := hS s s.2
  rw [hM, Matrix.mul_assoc M V R, hVR, Matrix.mul_one]
def restr (V : Matrix (Fin g) (Fin r) ℂ) (R : Matrix (Fin r) (Fin g) ℂ) (S : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ))
    (hVR : V * R = 1) (hS : ∀ s ∈ S, ∃ M : Matrix (Fin g) (Fin g) ℂ, V * s = M * V) :
    S →ₐ[ℂ] Matrix (Fin g) (Fin g) ℂ where
  toFun s := V * (s : Matrix (Fin r) (Fin r) ℂ) * R
  map_one' := by simp [hVR]
  map_mul' s t := by
    simp only [Subalgebra.coe_mul, ← Matrix.mul_assoc, restr_key V R S hVR hS s]
  map_zero' := by simp
  map_add' s t := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    show V * (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) c) * R = algebraMap ℂ (Matrix (Fin g) (Fin g) ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hVR]
end Alg
section Lat
variable {O : Type} [Ring O] {bar : O → O} {g r : ℕ}
def actAlg (D : PLat O bar) (e : Module.Basis (Fin r) ℤ D.La) : Subalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
  Algebra.adjoin ℂ (Set.range (actM D e ℂ))
def perM (D : PLat O bar) (e : Module.Basis (Fin r) ℤ D.La) (P : D.La →+ (Fin g → ℂ)) : Matrix (Fin g) (Fin r) ℂ :=
  Matrix.of fun i j => P (e j) i
end Lat
end GlobalTheory.PELU.Retype


