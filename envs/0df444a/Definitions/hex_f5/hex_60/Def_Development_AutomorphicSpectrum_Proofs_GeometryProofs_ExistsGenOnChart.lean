-- Prove2me | Definitions.hex_f5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenOnChart
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenOnChart
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:22:23.899819+00:00
-- url     : https://prove2.me/theorems/f5606065-7ed5-496d-881e-fffc439e338a
-- title:
--   Exists Gen On Chart
-- statement:
--   Definitions and structural lemmas for Exists Gen On Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenOnChart.lean

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_c1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartUnitBasicOpenStatement
import Definitions.hex_f8.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeExistsUniquePointStatement
import Definitions.hex_10.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtChartLocalizationStatement
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ChCoh
def IsU {Ω : Type} [Field Ω] (S : Subring Ω) (a : Ω) : Prop := a ≠ 0 ∧ a ∈ S ∧ a⁻¹ ∈ S
section Units
variable {Ω : Type} [Field Ω] {S : Subring Ω}
end Units
def satIdeal {A E : Type} [CommRing A] [AddCommGroup E] [Module A E] (S : Submodule A E) (f : A) (e : E) : Ideal A where
  carrier := {a | ∃ k : ℕ, (f ^ k * a) • e ∈ S}
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have : (f ^ (k + l) * (a + b)) • e = f ^ l • ((f ^ k * a) • e) + f ^ k • ((f ^ l * b) • e) := by
      simp only [smul_smul, ← add_smul]
      congr 1
      ring
    rw [this]
    exact S.add_mem (S.smul_mem _ hk) (S.smul_mem _ hl)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (f ^ k * (c • a)) • e = c • ((f ^ k * a) • e) := by
      simp only [smul_smul, smul_eq_mul]
      congr 1
      ring
    rw [this]
    exact S.smul_mem _ hk
section Abstract
variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] (ι : A →+* Ω) {E : Type} [AddCommGroup E] [Module Ω E]
  [Module A E]
variable {Pt : Type} (R : Pt → Subring Ω)
end Abstract
end GlobalTheory.CompanionTheory.Ar.ChCoh


