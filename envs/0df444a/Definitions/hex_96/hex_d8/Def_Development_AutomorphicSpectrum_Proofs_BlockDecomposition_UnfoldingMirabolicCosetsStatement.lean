-- Prove2me | Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:33.142745+00:00
-- url     : https://prove2.me/theorems/96d86b8a-b491-584d-9431-8cbbf42ae248
-- title:
--   Unfolding Mirabolic Cosets Statement
-- statement:
--   Definitions and structural lemmas for Unfolding Mirabolic Cosets Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.RSUnfold
section Alg
variable {R : Type*} [CommRing R]
end Alg
def e0 : Fin 2 → ℚ := ![0, 1]
def pp (α : ℚˣ) (b : ℚ) : GL (Fin 2) ℚ := dg2 α 1 * uni2 b
instance countableGL : Countable (GL (Fin 2) ℚ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℚ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℚ))
  Function.Injective.countable (f := fun u : GL (Fin 2) ℚ => (u : Matrix (Fin 2) (Fin 2) ℚ)) Units.val_injective
instance secondCountable_adelic_GL2 : SecondCountableTopology G2 := by
  have h2 : SecondCountableTopology (Matrix (Fin 2) (Fin 2) 𝔸[ℚ])ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin 2) (Fin 2) 𝔸[ℚ])).symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
def wt (a : Jd) : ℝ≥0∞ := ENNReal.ofReal (md a)⁻¹
section Unfold
variable {μ : Measure G2} {𝓕 : Set G2} {H : G2 → ℝ≥0∞} {Φ : (Fin 2 → 𝔸[ℚ]) → ℝ≥0∞}
  [μ.IsMulLeftInvariant]
end Unfold
end GlobalTheory.CompanionTheory.RSUnfold
end


