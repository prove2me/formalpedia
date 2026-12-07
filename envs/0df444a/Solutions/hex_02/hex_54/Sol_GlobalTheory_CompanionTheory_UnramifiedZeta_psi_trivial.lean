-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramifiedZeta.psi_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:22.87436+00:00
-- url     : https://prove2.me/submissions/b5ce0d21-bce1-401a-8e11-0c467cd4294a

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_31.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNegStatement
import Definitions.hex_21.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3DiagStatement
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3LongWeylDualStatement
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2DiagStatement
import Definitions.hex_fb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2LongWeylDualStatement
import Definitions.hex_11.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2Statement
import Definitions.hex_1c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactorStatement
import Definitions.hex_3f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCpowLtOne
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_6f.hex_9b.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramifiedZeta
namespace GlobalTheory.CompanionTheory.UnramifiedZeta
theorem _root_.solution (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : AddChar F Circle) (hψ : IsStd ψ) :
    (∀ x ∈ 𝒪[F], (Circle.coeHom.compAddChar ψ) x = 1) ∧
      (∀ x ∈ 𝒪[F], (Circle.coeHom.compAddChar ψ⁻¹) x = 1) := by
  obtain ⟨hc, h1, h0⟩ := hψ
  have ht := isTrivialOn_addCharConductor hc h1
  rw [h0] at ht
  have key : ∀ x ∈ 𝒪[F], ψ x = 1 := fun x hx => ht x (mem_valBall_zero_iff.2 hx)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · show ((ψ x : Circle) : ℂ) = 1
    rw [key x hx, Circle.coe_one]
  · show (((ψ⁻¹) x : Circle) : ℂ) = 1
    rw [AddChar.inv_apply, key (-x) (neg_mem hx), Circle.coe_one]
end GlobalTheory.CompanionTheory.UnramifiedZeta
