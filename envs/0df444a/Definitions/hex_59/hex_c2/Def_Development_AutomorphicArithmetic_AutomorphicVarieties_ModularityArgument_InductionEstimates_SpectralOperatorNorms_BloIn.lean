-- Prove2me | Definitions.hex_59.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_BloIn
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_BloIn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:54:24.30325+00:00
-- url     : https://prove2.me/theorems/59c2ca7d-f736-57b3-b6af-e2eed89844cc
-- title:
--   Blo In
-- statement:
--   Definitions and structural lemmas for Blo In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/BloIn.lean

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_f5.hex_d9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatDatum
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_20.hex_b9.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq GlobalTheory.CuspRep
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)}
def dat2 (b b' : BW.Blo S 2) : BW.Dat S (2 + 2) := BW.Dat.cons b (BW.Dat.cons b' BW.Dat.nil : BW.Dat S (2 + 0))
def ell (b b' : BW.Blo S 2) (k : G1 E (2 + 2)) (f : G1 E (2 + 2) → ℂ) : ℂ :=
  ∫ m₁, ∫ m₂, f (lv (Quotient.out m₁) (Quotient.out m₂) 0 * k) *
      starRingEnd ℂ (b.f.1 ((Quotient.out m₁ : G1 E 2) : GA E 2)) * starRingEnd ℂ (b'.f.1 ((Quotient.out m₂ : G1 E 2) : GA E 2))
    ∂quotientMeasure (Gam E 2) (BW.mu1 E 2) ∂quotientMeasure (Gam E 2) (BW.mu1 E 2)
structure BloIn (b : BW.Blo S 2) (τ : Submodule ℂ (L2 (BW.mu1 E 2))) (m : (E →+* ℂ) → Multiset ℂ) (B : Pl E → Multiset ℂ) : Prop where
  mem : ∃ v ∈ τ, Reps (BW.mu1 E 2) v fun g => b.f.1 (g : GA E 2)
  inf : ∀ σ, (Finset.univ.val.map fun i => b.Λ σ i) = m σ
  sat : ∀ w ∉ S, ((b.sat w).map fun x : ℂˣ => (x : ℂ)) = B w
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial


