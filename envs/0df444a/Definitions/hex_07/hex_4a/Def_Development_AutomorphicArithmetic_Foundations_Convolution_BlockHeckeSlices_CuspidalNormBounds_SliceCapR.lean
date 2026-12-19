-- Prove2me | Definitions.hex_07.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceCapR
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceCapR
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:10:57.632677+00:00
-- url     : https://prove2.me/theorems/074a50b0-fab6-5352-a8c4-3c2288a49dcd
-- title:
--   Slice Cap R
-- statement:
--   Definitions and structural lemmas for Slice Cap R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/SliceCapR.lean

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_a9.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CuspUmg
import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_GoodSmul
import Definitions.hex_5c.hex_03.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableMulConjOfModerateGrowthOfCuspidal
import Definitions.hex_eb.hex_6a.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralQuotientDerivativeOneParameterEqZero
import Definitions.hex_45.hex_0e.Def_Development_AutomorphicArithmetic_WhittakerHecke_OneParameterSubgroupNormOne
import Definitions.hex_aa.hex_5b.Def_Development_AutomorphicArithmetic_WhittakerHecke_FunctionalVanishesInvariant
import Definitions.hex_b1.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ConstantTermLeviRestrictionModerateGrowth
import Definitions.hex_29.hex_b2.Def_Development_AutomorphicArithmetic_WhittakerHecke_FunctionalQdetEqAevalShiftedPolynomial
import Definitions.hex_15.hex_16.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableTranslateMulConjAndInnerSelfNeZero
import Definitions.hex_be.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDetAdjointForm
import Definitions.hex_97.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOneLMemZalg
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RingEquivPlaceCorrespondencePlaceUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW UpperTheory.V.Cm
section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r : ℕ}
variable (E r) in

noncomputable def zL : Lie E r := ((r * Module.finrank ℚ E : ℕ) : ℝ)⁻¹ • oneL E r
noncomputable def gz (τ : E →+* ℂ) (i k : Fin r) : UC E r := genC τ i k - if i = k then ιC E r (zL E r) else 0
end


