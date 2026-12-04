-- Prove2me | Definitions.hex_37.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NearCore
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NearCore
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:14:49.382478+00:00
-- url     : https://prove2.me/theorems/37f6a196-a4c4-5b19-91ad-fc475f4a9ca5
-- title:
--   Near Core
-- statement:
--   Definitions and structural lemmas for Near Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/NearCore.lean

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
import Definitions.hex_71.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ConjDesc
import Definitions.hex_29.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_OrbProper
import Definitions.hex_42.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
import Definitions.hex_cb.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_TwOrbConj
import Definitions.hex_6f.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootEx
import Definitions.hex_f6.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
import Definitions.hex_6c.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RigidNear
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Definitions.hex_4c.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HeckeRepresentationSatake
import Definitions.hex_ff.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ExtCont
import Definitions.hex_ca.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_CentComm
import Definitions.hex_f6.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarComm
import Definitions.hex_bd.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarConj
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_Unimod
import Definitions.hex_3d.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_Untwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc.NearIdentityCentralizer
open UpperTheory.ConvolutionTheory.Loc.BallG
section Alg
variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
end Alg
section Loc
variable {k E : Type} [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] {σ : E ≃ₐ[k] E}
  (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ} {r : ValueGroupWithZero E}
  (hr : r < valuation E (Module.finrank k E : E))
end Loc
end UpperTheory.ConvolutionTheory.Loc.NearIdentityCentralizer


