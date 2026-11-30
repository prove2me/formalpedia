-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LabelCover.charZero_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:56:44.402583+00:00
-- url     : https://prove2.me/submissions/4f205807-3000-499b-a127-8e916ae6543c

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_de.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ImaginaryRootConj
import Definitions.hex_63.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EmbeddingFactorsThroughCmType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LabelCover
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.LabelCover
theorem _root_.solution {F : IntermediateField ℚ ℂ} {k : Type} [Field k] (φ : F →+* k) : CharZero k :=
  (RingHom.charZero_iff (φ.comp (algebraMap ℚ F)).injective).mp inferInstance
end GlobalTheory.CompanionTheory.Ar.LabelCover
