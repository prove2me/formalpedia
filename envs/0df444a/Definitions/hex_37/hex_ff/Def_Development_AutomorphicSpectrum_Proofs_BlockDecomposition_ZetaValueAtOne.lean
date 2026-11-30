-- Prove2me | Definitions.hex_37.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaValueAtOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaValueAtOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:32.298135+00:00
-- url     : https://prove2.me/theorems/37ffc470-87ac-5267-980d-df23cb547a27
-- title:
--   Zeta Value At One
-- statement:
--   Definitions and structural lemmas for Zeta Value At One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaValueAtOne.lean

import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
namespace GlobalTheory.CompanionTheory.EisMG
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
variable {k : Type} [Field k] [NumberField k]
end GlobalTheory.CompanionTheory.EisMG


