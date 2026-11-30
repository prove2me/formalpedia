-- Prove2me | Definitions.hex_8d.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinalFormBesselBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinalFormBesselBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:50:44.905223+00:00
-- url     : https://prove2.me/theorems/8d3d62bc-b386-5e6a-a174-ac020043d2a5
-- title:
--   Final Form Bessel Bound
-- statement:
--   Definitions and structural lemmas for Final Form Bessel Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinalFormBesselBound.lean

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.SatakeBound
end


