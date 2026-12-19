-- Prove2me | Definitions.hex_aa.hex_5b.Def_Development_AutomorphicArithmetic_WhittakerHecke_FunctionalVanishesInvariant
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_FunctionalVanishesInvariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:48:13.49009+00:00
-- url     : https://prove2.me/theorems/aa5bb89b-ec4e-5ed2-bfd3-f7e00435086a
-- title:
--   Functional Vanishes Invariant
-- statement:
--   Definitions and structural lemmas for Functional Vanishes Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FunctionalVanishesInvariant.lean

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW


