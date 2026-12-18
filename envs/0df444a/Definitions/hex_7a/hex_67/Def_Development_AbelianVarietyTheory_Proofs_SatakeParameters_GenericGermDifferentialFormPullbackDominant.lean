-- Prove2me | Definitions.hex_7a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominant
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenericGermDifferentialFormPullbackDominant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:58:01.177785+00:00
-- url     : https://prove2.me/theorems/7a67eb3f-9e7e-5c22-ba11-43c51f1fcb49
-- title:
--   Generic Germ Differential Form Pullback Dominant
-- statement:
--   Definitions and structural lemmas for Generic Germ Differential Form Pullback Dominant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GenericGermDifferentialFormPullbackDominant.lean

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GermSecRestrictGlobalAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD GlobalTheory.CechDR GlobalTheory.HodgeCoh ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeCoh
section Alg
open GlobalTheory.CechDR
variable {R R' R'' B B' B'' : Type} [CommRing R] [CommRing B] [Algebra R B]
  [CommRing R'] [CommRing B'] [Algebra R' B'] [CommRing R''] [CommRing B''] [Algebra R'' B'']
end Alg
end GlobalTheory.HodgeCoh


