-- Prove2me | Definitions.hex_eb.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMovesOverFinitePrimes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMovesOverFinitePrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:04.877257+00:00
-- url     : https://prove2.me/theorems/ebd71b2f-54f4-549c-8af7-597362452a81
-- title:
--   Sum Moves Over Finite Primes
-- statement:
--   Definitions and structural lemmas for Sum Moves Over Finite Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMovesOverFinitePrimes.lean

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_38.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorOfTensorSectionAddStatement
import Definitions.hex_ca.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalBundleClassInRadicalStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
namespace GlobalTheory.LatChain
end GlobalTheory.LatChain


