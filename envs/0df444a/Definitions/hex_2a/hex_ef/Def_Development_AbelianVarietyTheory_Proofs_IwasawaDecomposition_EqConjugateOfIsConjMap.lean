-- Prove2me | Definitions.hex_2a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqConjugateOfIsConjMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:24:13.176266+00:00
-- url     : https://prove2.me/theorems/2aefcd82-e372-5e5a-9168-bb8ecd0d23b8
-- title:
--   Eq Conjugate Of Is Conj Map
-- statement:
--   Definitions and structural lemmas for Eq Conjugate Of Is Conj Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqConjugateOfIsConjMap.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
namespace GlobalTheory.ConjExph
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.ConjExph


