-- Prove2me | Definitions.hex_be.hex_43.Def_Development_AutomorphicArithmetic_DivisorFrames_CutLatticeTwoEmbeddingsBound
-- name    : Development_AutomorphicArithmetic_DivisorFrames_CutLatticeTwoEmbeddingsBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:58:23.105087+00:00
-- url     : https://prove2.me/theorems/be43dc7c-f483-5354-bac6-370480c409b2
-- title:
--   Cut Lattice Two Embeddings Bound
-- statement:
--   Definitions and structural lemmas for Cut Lattice Two Embeddings Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CutLatticeTwoEmbeddingsBound.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicArithmetic_DivisorFrames_CutLatticeNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame


