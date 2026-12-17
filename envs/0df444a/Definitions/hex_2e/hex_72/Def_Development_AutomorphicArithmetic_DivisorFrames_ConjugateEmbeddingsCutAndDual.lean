-- Prove2me | Definitions.hex_2e.hex_72.Def_Development_AutomorphicArithmetic_DivisorFrames_ConjugateEmbeddingsCutAndDual
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ConjugateEmbeddingsCutAndDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:35:33.041536+00:00
-- url     : https://prove2.me/theorems/2e72f420-559c-56d8-a4cb-4065a2b5fca9
-- title:
--   Conjugate Embeddings Cut And Dual
-- statement:
--   Definitions and structural lemmas for Conjugate Embeddings Cut And Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConjugateEmbeddingsCutAndDual.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_dc.hex_48.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataIntegralSpecialisation
import Definitions.hex_af.hex_73.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataGivesCutAndDual
import Definitions.hex_61.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeDataValuationOfDifference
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


