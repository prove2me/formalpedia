-- Prove2me | Definitions.hex_ad.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiConnectednessIsPreconnectedFibreAffine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiConnectednessIsPreconnectedFibreAffine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:12.200717+00:00
-- url     : https://prove2.me/theorems/ad3802d4-3281-5978-8efc-d6cb8022485e
-- title:
--   Zariski Connectedness Is Preconnected Fibre Affine
-- statement:
--   Definitions and structural lemmas for Zariski Connectedness Is Preconnected Fibre Affine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZariskiConnectednessIsPreconnectedFibreAffine.lean

import Mathlib
import Definitions.hex_8f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalAlgebraisationMorphisms
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomSpecProdSelfPreimageEqClopen
import Definitions.hex_c7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomExtSpecProdSelfOfBasicOpenPreimageEq
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AlgConn
namespace GlobalTheory.ZariskiConn
end GlobalTheory.ZariskiConn


