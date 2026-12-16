-- Prove2me | Definitions.hex_5b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleIsCoboundaryOfIsCoboundarySubcover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCocycleIsCoboundaryOfIsCoboundarySubcover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:18:31.015089+00:00
-- url     : https://prove2.me/theorems/5b06b4dd-e078-5ccd-9883-15219ba69439
-- title:
--   Cech Cocycle Is Coboundary Of Is Coboundary Subcover
-- statement:
--   Definitions and structural lemmas for Cech Cocycle Is Coboundary Of Is Coboundary Subcover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechCocycleIsCoboundaryOfIsCoboundarySubcover.lean

import Mathlib
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechGluingOfKodairaSpencerRelation
import Definitions.hex_54.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateUnique
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_34.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RhoIsCoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LogKS Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.CechFin
set_option autoImplicit false
namespace GlobalTheory.CechFin
end GlobalTheory.CechFin


