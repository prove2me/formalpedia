-- Prove2me | Definitions.hex_e6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeGeneratorTopFormsTensorLocalizationOrd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeGeneratorTopFormsTensorLocalizationOrd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:40:21.473937+00:00
-- url     : https://prove2.me/theorems/e6b5ce47-06a7-549e-a27c-b5cb002d6cd8
-- title:
--   Exists Free Generator Top Forms Tensor Localization Ord
-- statement:
--   Definitions and structural lemmas for Exists Free Generator Top Forms Tensor Localization Ord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeGeneratorTopFormsTensorLocalizationOrd.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_d6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToQMemMaximalIdealIff
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormsGraphLocalRingFreelyGenerated
import Definitions.hex_f8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleBaseChangeEvalHom
import Definitions.hex_58.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFreeGenWedgeFormOfFormallyEtaleMvPolynomial
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceTopFormOrdersApi
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_b6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinOrdLeOrdAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair GlobalTheory.GraphLocal
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GraphLocal
variable {K κ' L : Type} [Field K] [Field κ'] [Field L] [Algebra ℂ K] [Algebra ℂ κ']
  [Algebra (K ⊗[ℂ] κ') L]
end GlobalTheory.GraphLocal
namespace GlobalTheory.GraphLocal
variable {K κ' L : Type} [Field K] [Field κ'] [Field L] [Algebra ℂ K] [Algebra ℂ κ']
  [Algebra ℂ L] [Algebra (K ⊗[ℂ] κ') L] [IsScalarTower ℂ (K ⊗[ℂ] κ') L]
end GlobalTheory.GraphLocal
namespace GlobalTheory.GraphLocal
variable {K : Type} [Field K] [Algebra ℂ K]
end GlobalTheory.GraphLocal
namespace GlobalTheory.GraphLocal
end GlobalTheory.GraphLocal
namespace GlobalTheory.GraphLocal
end GlobalTheory.GraphLocal
namespace GlobalTheory.GraphLocal
end GlobalTheory.GraphLocal


