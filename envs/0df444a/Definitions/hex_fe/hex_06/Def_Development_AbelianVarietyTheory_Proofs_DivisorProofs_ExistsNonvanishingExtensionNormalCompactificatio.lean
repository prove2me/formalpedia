-- Prove2me | Definitions.hex_fe.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonvanishingExtensionNormalCompactificatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonvanishingExtensionNormalCompactificatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:23:27.037673+00:00
-- url     : https://prove2.me/theorems/fe06daee-cbc5-5ed8-870a-7fdfad97afb4
-- title:
--   Exists Nonvanishing Extension Normal Compactificatio
-- statement:
--   Definitions and structural lemmas for Exists Nonvanishing Extension Normal Compactificatio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonvanishingExtensionNormalCompactificatio.lean

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_da.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfRegularAtCodimOne
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPtCompClosedPoint
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantSectionUnitIntegralFramesDvrStatement
import Definitions.hex_8a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreComponentClosureOpenIsIntegralStatement
import Definitions.hex_59.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalGenericFibreAffineFrameCover
import Definitions.hex_24.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliSchemeAffineFrameCoverTwoEigenParts
import Definitions.hex_e7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVecEquiv
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCombinationIffOfSameVecs
import Definitions.hex_a0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeterminantLineSectionRestrictionStatement
import Definitions.hex_f8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieDeterminantLineRatioFunction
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam
  GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
namespace GlobalTheory.DetLine.ExtendNormal
open FromGeneric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
end GlobalTheory.DetLine.ExtendNormal


