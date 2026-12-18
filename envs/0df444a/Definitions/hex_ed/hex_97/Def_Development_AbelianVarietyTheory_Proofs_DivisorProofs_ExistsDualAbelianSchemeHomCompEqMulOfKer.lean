-- Prove2me | Definitions.hex_ed.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemeHomCompEqMulOfKer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemeHomCompEqMulOfKer
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:51:22.552685+00:00
-- url     : https://prove2.me/theorems/ed97fe20-da84-55ee-a089-12eec6f695e8
-- title:
--   Exists Dual Abelian Scheme Hom Comp Eq Mul Of Ker
-- statement:
--   Definitions and structural lemmas for Exists Dual Abelian Scheme Hom Comp Eq Mul Of Ker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualAbelianSchemeHomCompEqMulOfKer.lean

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_2f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfDualHomomorphismKernelKilledStatement
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfDualHomomorphismKernelKilledStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CechPic GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DualFactor
end GlobalTheory.DualFactor


