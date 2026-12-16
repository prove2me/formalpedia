-- Prove2me | Definitions.hex_b7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsListedFiniteGaloisExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsListedFiniteGaloisExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:34.956528+00:00
-- url     : https://prove2.me/theorems/b796fa00-5137-5bff-9705-232638949d50
-- title:
--   Theta Constants Listed Finite Galois Extension
-- statement:
--   Definitions and structural lemmas for Theta Constants Listed Finite Galois Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsListedFiniteGaloisExtension.lean

import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_83.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThListTransport
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosed
import Definitions.hex_1a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaConstantListOfFibrePullbackFieldExtension
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreIffOfGrpPullback
import Definitions.hex_65.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedFieldKerToPermFiniteIsGaloisFinrankDvd
import Definitions.hex_85.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThGOfPolFibField
import Definitions.hex_30.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThListConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UMin.GalTh
end GlobalTheory.UMin.GalTh


