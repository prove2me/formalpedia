-- Prove2me | Definitions.hex_6c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorDegenerationDataOfUnimodularPosDef
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorDegenerationDataOfUnimodularPosDef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:02:05.370253+00:00
-- url     : https://prove2.me/theorems/6c44cf90-6bdf-5605-a0c3-c57669e837d1
-- title:
--   Exists Tensor Degeneration Data Of Unimodular Pos Def
-- statement:
--   Definitions and structural lemmas for Exists Tensor Degeneration Data Of Unimodular Pos Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorDegenerationDataOfUnimodularPosDef.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorPreDataRigidificationInvPsiZeroStatement
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiIsEvenStatement
import Definitions.hex_5d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataTauBimultiplicativeStatement
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiMemMaximalIdealTendstoZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.TensExist
end GlobalTheory.Mum.TensExist


