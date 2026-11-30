-- Prove2me | Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:28:34.231755+00:00
-- url     : https://prove2.me/theorems/ac6885ad-9ade-49e4-98f4-412100e2dea0
-- title:
--   Fundamental Domain Unitary Adelic Exists Measure Eq
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Unitary Adelic Exists Measure Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FundamentalDomainUnitaryAdelicExistsMeasureEq.lean

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_59.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNhdsOneUnitaryGroupRationalPointEqOneStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
namespace GlobalTheory.Mem.Vol
end GlobalTheory.Mem.Vol


