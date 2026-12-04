-- Prove2me | Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormWcharEqNormBchar
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormWcharEqNormBchar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:07:04.143834+00:00
-- url     : https://prove2.me/theorems/4301ec6f-7ff4-5571-9d22-6646681a1407
-- title:
--   Norm Wchar Eq Norm Bchar
-- statement:
--   Definitions and structural lemmas for Norm Wchar Eq Norm Bchar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/NormWcharEqNormBchar.lean

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
namespace GlobalTheory.WeightLie
open ReciprocityTheory.ChartRestriction.G GlobalTheory.FrameNormLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g : ℕ}
end GlobalTheory.WeightLie


