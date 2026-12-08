-- Prove2me | Definitions.hex_bd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExists
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExists
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T00:06:21.012896+00:00
-- url     : https://prove2.me/theorems/bd7649cd-53ad-50e5-87cf-fe866601972e
-- title:
--   Frame Action Upper Triangular Block Exists
-- statement:
--   Definitions and structural lemmas for Frame Action Upper Triangular Block Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameActionUpperTriangularBlockExists.lean

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_ProperlyDiscontinuousFlags
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FiniteOfLocallyFinite
import Definitions.hex_2a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PropDiscOfFlagDomainData
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_61.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.BlockTransporter
end GlobalTheory.BlockTransporter
namespace GlobalTheory.BlockTransporter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def unitBlock (X : Data E r) : Set (Frame X.Ψ r) :=
  {u | ∀ τ, mat u τ ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
    ∀ a c : Fin r, (c : ℕ) < X.p0 → ¬ (a : ℕ) < X.p0 → u τ a c = 0}
end GlobalTheory.BlockTransporter
namespace GlobalTheory.BlockTransporter
end GlobalTheory.BlockTransporter


