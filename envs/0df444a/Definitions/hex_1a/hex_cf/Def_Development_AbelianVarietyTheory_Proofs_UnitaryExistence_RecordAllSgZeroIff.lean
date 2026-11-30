-- Prove2me | Definitions.hex_1a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RecordAllSgZeroIff
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RecordAllSgZeroIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T20:12:45.909188+00:00
-- url     : https://prove2.me/theorems/1acfe7c3-52de-4ce0-93d1-0267edbd80f1
-- title:
--   Record All Sg Zero Iff
-- statement:
--   Definitions and structural lemmas for Record All Sg Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/RecordAllSgZeroIff.lean

import Mathlib
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_9e.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FlagSectionAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RecBCompare
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
  Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FlagSectionAction
variable {D : D7} (T : Core D)
def cuEquiv {j : ℕ} (hj : InR D j) : T.Cu j ≃ Cusps T j where
  toFun cu := cu.1
  invFun cu := ⟨cu, hj⟩
  left_inv _ := rfl
  right_inv _ := rfl
def cuTo {j : ℕ} (cu : T.Cu j) : Cusps T j := cu.1
def fjIncl {j : ℕ} (cu : T.Cu j) (χ : WeightFamilies.ExpoSet D (T.Xc j cu)) (w : WeightFamilies.Wt D j) :
    domSec T j (cuTo T cu) w →ₗ[T.Q.c.F] T.FJt j cu χ w :=
  Submodule.subtype _
variable {T} (h : LawsCore T)
def recCu {j : ℕ} (cu : (recB h).Cu j) : (record h).Cu j := cuTo T cu
end GlobalTheory.RecBCompare


