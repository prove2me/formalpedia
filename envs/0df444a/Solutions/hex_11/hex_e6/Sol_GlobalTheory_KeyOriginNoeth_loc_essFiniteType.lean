-- Prove2me | solution 1 for GlobalTheory.KeyOriginNoeth.loc_essFiniteType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:59:12.541403+00:00
-- url     : https://prove2.me/submissions/105c160f-6dbb-44a9-9783-92c492c950b5

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_77.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsorModelFilteredColimitStatement
import Definitions.hex_c8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsorDescentDirectedUnionSubringStatement
import Definitions.hex_fe.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelTorsorOrigin
import Theorems.hex_1c.hex_85.Thm_GlobalTheory_KeyOriginNoeth_norm_finiteType
import Theorems.hex_fe.hex_f0.Thm_GlobalTheory_NormalApprox_loc_isLocalization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginNoeth
namespace GlobalTheory.KeyOriginNoeth
theorem _root_.solution {T : Type} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] (S : Finset T) :
    Algebra.EssFiniteType ℤ (GlobalTheory.NormalApprox.loc S) := by
  haveI := norm_finiteType S
  haveI := GlobalTheory.NormalApprox.loc_isLocalization S
  haveI : Algebra.EssFiniteType (GlobalTheory.NormalApprox.norm S) (GlobalTheory.NormalApprox.loc S) :=
    Algebra.EssFiniteType.of_isLocalization _ (GlobalTheory.NormalApprox.unitsIn S)
  exact Algebra.EssFiniteType.comp ℤ (GlobalTheory.NormalApprox.norm S) (GlobalTheory.NormalApprox.loc S)
end GlobalTheory.KeyOriginNoeth
