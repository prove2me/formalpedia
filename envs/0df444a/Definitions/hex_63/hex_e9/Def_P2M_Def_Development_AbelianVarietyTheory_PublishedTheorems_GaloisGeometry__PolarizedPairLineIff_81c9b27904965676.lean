-- Prove2me | Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:27.246745+00:00
-- url     : https://prove2.me/theorems/63e9e096-21b7-597f-9c7a-8112250377f7
-- title:
--   Polarized Pair Line Iff
-- statement:
--   Definitions and structural lemmas for Polarized Pair Line Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
namespace GlobalTheory.Published.PolarizedPairModel
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
def evalOne (V : Submodule ℂ (Sm L 1)) : V →ₗ[ℂ] ℂ where
  toFun φ := φ.1.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev line (ξ : HChar L) : CuspSub L 1 := (CuspSub.triv L (le_refl 1)).twist ξ
end GlobalTheory.Published.PolarizedPairModel
end


