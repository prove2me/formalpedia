-- Prove2me | solution 1 for LateralTheory.E.LeafExtTensPf.LeafExtTens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:02:06.881054+00:00
-- url     : https://prove2.me/submissions/bba54cc0-d29c-4b21-b479-b1e627dc1edb

import Definitions.hex_1d.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_PairExtensionOfTensorUniversal
import Definitions.hex_b6.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_LeafExtTensPf
import Theorems.hex_17.hex_a4.Thm_LateralTheory_E_LeafExtTensPf_res_isKInjective
import Theorems.hex_61.hex_f6.Thm_LateralTheory_E_LeafExtTensPf_res_injective
import Theorems.hex_01.hex_cf.Thm_LateralTheory_E_LeafExtTensPf_extAlongQIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExtTensPf
namespace LateralTheory.E.LeafExtTensPf
theorem _root_.solution (hmono : LeafTensMono) (hqiso : LeafTensQIso) : LateralTheory.E.LeafPairExtPf2.LeafExtTens := by
  intro q _ i S T σ τ hσ hτ ι hι u
  exact extAlongQIso ι (hmono q i σ τ hσ hτ ι hι) (hqiso q i σ τ hσ hτ ι hι) (res_isKInjective _ _)
    (res_injective _ _) u
end LateralTheory.E.LeafExtTensPf
