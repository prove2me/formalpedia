-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.natCast_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:28:26.930447+00:00
-- url     : https://prove2.me/submissions/9a844a73-a460-4dad-890b-4b7d4b65bf8e

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O]
    {H : Type*} [AddCommGroup H] [Module O H] [Module ℤ_[ℓ] H] [IsScalarTower ℤ_[ℓ] O H]
    (e : ℕ) (x : H) : ((ℓ : ℤ_[ℓ]) ^ e) • x = ((ℓ : O) ^ e) • x := by
  rw [← algebraMap_smul O ((ℓ : ℤ_[ℓ]) ^ e) x, map_pow, map_natCast]
end Formalism.RepresentationBoundsCohomology.JL
