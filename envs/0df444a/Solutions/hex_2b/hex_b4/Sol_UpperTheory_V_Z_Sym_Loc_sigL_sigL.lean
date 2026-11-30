-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.sigL_sigL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:24:05.661161+00:00
-- url     : https://prove2.me/submissions/b21d1e6d-adda-4b4a-a560-35040bf2cf97

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (x : EL Δ τ) : sigL (sigL x) = x := by ext <;> simp [sigL]
end UpperTheory.V.Z.Sym.Loc
