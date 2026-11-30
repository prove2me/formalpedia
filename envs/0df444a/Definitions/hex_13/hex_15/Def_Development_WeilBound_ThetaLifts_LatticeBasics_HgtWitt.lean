-- Prove2me | Definitions.hex_13.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
-- name    : Development_WeilBound_ThetaLifts_LatticeBasics_HgtWitt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T01:01:45.811961+00:00
-- url     : https://prove2.me/theorems/1315df42-22f1-5538-b48a-b563a301a03b
-- title:
--   Hgt Witt
-- statement:
--   Definitions and structural lemmas for Hgt Witt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HgtWitt.lean

import Mathlib
import Definitions.hex_e9.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HasIwasawaOfFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl GlobalTheory.CompanionTheory.IwaDbl.FrameCore GlobalTheory.CompanionTheory.WittOrbit GlobalTheory.WeilM Matrix
namespace GlobalTheory.ThK.Dbl.Hgt
section Generic
variable {S : Type} [CommRing S] {c : S →ₐ[ℤ] S} {A : Subring S} {ε : S}
variable {β : Type} [Fintype β] [DecidableEq β]
end Generic
end GlobalTheory.ThK.Dbl.Hgt
end


