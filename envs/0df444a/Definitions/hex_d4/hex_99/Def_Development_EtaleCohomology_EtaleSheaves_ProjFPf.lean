-- Prove2me | Definitions.hex_d4.hex_99.Def_Development_EtaleCohomology_EtaleSheaves_ProjFPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ProjFPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:03.319151+00:00
-- url     : https://prove2.me/theorems/d499f0ac-6e0c-5989-8e98-02251221db68
-- title:
--   Proj FPf
-- statement:
--   Definitions and structural lemmas for Proj FPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjFPf.lean

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
namespace LateralTheory.E.ProjFPf
section Tw
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}
def tinv (ε : ZMod q → A) (z : ZMod q → A) : ZMod q → A := fun k => ∑ d, ε (-d) * z (k + d)
end Tw
section Main
variable {q : ℕ} [NeZero q] {S : Type} [CommRing S] (f g : S)
end Main
end LateralTheory.E.ProjFPf


