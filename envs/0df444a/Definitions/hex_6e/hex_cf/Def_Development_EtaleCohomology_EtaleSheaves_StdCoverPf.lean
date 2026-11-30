-- Prove2me | Definitions.hex_6e.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_StdCoverPf
-- name    : Development_EtaleCohomology_EtaleSheaves_StdCoverPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:46:17.522528+00:00
-- url     : https://prove2.me/theorems/6ecfe0c6-ec10-5002-8adc-bbb88eb4abbc
-- title:
--   Std Cover Pf
-- statement:
--   Definitions and structural lemmas for Std Cover Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StdCoverPf.lean

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.StdCoverPf
abbrev Xs {S : Type} [CommRing S] (f g : S) (b : Bool) : Scheme.{0} :=
  Spec (CommRingCat.of (Localization.Away (bif b then f else g)))
abbrev ι {S : Type} [CommRing S] (f g : S) (b : Bool) : Xs f g b ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away (bif b then f else g))))
end LateralTheory.E.StdCoverPf


