-- Prove2me | Definitions.hex_a0.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_BijOfIso
-- name    : Development_EtaleCohomology_EtaleSheaves_BijOfIso
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T16:14:30.845877+00:00
-- url     : https://prove2.me/theorems/a05ab73f-ca31-5fde-ac32-6bc271e2d1c9
-- title:
--   Bij Of Iso
-- statement:
--   Definitions and structural lemmas for Bij Of Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BijOfIso.lean

import Definitions.hex_ce.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_PushColim
import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut LateralTheory.E.KillCokPf.Asm
namespace LateralTheory.E.KernelLocalization
abbrev pr {ι : Type} (E : ι → CommRingCat.{0}) (j : ι) : CommRingCat.of (∀ k, E k) ⟶ E j :=
  CommRingCat.ofHom (Pi.evalRingHom (fun k => E k) j)
end LateralTheory.E.KernelLocalization


