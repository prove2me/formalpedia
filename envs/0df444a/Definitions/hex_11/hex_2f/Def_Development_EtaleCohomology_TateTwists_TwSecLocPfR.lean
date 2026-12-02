-- Prove2me | Definitions.hex_11.hex_2f.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfR
-- name    : Development_EtaleCohomology_TateTwists_TwSecLocPfR
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:35.874161+00:00
-- url     : https://prove2.me/theorems/112f5db3-635b-5590-a6b8-0404728f694d
-- title:
--   Tw Sec Loc Pf R
-- statement:
--   Definitions and structural lemmas for Tw Sec Loc Pf R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwSecLocPfR.lean

import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
namespace LateralTheory.EtaleFoundations.TwSecLocPf
end LateralTheory.EtaleFoundations.TwSecLocPf
namespace LateralTheory.EtaleFoundations.TwSecLocPf
def ZarPow : Prop := ∀ (q : ℕ) [NeZero q] (V : Scheme.{0}) (ζ ξ : Prim q Γ(V, ⊤)),
  Loc V fun W h => ∃ a : (ZMod q)ˣ, (ξ.map h.appTop.hom).1 = (ζ.map h.appTop.hom).1 ^ (a : ZMod q).val
end LateralTheory.EtaleFoundations.TwSecLocPf


