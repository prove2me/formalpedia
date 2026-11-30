-- Prove2me | Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- name    : Development_EtaleCohomology_EtaleSheaves_GluePf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:23:27.24694+00:00
-- url     : https://prove2.me/theorems/50235b20-cc29-592d-a317-ba649202928a
-- title:
--   Glue Pf
-- statement:
--   Definitions and structural lemmas for Glue Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
namespace LateralTheory.E.GluePf
def cmp {X : Scheme.{0}} (O : X.Opens) (hO : IsClosed (O : Set X)) : X.Opens := ⟨(O : Set X)ᶜ, hO.isOpen_compl⟩
def rg {U Y : Scheme.{0}} (u : U ⟶ Y) (h : IsOpenImmersion u) : Y.Opens := ⟨Set.range u, u.isOpenEmbedding.isOpen_range⟩
end LateralTheory.E.GluePf


