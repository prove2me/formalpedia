-- Prove2me | Definitions.hex_7a.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperPullbackLineBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:56.18253+00:00
-- url     : https://prove2.me/theorems/7a7599d8-5be7-4c4b-b978-b918b52ab890
-- title:
--   Proper Pullback Line Bundle
-- statement:
--   Definitions and structural lemmas for Proper Pullback Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperPullbackLineBundle.lean

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_76.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleNormalProperPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open Topology
namespace GlobalTheory.CompanionTheory.Ar.Flat.PushLoc
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξg : Spec (CommRingCat.of Ω) ⟶ Y} {e : Y ⟶ X}
def emb (hD : Dominates ξg ξ e (RingHom.id Ω)) (p : Cpt ξg) : Cpt ξ := ⟨e p.1, hD.specializes p⟩
end GlobalTheory.CompanionTheory.Ar.Flat.PushLoc


