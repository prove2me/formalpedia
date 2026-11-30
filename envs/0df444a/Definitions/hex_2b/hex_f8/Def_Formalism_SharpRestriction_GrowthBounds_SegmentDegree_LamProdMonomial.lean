-- Prove2me | Definitions.hex_2b.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamProdMonomial
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamProdMonomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:15.681047+00:00
-- url     : https://prove2.me/theorems/2bf8a68b-1a96-51ca-a3d6-9323accaead8
-- title:
--   Lam Prod Monomial
-- statement:
--   Definitions and structural lemmas for Lam Prod Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamProdMonomial.lean

import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
section LamAbs
variable {R : Type} [CommRing R] {F : Type} [Field F] {σ τ : Type} {J : ℕ}
abbrev lam_ph (g : Fin J → σ → τ) (e : Fin J → σ → ℕ) (j : Fin J) : MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun v => (X (g j v) : MvPolynomial τ R) ^ e j v
end LamAbs
end Formalism.MainNotions.SelectionLemmas.Pf


