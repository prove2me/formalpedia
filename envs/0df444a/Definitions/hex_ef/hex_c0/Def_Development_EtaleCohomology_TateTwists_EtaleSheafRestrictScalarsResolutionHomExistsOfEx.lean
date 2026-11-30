-- Prove2me | Definitions.hex_ef.hex_c0.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
-- name    : Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:11.258285+00:00
-- url     : https://prove2.me/theorems/efc00936-1442-43e8-84f1-f0532841fbb0
-- title:
--   Etale Sheaf Restrict Scalars Resolution Hom Exists Of Ex
-- statement:
--   Definitions and structural lemmas for Etale Sheaf Restrict Scalars Resolution Hom Exists Of Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsResolutionHomExistsOfEx.lean

import Definitions.hex_90.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsInjectiveResolutionHomE
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.Algebra.Homology.Localization
import Mathlib.CategoryTheory.Abelian.Injective.Extend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
def EtaleSheafRestrictScalarsFunctorExact : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S),
    PreservesFiniteLimits (restr φ) ∧ PreservesFiniteColimits (restr φ)
end LateralTheory.EtaleFoundations


