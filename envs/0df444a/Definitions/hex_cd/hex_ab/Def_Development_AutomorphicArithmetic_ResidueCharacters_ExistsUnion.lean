-- Prove2me | Definitions.hex_cd.hex_ab.Def_Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:02:31.381324+00:00
-- url     : https://prove2.me/theorems/cdab1948-f5a9-4a81-a99e-87eede8b6b22
-- title:
--   Exists Union
-- statement:
--   Definitions and structural lemmas for Exists Union, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/ExistsUnion.lean

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
namespace UpperTheory.N
def CycAt {D : D7} (N : ℕ) (i : D.nd.Loc) : Prop :=
  ∀ (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw),
    Cyc N (D.nbr i w hw).Kw C.LL
end UpperTheory.N
end


