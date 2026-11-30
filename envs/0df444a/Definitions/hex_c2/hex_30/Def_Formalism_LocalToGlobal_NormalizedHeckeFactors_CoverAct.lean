-- Prove2me | Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:17:06.66389+00:00
-- url     : https://prove2.me/theorems/c2308444-7002-42a7-ac75-2c1fd3f246ae
-- title:
--   Cover Act
-- statement:
--   Definitions and structural lemmas for Cover Act, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverAct.lean

import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
namespace Formalism.L2.NCov
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] {S : Set (End K V)} [IsLocalRing O]
end Formalism.L2.NCov
namespace Formalism.L2
variable {D : D7} {M : MtFam D}
def SplitEx (D : D7) : Prop :=
  ∀ v : PlE D.host, IsSplitPl D.host v → ∃ (s : SplitPlace D.host.E)
    (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)), IsConjPl D.host v s.w ∧ IsUnif D.host.E s.v ϖ
def etaN (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl) : ℚ := etaC T.B j w (goodPts T j w)
end Formalism.L2


