-- Prove2me | Definitions.hex_9d.hex_78.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsLowerEntryNeZeroOfNormCharpolyIrreducible
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_ExistsLowerEntryNeZeroOfNormCharpolyIrreducible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:34:53.648703+00:00
-- url     : https://prove2.me/theorems/9d787f08-9b3c-555f-ae3e-8708b9e4468b
-- title:
--   Exists Lower Entry Ne Zero Of Norm Charpoly Irreducible
-- statement:
--   Definitions and structural lemmas for Exists Lower Entry Ne Zero Of Norm Charpoly Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/ExistsLowerEntryNeZeroOfNormCharpolyIrreducible.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing
section BlockTri
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (Q : ι → Prop) [DecidablePred Q]
def LowZero (M : Matrix ι ι R) : Prop := ∀ j, ¬ Q j → ∀ i, Q i → M j i = 0
end BlockTri


