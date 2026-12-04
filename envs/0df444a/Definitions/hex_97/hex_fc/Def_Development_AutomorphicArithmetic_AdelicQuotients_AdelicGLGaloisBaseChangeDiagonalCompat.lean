-- Prove2me | Definitions.hex_97.hex_fc.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdelicGLGaloisBaseChangeDiagonalCompat
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_AdelicGLGaloisBaseChangeDiagonalCompat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:33:25.409902+00:00
-- url     : https://prove2.me/theorems/97fcef0e-ffd1-54b1-a387-e87e96a0b37f
-- title:
--   Adelic GLGalois Base Change Diagonal Compat
-- statement:
--   Definitions and structural lemmas for Adelic GLGalois Base Change Diagonal Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/AdelicGLGaloisBaseChangeDiagonalCompat.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Global GroundTheory.Global.SemiLocal
open GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped ENNReal NumberField.AdeleRing TensorProduct
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end


