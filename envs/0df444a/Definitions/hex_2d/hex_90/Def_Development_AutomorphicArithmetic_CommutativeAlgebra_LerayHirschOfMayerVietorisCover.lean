-- Prove2me | Definitions.hex_2d.hex_90.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfMayerVietorisCover
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfMayerVietorisCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T23:02:58.091832+00:00
-- url     : https://prove2.me/theorems/2d906a75-b60c-5987-b0f7-232182c8936d
-- title:
--   Leray Hirsch Of Mayer Vietoris Cover
-- statement:
--   Definitions and structural lemmas for Leray Hirsch Of Mayer Vietoris Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LerayHirschOfMayerVietorisCover.lean

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
namespace UpperTheory.LHMV
variable {q : ℕ}
noncomputable def Phi (q : ℕ) {X E : Spc} (π : X ⟶ E) {m : ℕ} (d e : Fin m → ℤ) (c : ∀ j, Ht q X (d j) (e j)) (n i : ℤ)
    (a : ∀ j, Ht q E (n - d j) (i - e j)) : Ht q X n i :=
  ∑ j, ((cup q (pull _ π _ _ (a j)) (c j)).cast (by ring) (by ring) : Ht q X n i)
end UpperTheory.LHMV


