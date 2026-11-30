-- Prove2me | Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:15:10.899906+00:00
-- url     : https://prove2.me/theorems/7f441fba-849a-507c-b0a9-30a6f1396b01
-- title:
--   Mayer Vietoris Connecting Cup Pullback
-- statement:
--   Definitions and structural lemmas for Mayer Vietoris Connecting Cup Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MayerVietorisConnectingCupPullback.lean

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ae.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAWExistsUniqueBiadditiveEtaleStatement
import Definitions.hex_81.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupLeibnizEtaleStatement
import Definitions.hex_31.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAWStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
namespace UpperTheory.MvLin
variable {R : Type} [CommRing R]
noncomputable abbrev pb {E' E : Spc} (π : E' ⟶ E) {I : Cx R} {n : ℤ} (a : Cochain ((chains R).obj E) I n) :
    Cochain ((chains R).obj E') I n :=
  (Cochain.ofHom ((chains R).map π)).comp a (zero_add n)
noncomputable abbrev pbz {E' E : Spc} (π : E' ⟶ E) {I : Cx R} {n : ℤ} (a : Cocycle ((chains R).obj E) I n) :
    Cocycle ((chains R).obj E') I n :=
  zcomp (Cocycle.ofHom ((chains R).map π)) a (zero_add n)
end UpperTheory.MvLin


