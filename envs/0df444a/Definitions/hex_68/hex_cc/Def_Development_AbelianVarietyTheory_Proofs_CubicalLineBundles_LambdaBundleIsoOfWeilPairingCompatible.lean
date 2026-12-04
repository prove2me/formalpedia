-- Prove2me | Definitions.hex_68.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LambdaBundleIsoOfWeilPairingCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LambdaBundleIsoOfWeilPairingCompatible
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T09:49:58.118352+00:00
-- url     : https://prove2.me/theorems/68cc8c50-61f1-5075-8a2c-a31b6cbef2ec
-- title:
--   Lambda Bundle Iso Of Weil Pairing Compatible
-- statement:
--   Definitions and structural lemmas for Lambda Bundle Iso Of Weil Pairing Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/LambdaBundleIsoOfWeilPairingCompatible.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_58.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoCubeLBOfWeilIsAdjoint
import Definitions.hex_8e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LamIsoOfPairings
import Definitions.hex_e3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawTrivialityOnDenseFibresProductAbelianStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
namespace GlobalTheory.CM.LamOfWeil
open ReciprocityTheory.ChartRestriction.G.Out CommutatorPairing DescentPairing IsoDescent
section
variable {S : Scheme.{0}} {A T T' : Over S} [GrpObj A] [IsCommMonObj A]
abbrev sqφ (a b : T ⟶ A) : ULift.{0} (Finset (Fin 2)) → (T.left ⟶ A.left) := fun I => (psum A ![a, b] I.down).left
abbrev sqε : ULift.{0} (Finset (Fin 2)) → ℤ := fun I => (-1) ^ (2 - I.down.card)
end
variable {k : Type} [Field k] {X Y : Over (Sp k)} [GrpObj X] [GrpObj Y]
end GlobalTheory.CM.LamOfWeil
namespace GlobalTheory.CM
open LamOfWeil IsoDescent
end GlobalTheory.CM
end


