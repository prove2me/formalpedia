-- Prove2me | Definitions.hex_4d.hex_e8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PNuInt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PNuInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:47:01.740073+00:00
-- url     : https://prove2.me/theorems/4de8afc2-f815-5900-baf2-bfc732434a3f
-- title:
--   PNu Int
-- statement:
--   Definitions and structural lemmas for PNu Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PNuInt.lean

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open GlobalTheory.HeckeApprox
open UpperTheory.Gal.Int.Geo (Integ)
open scoped TensorProduct
namespace UpperTheory.Gal.G3
variable {p : ℕ} [Fact p.Prime]
def DvdInt (g : ℤ) (a : AfP p) : Prop := ∃ t : AfP p, IsIntAf t ∧ a = (g : AfP p) * t
end UpperTheory.Gal.G3
end


