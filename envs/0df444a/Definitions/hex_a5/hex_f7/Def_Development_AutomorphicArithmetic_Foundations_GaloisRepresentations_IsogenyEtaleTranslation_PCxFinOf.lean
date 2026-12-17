-- Prove2me | Definitions.hex_a5.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PCxFinOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_PCxFinOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:49:42.514574+00:00
-- url     : https://prove2.me/theorems/a5f7ea77-7157-5b7c-a5e2-149135696849
-- title:
--   PCx Fin Of
-- statement:
--   Definitions and structural lemmas for PCx Fin Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IsogenyEtaleTranslation/PCxFinOf.lean

import Mathlib
import Definitions.hex_4f.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IsogenyEtaleTranslation_EtCancel
import Definitions.hex_e3.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PEigSame
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo
open scoped Matrix TensorProduct Classical
namespace UpperTheory.Gal.FixZ.ComplexFinitenessOfFixed
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F}
abbrev SameB (v : InfinitePlace G.F) (B : GlobalTheory.LKCx.Form G) (Kf : Subgroup G.GAf) :
    GlobalTheory.LKCx.Dat G v B.β → GlobalTheory.LKCx.Dat G v B.β → Prop :=
  GlobalTheory.LKCx.Same G v B.β B.trivAf.choose B.trivAf.choose_spec.choose B.trivAf.choose_spec.choose_spec Kf
    (KHT p G.m G.n 1 G.Fw)
def shf {β : G.Cˣ} (a : GlobalTheory.LKCx.Dat G v β) (k : G.GAf) : GlobalTheory.LKCx.Dat G v β := ((a.1.1 * k, a.1.2), a.2)
end UpperTheory.Gal.FixZ.ComplexFinitenessOfFixed
end


