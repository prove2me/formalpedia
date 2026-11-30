-- Prove2me | Definitions.hex_47.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:22:54.502168+00:00
-- url     : https://prove2.me/theorems/47aca4f6-a935-4b0b-a0a3-ca0a791aad1e
-- title:
--   Imports Rest Alt
-- statement:
--   Definitions and structural lemmas for Imports Rest Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsRestAlt.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver)
def NumEq.Statement : Prop :=
  ∀ (k : Type) [Field k] (N : ℕ) (Ω : Type) [Field Ω] [Algebra k Ω] (x : Fin (N + 1) → Ω)
    (pp : Ideal (Kleiman.Poly k N)) (e : ℕ) (b : Fin e → ℤ),
    Kleiman.IsSubvar x pp e →
    Kleiman.interNum pp (fun i => Kleiman.twistSys k x (b i)) =
      NumbersDVR.intNum k (pp.comap (Kleiman.oneBlock (S := k) (N := N))) (fun i (_ : Unit) => b i)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


