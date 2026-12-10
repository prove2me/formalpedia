-- Prove2me | Definitions.hex_43.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetScaleOfTruncEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetScaleOfTruncEqZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T11:16:55.900193+00:00
-- url     : https://prove2.me/theorems/43cb1f61-d567-53fe-bdd4-34c113093612
-- title:
--   Jet Scale Of Trunc Eq Zero
-- statement:
--   Definitions and structural lemmas for Jet Scale Of Trunc Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetScaleOfTruncEqZero.lean

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.JetScaleTop
open MvPolynomial
variable {S : Type} [CommRing S] {ρ : Type}
abbrev scaleSub (c : S) : MvPolynomial ρ S →ₐ[S] MvPolynomial ρ S :=
  aeval fun i => C c * X i
end GlobalTheory.JetScaleTop


