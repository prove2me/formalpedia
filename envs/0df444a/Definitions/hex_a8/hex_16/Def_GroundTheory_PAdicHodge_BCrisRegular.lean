-- Prove2me | Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
-- name    : GroundTheory_PAdicHodge_BCrisRegular
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:52:50.375819+00:00
-- url     : https://prove2.me/theorems/a8167b09-3abe-516d-87a0-90bccc8da019
-- title:
--   BCris Regular
-- statement:
--   Definitions and structural lemmas for BCris Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisRegular.lean

import Mathlib
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_e3.hex_e2.Thm_GroundTheory_PAdicHodge_ACris_iota_periodT
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
section AwayLift
variable {R F : Type*} [CommRing R] [CommRing F] {t : R} (f : R →+* F) (ht : IsUnit (f t))
end AwayLift
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hζ in

theorem isUnit_iotaPlus_periodT :
    IsUnit (((algebraMap 𝔹 𝔹dR).comp (iotaPlus ℂ_[p] p))
      (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε))) := by
  rw [RingHom.comp_apply, iotaPlus_algebraMap, iota_periodT]
  exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective 𝔹 𝔹dR)).2
    (fontaineT_ne_zero hε hζ))
def iotaB : BCris hε →+* 𝔹dR :=
  Localization.awayLift ((algebraMap 𝔹 𝔹dR).comp (iotaPlus ℂ_[p] p))
    (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (periodT hε)) (isUnit_iotaPlus_periodT hε hζ)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
end ACris
end GroundTheory.PAdicHodge


