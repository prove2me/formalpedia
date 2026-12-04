-- Prove2me | Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
-- name    : GroundTheory_PAdicHodge_BCrisEigen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:17:43.52536+00:00
-- url     : https://prove2.me/theorems/fdc51824-b2c5-58b1-8d8a-eca8c17943ea
-- title:
--   BCris Eigen
-- statement:
--   Definitions and structural lemmas for BCris Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigen.lean

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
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
namespace ACris
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable (p) in

def SenTateCharacters : Prop :=
  ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (η : Gal(PadicAlgCl p/K) →* ℚ_[p]ˣ), Continuous η →
    ∀ x : ℂ_[p], x ≠ 0 → (∀ σ, σ • x = algebraMap ℚ_[p] ℂ_[p] (η σ) * x) →
      (η '' {σ | ∀ u ∈ unramifiedClosure p, σ u = u}).Finite
end ACris
end GroundTheory.PAdicHodge


