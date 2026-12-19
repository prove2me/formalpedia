-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isUnit_of_forall_galB_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:18:48.528018+00:00
-- url     : https://prove2.me/submissions/04944d72-ef2d-46b3-abb6-0b7fa5e02093

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_84.hex_77.Thm_GroundTheory_PAdicHodge_ACris_exists_unramified_twist
import Theorems.hex_57.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_twist
import Theorems.hex_ad.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic_bdRPlus
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (hST : SenTateCharacters p)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K] {b : BCris hε}
    (hb0 : b ≠ 0)
    (hb : ∀ σ : Gal(PadicAlgCl p/K), ∃ q : ℚ_[p], galB hε σ b = algebraMap ℚ_[p] (BCris hε) q * b) :
    IsUnit b := by
  have hy0 : iotaB hε hζ b ≠ 0 := (map_ne_zero_iff _ (iotaB_injective hε hζ)).2 hb0
  obtain ⟨i, u, hyu, L, -, hL, f, c, ψ, hf, huL, hc⟩ := exists_unramified_twist hε hζ hST hy0
    (fun σ => by
      obtain ⟨q, hq⟩ := hb σ
      refine ⟨q, ?_⟩
      rw [← iotaB_galB (K := K) hε hζ σ b, hq, map_mul, iotaB_algebraMap_padic_bdRPlus])
  exact isUnit_of_twist hε hζ (L := L) hb0 hyu hf huL hc
end GroundTheory.PAdicHodge.ACris
