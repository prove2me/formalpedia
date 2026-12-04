-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.toBDeRhamPlus_factorial_mul_dpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:18.395196+00:00
-- url     : https://prove2.me/submissions/08b229c4-72b6-43f8-8646-3bb1d25fea10

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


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
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (x : AInf ℂ_[p] p) (n : ℕ) :
    toBDeRhamPlus (normInteger ℂ_[p]) p ((n.factorial : 𝔸) * dpow (n + 1) x) =
      algebraMap ℚ 𝔹 (1 / (n + 1 : ℚ)) * wittToBDeRhamPlus (normInteger ℂ_[p]) p x ^ (n + 1) := by
  have hu : IsUnit ((n + 1 : ℕ) : 𝔹) := by
    have := (isUnit_natCast (K := ℂ_[p]) (p := p) (Nat.succ_ne_zero n)).map
      (toBDeRhamPlus (normInteger ℂ_[p]) p)
    rwa [map_natCast] at this
  apply hu.mul_left_cancel
  have e1 : ((n + 1 : ℕ) : 𝔹) * algebraMap ℚ 𝔹 (1 / (n + 1 : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ 𝔹), ← map_mul, ← map_one (algebraMap ℚ 𝔹)]
    congr 1
    push_cast
    field_simp
  calc ((n + 1 : ℕ) : 𝔹) * toBDeRhamPlus (normInteger ℂ_[p]) p ((n.factorial : 𝔸) * dpow (n + 1) x)
      = toBDeRhamPlus (normInteger ℂ_[p]) p (((n + 1 : ℕ) : 𝔸) * ((n.factorial : 𝔸) * dpow (n + 1) x)) := by
        rw [map_mul (toBDeRhamPlus (normInteger ℂ_[p]) p) ((n + 1 : ℕ) : 𝔸), map_natCast]
    _ = toBDeRhamPlus (normInteger ℂ_[p]) p (algebraMap (AInf ℂ_[p] p) 𝔸 x ^ (n + 1)) := by
        rw [← mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ, factorial_mul_dpow]
    _ = wittToBDeRhamPlus (normInteger ℂ_[p]) p x ^ (n + 1) := by rw [map_pow]; rfl
    _ = ((n + 1 : ℕ) : 𝔹) * (algebraMap ℚ 𝔹 (1 / (n + 1 : ℚ)) *
        wittToBDeRhamPlus (normInteger ℂ_[p]) p x ^ (n + 1)) := by rw [← mul_assoc, e1, one_mul]
end GroundTheory.PAdicHodge.ACris
