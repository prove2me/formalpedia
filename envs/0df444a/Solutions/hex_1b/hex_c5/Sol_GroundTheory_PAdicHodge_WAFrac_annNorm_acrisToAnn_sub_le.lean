-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annNorm_acrisToAnn_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:07:19.556343+00:00
-- url     : https://prove2.me/submissions/f09c0473-472f-4b4c-bb2c-05e86233e5f8

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
variable (hσ : (p : ℝ)⁻¹ ≤ σ0)
include hσ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (a : ACris ℂ_[p] p) {c : ACrisZero ℂ_[p] p} {N : ℕ}
    (hc : a - algebraMap _ (ACris ℂ_[p] p) c ∈ Ideal.span {(p : ACris ℂ_[p] p) ^ N})
    (r : AnnRad ρ0 σ0) :
    (𝓣).annNorm ρ0 σ0 r (acrisToAnn hσ a - awayToAnn ρ0 σ0 (c : 𝔸)) ≤ (r : ℝ) ^ N :=
  annNorm_acrisToAnnFun_sub_le hσ a hc r
end GroundTheory.PAdicHodge.WAFrac
