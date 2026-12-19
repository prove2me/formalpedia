-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.phiB_preperiodic_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:58:34.527614+00:00
-- url     : https://prove2.me/submissions/594c085e-2e6f-4953-b9a7-e489335f9c36

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Theorems.hex_bd.hex_7a.Thm_GroundTheory_PAdicHodge_ACris_bCris_fixed_mem_maxUnramified
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_7d.hex_61.Thm_GroundTheory_PAdicHodge_exists_iterate_eq_of_algebraic
import Theorems.hex_9c.hex_c5.Thm_P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf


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
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 4000000
include hζ
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] (μ : BCris hε) (hμ : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ μ = μ) :
    ∃ n d, 0 < d ∧ (phiB hε)^[n + d] μ = (phiB hε)^[n] μ := by
  obtain ⟨k, -, hk⟩ := bCris_fixed_mem_maxUnramified hε hζ μ hμ
  let ιA : BCris hε →ₐ[ℚ_[p]] 𝔹dR :=
    { toRingHom := iotaB hε hζ, commutes' := iotaB_algebraMap_padic hε hζ }
  let φA : BCris hε →ₐ[ℚ_[p]] BCris hε :=
    { toRingHom := phiB hε, commutes' := phiB_algebraMap_padic' hε }
  have halg : IsAlgebraic ℚ_[p] (ιA μ) := by
    change IsAlgebraic ℚ_[p] (iotaB hε hζ μ)
    rw [hk]
    exact (Algebra.IsAlgebraic.isAlgebraic k).algHom
      ((IsScalarTower.toAlgHom ℚ_[p] 𝔹 𝔹dR).comp (algClToBdR p))
  exact exists_iterate_eq_of_algebraic ιA (iotaB_injective hε hζ) φA halg
end GroundTheory.PAdicHodge.WAFrac
