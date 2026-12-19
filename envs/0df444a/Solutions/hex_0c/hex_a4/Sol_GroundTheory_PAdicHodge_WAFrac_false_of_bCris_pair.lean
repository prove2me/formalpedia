-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.false_of_bCris_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:01:21.781399+00:00
-- url     : https://prove2.me/submissions/b592a23f-1c39-463c-a0fa-d135ca277fb4

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Theorems.hex_4c.hex_ca.Thm_GroundTheory_PAdicHodge_WAFrac_phiB_injective
import Theorems.hex_15.hex_37.Thm_GroundTheory_PAdicHodge_WAFrac_phiB_preperiodic_of_fixed
import Theorems.hex_53.hex_63.Thm_GroundTheory_PAdicHodge_WAFrac_exists_fixed_of_cross
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_f8.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap_padic
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_09.hex_19.Thm_GroundTheory_PAdicHodge_ACris_phiB_galB
import Theorems.hex_00.hex_0b.Thm_GroundTheory_PAdicHodge_WAFrac_algebraMap_bCris_injective
import Theorems.hex_fe.hex_1b.Thm_GroundTheory_PAdicHodge_WAFrac_algebraMap_padic_mul_periodTPlus
import Theorems.hex_f5.hex_ce.Thm_GroundTheory_PAdicHodge_WAFrac_exists_pair_away
import Theorems.hex_42.hex_01.Thm_GroundTheory_PAdicHodge_WAFrac_exists_pair_phi
import Theorems.hex_2a.hex_a0.Thm_GroundTheory_PAdicHodge_WAFrac_false_of_frac
import Theorems.hex_5b.hex_1d.Thm_GroundTheory_PAdicHodge_WAFrac_galB_injective
import Theorems.hex_2a.hex_d5.Thm_GroundTheory_PAdicHodge_WAFrac_isDomain_bCrisPlus
import Theorems.hex_9c.hex_c5.Thm_P2M_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_padic__713ecb4132bf
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_algebraMap with its own proof. -/
section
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
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField K p]
variable {K p}
variable {ε : PreTilt (normInteger K) p}
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_algebraMap (hε : PreTilt.untilt ε = 1) (x : BCrisPlus K p) :
    phiB hε (algebraMap (BCrisPlus K p) (BCris hε) x) =
      algebraMap (BCrisPlus K p) (BCris hε) (phiPlus K p x) :=
  IsLocalization.lift_eq _ x
end GroundTheory.PAdicHodge.ACris
end
end

/- Private copy of GroundTheory.PAdicHodge.ACris.phiB_periodTCris with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField F p]
variable {ε : PreTilt (normInteger F) p} (hε : PreTilt.untilt ε = 1)
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.GroundTheory.PAdicHodge.ACris.phiB_periodTCris : phiB hε (periodTCris hε) = (p : BCris hε) * periodTCris hε :=
  ((phiB_algebraMap hε _).trans
    (congrArg _ ((phiPlus_algebraMap _).trans (congrArg _ (phi_periodT_eq_mul hε))))).trans
    (by simp only [map_mul, map_natCast])
end GroundTheory.PAdicHodge.ACris
end
end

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
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution [FiniteDimensional ℚ_[p] K] {a b : BCris hε} (hb : b ≠ 0)
    (hrel : ∀ σ : Gal(PadicAlgCl p/K), galB hε σ a * b - a * galB hε σ b =
      algebraMap ℚ_[p] (BCris hε) (kummerC hε hζ σ : ℚ_[p]) * periodTCris hε * galB hε σ b * b) :
    False := by
  have := isDomain_bCris hε hζ
  obtain ⟨a', b', hb', hφ', hg'⟩ := exists_pair_phi (phiB hε) (phiB_injective hε hζ)
    (phiB_algebraMap_padic' hε) (fun σ : Gal(PadicAlgCl p/K) => galB hε σ) (fun σ => galB_injective hε σ)
    (fun σ q => galB_algebraMap_padic hε σ q) (fun σ x => (phiB_galB hε σ x).symm)
    (phiB_periodTCris hε) (phiB_preperiodic_of_fixed hε hζ) (exists_fixed_of_cross hε hζ)
    (fun σ => (kummerC hε hζ σ : ℚ_[p])) hb hrel
  have := isDomain_bCrisPlus (p := p)
  obtain ⟨α, β, hβ, hφ, hg⟩ := exists_pair_away (periodTPlus hε) (algebraMap_bCris_injective hε hζ)
    (phiPlus ℂ_[p] p) (phiB hε) (fun x => phiB_algebraMap hε x) (fun σ : Gal(PadicAlgCl p/K) => galPlus σ)
    (fun σ => galB hε σ) (fun σ x => galB_algebraMap hε σ x)
    (fun σ => algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) (kummerC hε hζ σ : ℚ_[p]) * periodTPlus hε) hb' hφ'
    (fun σ => (hg' σ).trans (by rw [algebraMap_padic_mul_periodTPlus]))
  exact false_of_frac hε hζ (K := K) hg hβ hφ
end GroundTheory.PAdicHodge.WAFrac
