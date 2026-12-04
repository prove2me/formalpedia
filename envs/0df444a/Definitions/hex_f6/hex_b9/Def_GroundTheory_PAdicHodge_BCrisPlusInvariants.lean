-- Prove2me | Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
-- name    : GroundTheory_PAdicHodge_BCrisPlusInvariants
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:34:04.969964+00:00
-- url     : https://prove2.me/theorems/f6b961b4-e82d-5b84-9ed8-a87d9f9a5563
-- title:
--   BCris Plus Invariants
-- statement:
--   Definitions and structural lemmas for BCris Plus Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisPlusInvariants.lean

import Mathlib
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_9a.hex_1d.Def_GroundTheory_PAdicHodge_BCrisGalois
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_40.hex_81.Thm_GroundTheory_PAdicHodge_ACris_iota_padicInt
import Theorems.hex_7a.hex_48.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap
import Theorems.hex_28.hex_93.Thm_GroundTheory_PAdicHodge_AInf_isAdicComplete_p
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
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
namespace GroundTheory.PAdicHodge
open _root_.WittVector Polynomial
namespace ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "φW" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
section Teichmuller
end Teichmuller
section Padic
def padicIntToBCrisPlus : ℤ_[p] →+* BCrisPlus ℂ_[p] p :=
  (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)).comp
    ((algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p)).comp
      (IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p))
theorem isUnit_p_bCrisPlus : IsUnit ((p : ℕ) : BCrisPlus ℂ_[p] p) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p)
theorem isUnit_padicIntToBCrisPlus {x : ℤ_[p]} (hx : x ≠ 0) : IsUnit (padicIntToBCrisPlus x) := by
  rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hx).isUnit.map _).mul (isUnit_p_bCrisPlus.pow _)
def padicToBCrisPlus : ℚ_[p] →+* BCrisPlus ℂ_[p] p :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (S := ℚ_[p]) (g := padicIntToBCrisPlus)
    fun y => isUnit_padicIntToBCrisPlus (nonZeroDivisors.coe_ne_zero y)
instance algebraPadicBCrisPlus : Algebra ℚ_[p] (BCrisPlus ℂ_[p] p) := padicToBCrisPlus.toAlgebra
theorem iotaPlus_algebraMap_padic (q : ℚ_[p]) :
    iotaPlus ℂ_[p] p (algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q) = algebraMap ℚ_[p] 𝔹 q := by
  have h : (iotaPlus ℂ_[p] p).comp padicToBCrisPlus = algebraMap ℚ_[p] 𝔹 := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, padicToBCrisPlus, IsLocalization.lift_eq, padicIntToBCrisPlus,
      iotaPlus_algebraMap]
    exact iota_padicInt x
  exact RingHom.congr_fun h q
def iotaPlusAlg : BCrisPlus ℂ_[p] p →ₐ[ℚ_[p]] 𝔹 :=
  { iotaPlus ℂ_[p] p with commutes' := iotaPlus_algebraMap_padic }
theorem frobenius_padicIntToWitt (a : ℤ_[p]) :
    φW (IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p a) =
      IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p a := by
  have := AInf.isAdicComplete_p (K := ℂ_[p]) (p := p)
  exact RingHom.congr_fun (ringHom_ext_padicInt
    ((φW : AInf ℂ_[p] p →+* AInf ℂ_[p] p).comp (IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p))
    (IsPerfectoidField.padicIntToWitt (K := ℂ_[p]) p)) a
theorem phiPlus_algebraMap_padic (q : ℚ_[p]) :
    phiPlus ℂ_[p] p (algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q) =
      algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q := by
  have h : (phiPlus ℂ_[p] p).comp padicToBCrisPlus = padicToBCrisPlus := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, padicToBCrisPlus, IsLocalization.lift_eq, padicIntToBCrisPlus,
      phiPlus_algebraMap, phi_algebraMap]
    rw [frobenius_padicIntToWitt]
  exact RingHom.congr_fun h q
def phiPlusAlg : BCrisPlus ℂ_[p] p →ₐ[ℚ_[p]] BCrisPlus ℂ_[p] p :=
  { phiPlus ℂ_[p] p with commutes' := phiPlus_algebraMap_padic }
end Padic
section Unramified
def algClInBCrisPlus : Subalgebra ℚ_[p] (PadicAlgCl p) :=
  (iotaPlusAlg (p := p)).range.comap (algClToBdR p)
end Unramified
section Invariants
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable [FiniteDimensional ℚ_[p] K]
end Invariants
end ACris
end GroundTheory.PAdicHodge


