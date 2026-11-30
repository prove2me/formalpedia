-- Prove2me | solution 1 for GroundTheory.PAdicHodge.IsDeRham.comparison_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:35:57.186917+00:00
-- url     : https://prove2.me/submissions/8d099a83-61d0-421a-885f-9de877c06bca

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_ea.hex_7a.Thm_GroundTheory_PAdicHodge_isRegular_bDeRham
import Theorems.hex_25.hex_e1.Thm_GroundTheory_PAdicHodge_IsRegular_isAdmissible_iff_bijective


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
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] Gal(PadicAlgCl p/K) V)
variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]
omit [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge
namespace IsDeRham
theorem _root_.solution (h : IsDeRham K ρ) :
    Function.Bijective (comparison 𝔹dR ρ) :=
  ((isRegular_bDeRham K).isAdmissible_iff_bijective ρ).1 h
end IsDeRham
end GroundTheory.PAdicHodge
