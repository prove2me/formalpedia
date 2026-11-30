-- Prove2me | solution 1 for GroundTheory.PAdicHodge.invariantRing_bDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:38:00.200172+00:00
-- url     : https://prove2.me/submissions/aa846b8a-be1d-4721-aa6d-c707a2f35e31

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_b5.hex_b1.Thm_GroundTheory_PAdicHodge_bDeRham_fixed
import Theorems.hex_15.hex_2b.Thm_GroundTheory_PAdicHodge_invariantRing_eq_range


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
variable [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution :
    invariantRing Gal(PadicAlgCl p/K) ℚ_[p] 𝔹dR = (IsScalarTower.toAlgHom ℚ_[p] K 𝔹dR).range :=
  invariantRing_eq_range (bDeRham_fixed K)
end GroundTheory.PAdicHodge
