-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isDeRham_iff_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:38:06.693172+00:00
-- url     : https://prove2.me/submissions/5bdb420a-15ff-457f-aad1-667a4012208b

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_b5.hex_b1.Thm_GroundTheory_PAdicHodge_bDeRham_fixed
import Theorems.hex_ff.hex_4f.Thm_GroundTheory_PAdicHodge_isAdmissible_iff_finrank_DBK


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
omit [FiniteDimensional ℚ_[p] V]
namespace GroundTheory.PAdicHodge
theorem _root_.solution : IsDeRham K ρ ↔ finrank K (DdR K ρ) = finrank ℚ_[p] V :=
  isAdmissible_iff_finrank_DBK ρ (bDeRham_fixed K)
end GroundTheory.PAdicHodge
