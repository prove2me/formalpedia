-- Prove2me | solution 1 for GroundTheory.PAdicHodge.grEquiv_tBdR_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:58.868903+00:00
-- url     : https://prove2.me/submissions/bc4a4441-c18c-45c3-801b-37fa14f03a68

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Theorems.hex_ca.hex_eb.Thm_GroundTheory_PAdicHodge_grMap_tBdR_gal_smul
import Theorems.hex_6a.hex_b8.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_grEquiv_mk
import Theorems.hex_e7.hex_ce.Thm_GroundTheory_PAdicHodge_gal_smul_mem_fil
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR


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
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) {i : ℤ}
    (x : IsPerfectoidField.fil ℂ_[p] p i) :
    IsPerfectoidField.grEquiv maximalIdeal_eq_span_tBdR i
        (Submodule.Quotient.mk ⟨σ • (x : 𝔹dR), gal_smul_mem_fil σ x.2⟩) =
      cpTwistRep L i σ
        (IsPerfectoidField.grEquiv maximalIdeal_eq_span_tBdR i (Submodule.Quotient.mk x)) := by
  rw [IsPerfectoidField.grEquiv_mk, IsPerfectoidField.grEquiv_mk, grMap_tBdR_gal_smul]
end GroundTheory.PAdicHodge
