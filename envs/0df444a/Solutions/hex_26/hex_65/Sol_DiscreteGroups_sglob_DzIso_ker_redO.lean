-- Prove2me | solution 1 for DiscreteGroups.sglob.DzIso.ker_redO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:42.992408+00:00
-- url     : https://prove2.me/submissions/bac2fe4d-21e0-4dd7-8afb-e1cd3a2ed1e9

import Mathlib
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
import Definitions.hex_6d.hex_d7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIsoRes
import Theorems.hex_d5.hex_3a.Thm_DiscreteGroups_sglob_DzIso_coe_toInt
import Theorems.hex_a8.hex_58.Thm_DiscreteGroups_sglob_DzIso_valuation_lt_iff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_b9.Thm_GlobalTheory_StepData_residue_eq_zero_iff_lt
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.SplitWeil GlobalTheory.StepData
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzIso
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {g : ℕ} [Fact g.Prime]
  (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
include hi
namespace DiscreteGroups.sglob.DzIso
theorem _root_.solution : RingHom.ker (redO i hi) = IsLocalRing.maximalIdeal 𝒪[w.adicCompletion E] := by
  ext y
  rw [← IsLocalRing.residue_eq_zero_iff, residue_eq_zero_iff_lt, RingHom.mem_ker]
  show PadicInt.toZMod (toInt i hi y) = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def,
    coe_toInt, ← valuation_lt_iff i hi, RingEquiv.apply_symm_apply]
end DiscreteGroups.sglob.DzIso
