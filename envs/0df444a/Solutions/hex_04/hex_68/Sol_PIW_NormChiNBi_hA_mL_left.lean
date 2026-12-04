-- Prove2me | solution 1 for PIW.NormChiNBi.hA_mL_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:30.63416+00:00
-- url     : https://prove2.me/submissions/30695015-94aa-479b-b764-8852e1b9c2fd

import Definitions.hex_d6.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiNCut
import Definitions.hex_de.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterNormMatrixInverse_FmatMulInv
import Theorems.hex_34.hex_f7.Thm_PIW_NormChiNBi_hA_add_left
import Theorems.hex_76.hex_3f.Thm_PIW_NormChiNBi_hA_zero_left
import Theorems.hex_52.hex_66.Thm_PIW_NormChiNBi_hA_smul_left
import Theorems.hex_50.hex_59.Thm_PIW_NormChiNBi_sigA_int
import Theorems.hex_89.hex_18.Thm_PIW_NormChiNBi_hA_int
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open PIW PIW.NormChiNBi
variable (I : AutInst)
namespace PIW.NormChiNBi
theorem _root_.solution (m : ℕ) {δ w : VA I} (hδ : δ ∈ mL I m) (hw : w ∈ I.Lf) :
    ∃ t ∈ IntAf I.F I.E, hA I δ w = (m : I.E ⊗[I.F] Af I.F) * t := by
  have hδ' : δ ∈ Submodule.span (IntAf I.F I.E)
      {y | ∃ x ∈ I.Lf, y = (m : I.E ⊗[I.F] Af I.F) • x} := hδ
  clear hδ
  induction hδ' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨hA I x w, hA_int I hx hw, by rw [hA_smul_left, map_natCast]⟩
  | zero => exact ⟨0, zero_mem _, by rw [hA_zero_left, mul_zero]⟩
  | add u v _ _ hu hv =>
    obtain ⟨t₁, ht₁, e₁⟩ := hu
    obtain ⟨t₂, ht₂, e₂⟩ := hv
    exact ⟨t₁ + t₂, add_mem ht₁ ht₂, by rw [hA_add_left, e₁, e₂, mul_add]⟩
  | smul c u _ hu =>
    obtain ⟨t, ht, e⟩ := hu
    exact ⟨sigA I c * t, mul_mem (sigA_int I c.2) ht, by rw [Subring.smul_def, hA_smul_left, e]; ring⟩
end PIW.NormChiNBi
