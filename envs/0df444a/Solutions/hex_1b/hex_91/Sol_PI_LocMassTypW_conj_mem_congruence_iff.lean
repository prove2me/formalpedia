-- Prove2me | solution 1 for PI.LocMassTypW.conj_mem_congruence_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:53:17.84907+00:00
-- url     : https://prove2.me/submissions/f4a38d13-7c76-45ec-9bc6-a7869d1e663d

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Theorems.hex_ff.hex_14.Thm_P2M_PI_LocMassTypW_kv_inv__747b85f33932
import Theorems.hex_31.hex_fa.Thm_P2M_PI_LocMassTypW_kv_mul__a87a3f429537
import Theorems.hex_65.hex_ea.Thm_PI_LocMassTypW_congL_smul
import Theorems.hex_af.hex_0c.Thm_PI_LocMassTypW_congL_trans
import Theorems.hex_d7.hex_83.Thm_PI_LocMassTypW_congL_symm
import Theorems.hex_eb.hex_4c.Thm_PI_LocMassTypW_mem_congruence_subgroup_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}
namespace PI.LocMassTypW
theorem _root_.solution {g : ℕ} {r : ℕ} {P P' : Frame E n r} {κ : HA (Fv F v) σ J}
    (hκ : κ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v)
    (hc : CongL (Λ := Λ) g (ratTup (F := F) (Fv F v) (F0 P)) (κ • ratTup (F := F) (Fv F v) (F0 P')))
    {h : HA (Fv F v) σ J} (hh : h • ratTup (F := F) (Fv F v) (F0 P') = ratTup (F := F) (Fv F v) (F0 P')) :
    κ * h * κ⁻¹ ∈ K1 σ J v Λ g P ↔ h ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v := by
  constructor
  · intro hm
    have h1 := kv_mul' (kv_mul' (kv_inv' hκ) hm.1) hκ
    rwa [show κ⁻¹ * (κ * h * κ⁻¹) * κ = h by group] at h1
  · intro hK
    have hm : κ * h * κ⁻¹ ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v := kv_mul' (kv_mul' hκ hK) (kv_inv' hκ)
    refine (mem_congruence_subgroup_iff).2 ⟨hm, ?_⟩

    have h1 := congL_smul hm hc
    rw [show (κ * h * κ⁻¹) • κ • ratTup (F := F) (Fv F v) (F0 P') = κ • ratTup (F := F) (Fv F v) (F0 P') by
      rw [← mul_smul, show κ * h * κ⁻¹ * κ = κ * h by group, mul_smul, hh]] at h1
    exact congL_trans hc (congL_symm h1)
end PI.LocMassTypW
