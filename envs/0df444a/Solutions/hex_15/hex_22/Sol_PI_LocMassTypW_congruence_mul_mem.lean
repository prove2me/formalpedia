-- Prove2me | solution 1 for PI.LocMassTypW.congruence_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:41:23.467695+00:00
-- url     : https://prove2.me/submissions/3889c72c-bc38-4608-98df-cbf55b370f61

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Theorems.hex_31.hex_fa.Thm_P2M_PI_LocMassTypW_kv_mul__a87a3f429537
import Theorems.hex_65.hex_ea.Thm_PI_LocMassTypW_congL_smul
import Theorems.hex_af.hex_0c.Thm_PI_LocMassTypW_congL_trans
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
theorem _root_.solution {g : ℕ} {r : ℕ} {P : Frame E n r} {a b : HA (Fv F v) σ J}
    (ha : a ∈ K1 σ J v Λ g P) (hb : b ∈ K1 σ J v Λ g P) : a * b ∈ K1 σ J v Λ g P := by
  rw [mem_congruence_subgroup_iff] at *
  refine ⟨kv_mul' ha.1 hb.1, ?_⟩
  rw [mul_smul]
  exact congL_trans ha.2 (congL_smul ha.1 hb.2)
end PI.LocMassTypW
