-- Prove2me | solution 1 for Formalism.L2.Col.nz_one_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:35:45.33974+00:00
-- url     : https://prove2.me/submissions/8ad715c9-d775-4c7c-862a-6a745341706b

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_83.hex_8f.Thm_Formalism_L2_Col_nz_exists_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_21.hex_ac.Thm_Formalism_L2_Col_hStd_isSymm
import Theorems.hex_9d.hex_61.Thm_Formalism_L2_Col_hStd_trace_pos
import Theorems.hex_5c.hex_38.Thm_Formalism_L2_Col_isometry_unipotent_mod_eq_one
import Theorems.hex_0b.hex_57.Thm_Formalism_L2_Col_mem_autLat
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    {w : Ideal (𝓞 E)} (hw : w ≠ ⊤) {g : ℕ} (hg : g.Prime) (hgw : (g : 𝓞 E) ∈ w) (hbig : finrank ℚ E + 1 < g)
    {z : 𝓞 E} (hz : star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1) (h1 : z - 1 ∈ w) : z = 1 := by
  have hz0 : ((z : 𝓞 E) : E) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz
    exact zero_ne_one hz
  obtain ⟨z', hz'1, hz'⟩ := nz_exists_inv hz
  set γ : Sp E 1 ≃ₗ[E] Sp E 1 := LinearEquiv.smulOfNeZero E (Sp E 1) ((z : 𝓞 E) : E) hz0 with hγdef
  have hγx : ∀ x : Sp E 1, γ x = ((z : 𝓞 E) : E) • x := fun x => rfl
  have hγo : ∀ x : Sp E 1, γ x = z • x := fun x => by
    rw [hγx]
    exact (algebraMap_smul E z x)
  have hiso : γ ∈ isom (hStd E 1) := by
    intro x y
    rw [hγx, hγx, hStd_apply, hStd_apply, ← one_mul (∑ i, star (x i) * y i), ← hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    ring
  have haut : γ ∈ autLat (stdLat E 1) := by
    rw [mem_autLat]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      show γ x ∈ stdLat E 1
      rw [hγo]
      exact (stdLat E 1).smul_mem z hx
    · intro x hx
      refine ⟨z' • x, (stdLat E 1).smul_mem z' hx, ?_⟩
      show γ (z' • x) = x
      rw [hγo, smul_smul, mul_comm, hz'1, one_smul]
  have huni : UnipMod w (stdLat E 1) γ := by
    refine ⟨haut, 1, fun x hx => ?_⟩
    rw [pow_one]
    have : ((((γ : Sp E 1 →ₗ[E] Sp E 1) : Module.End E (Sp E 1)) - 1) : Module.End E (Sp E 1)) x = (z - 1) • x := by
      show γ x - x = (z - 1) • x
      rw [hγo, sub_smul, one_smul]
    rw [this]
    exact Submodule.smul_mem_smul h1 hx
  have hfr : finrank E (Sp E 1) = 1 := by simp
  have hone : γ = 1 := isometry_unipotent_mod_eq_one (hStd E 1) hStd_isSymm (hStd_trace_pos hconj) stdLat_lattice hw hg hgw
    (by rw [hfr, mul_one]; exact hbig) hiso huni
  have h2 := congrArg (fun e : Sp E 1 ≃ₗ[E] Sp E 1 => e (fun _ => 1) 0) hone
  have h3 : ((z : 𝓞 E) : E) = 1 := by simpa [hγx] using h2
  apply RingOfIntegers.coe_injective
  show ((z : 𝓞 E) : E) = ((1 : 𝓞 E) : E)
  rw [h3]
  exact (map_one (algebraMap (𝓞 E) E)).symm
end Formalism.L2.Col
