-- Prove2me | solution 1 for Formalism.L2.Col.posStar_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:10.870405+00:00
-- url     : https://prove2.me/submissions/5feb6081-fd65-4a85-ba77-2885d774da5f

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (h : ∀ (τ : E →+* ℂ) (a : E), τ (star a) = starRingEnd ℂ (τ a)) :
    PosStar E := by
  intro a ha
  have h1 : ((Algebra.trace ℚ E (star a * a) : ℚ) : ℂ) =
      ((∑ τ : E →ₐ[ℚ] ℂ, Complex.normSq (τ a) : ℝ) : ℂ) := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := E) ℂ (x := star a * a)
    rw [eq_ratCast] at this
    rw [this, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, show τ (star a) = starRingEnd ℂ (τ a) from h τ.toRingHom a, mul_comm,
      Complex.mul_conj]
  have h2 : (0 : ℝ) < ∑ τ : E →ₐ[ℚ] ℂ, Complex.normSq (τ a) := by
    apply Finset.sum_pos
    · intro τ _
      exact Complex.normSq_pos.2 (by simpa using ha)
    · have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
      exact Finset.univ_nonempty
  have h3 : ((Algebra.trace ℚ E (star a * a) : ℚ) : ℝ) = ∑ τ : E →ₐ[ℚ] ℂ, Complex.normSq (τ a) := by
    exact_mod_cast h1
  rw [← h3] at h2
  exact_mod_cast h2
end Formalism.L2.Col
