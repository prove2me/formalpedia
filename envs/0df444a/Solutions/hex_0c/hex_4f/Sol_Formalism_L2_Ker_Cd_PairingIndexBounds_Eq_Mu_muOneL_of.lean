-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu.muOneL_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:43:46.598721+00:00
-- url     : https://prove2.me/submissions/b24cd744-c407-4162-a3c4-91fb3f81af57

import Definitions.hex_16.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuConc
import Definitions.hex_f0.hex_f4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuFinal
import Theorems.hex_cf.hex_86.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_signData_of
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_e7.hex_f3.Thm_Formalism_L2_Ker_Base_thZero_ne_zero
import Theorems.hex_d8.hex_24.Thm_Formalism_L2_Ker_Cd_Base_latAll
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Ker_Cd_Base_thZeroMem
import Theorems.hex_f4.hex_09.Thm_Formalism_L2_Ker_Cd_Base_thZero_ne_zero
import Theorems.hex_9b.hex_21.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_ac.hex_46.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_negOneNorm
import Theorems.hex_bf.hex_ae.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_star_int
import Theorems.hex_41.hex_a8.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_mulO_la
import Theorems.hex_fa.hex_48.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_mulO_rowP
import Theorems.hex_61.hex_6d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowProjection_mem_lattice
import Theorems.hex_22.hex_f3.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowProjection_orthogonal
import Theorems.hex_51.hex_e2.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowProjection_rowProjection
import Theorems.hex_23.hex_54.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowSw_form
import Theorems.hex_df.hex_e5.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowSw_la
import Theorems.hex_42.hex_ac.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowSw_p
import Theorems.hex_4f.hex_e7.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_rowSw_sw
import Theorems.hex_27.hex_a2.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_admissible_of_integral_conj_le
import Theorems.hex_4c.hex_06.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_sd0
import Theorems.hex_80.hex_9c.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_tripleData_of
import Theorems.hex_d8.hex_16.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_exists_e
import Theorems.hex_62.hex_27.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleMu_eq_one
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
open Formalism.L2.PairingIndexBounds.Eq.Mu Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (h0 : δ ≠ 0) (B : Cd.Base D cc δ)
    (hS : B.StdOK) : MuOneL B := by
  intro N N' L L₁ hN hN' hL hL₁
  have hLat := B.latAll hcc hδ h0
  have hT := tripleData_of hLat (admissible_of_integral_conj_le hN hN' (sd0 N) (sd0 N')) (admissible_of_integral_conj_le hN hN' hL (sd0 N'))
    (admissible_of_integral_conj_le hN hN' hL₁ (sd0 N'))
  obtain ⟨S₂, hS₂⟩ := (repsExist _ _ _ hT.i₁₂).1
  obtain ⟨S₃, hS₃⟩ := (repsExist _ _ _ hT.i₂₃).1
  refine ⟨S₂, S₃, hS₂, hS₃, ?_⟩
  obtain ⟨e, he, e21, e31, e32⟩ := exists_e hT
  obtain ⟨l, s, -, hl⟩ := J.negOneNorm D (4 * e) (by omega)
  obtain ⟨l', hl'⟩ := J.star_int l
  have hF : ∃ F ∈ fixedBy (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau N N') (TaylorLogMetric.al D B.tor)
      (TaylorLogMetric.La D B.tor (StandardLatticesGL3.stdL D N) (StandardLatticesGL3.stdL D N')), F ≠ 0 :=
    ⟨B.thZero N N', (B.thZeroMem hS N N').2, B.thZero_ne_zero hS N N'⟩
  have hemb : ∀ τ x, (B.tor).emb τ x = TaylorLogMetric.embT D τ x := fun _ _ => rfl
  refine tripleMu_eq_one hT hF (signData_of B.tor (rowP N N') (rowSw N N') rowProjection_rowProjection (rowProjection_orthogonal _) (rowSw_sw hN')
    (rowSw_p hN') (rowSw_form hN' _) mulO_rowP ?_ e e21 e31 e32 l s l' hl hl') hS₂ hS₃
  intro Λ hΛ
  rcases hΛ with rfl | rfl | rfl
  · exact ⟨fun x hx => rowProjection_mem_lattice B.tor hemb hx, fun x hx => rowSw_la B.tor hemb hx,
      fun r x hx => mulO_la B.tor hemb r hx,
      Formalism.L2.Ker.Cd.IntegralLatticeDensity.hermitian_form_integral_values D cc hcc δ hδ h0 N N' _ _ (admissible_of_integral_conj_le hN hN' (sd0 N) (sd0 N'))⟩
  · exact ⟨fun x hx => rowProjection_mem_lattice B.tor hemb hx, fun x hx => rowSw_la B.tor hemb hx,
      fun r x hx => mulO_la B.tor hemb r hx,
      Formalism.L2.Ker.Cd.IntegralLatticeDensity.hermitian_form_integral_values D cc hcc δ hδ h0 N N' _ _ (admissible_of_integral_conj_le hN hN' hL (sd0 N'))⟩
  · exact ⟨fun x hx => rowProjection_mem_lattice B.tor hemb hx, fun x hx => rowSw_la B.tor hemb hx,
      fun r x hx => mulO_la B.tor hemb r hx,
      Formalism.L2.Ker.Cd.IntegralLatticeDensity.hermitian_form_integral_values D cc hcc δ hδ h0 N N' _ _ (admissible_of_integral_conj_le hN hN' hL₁ (sd0 N'))⟩
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
