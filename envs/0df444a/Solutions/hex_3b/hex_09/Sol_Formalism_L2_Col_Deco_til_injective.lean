-- Prove2me | solution 1 for Formalism.L2.Col.Deco.til_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:49.445304+00:00
-- url     : https://prove2.me/submissions/de75a40a-4bde-4e4b-8076-24c5cc54a569

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
namespace Deco
theorem _root_.solution {d₁ d₂ : Deco E n ∅ SG} (h₁ : d₁.Ok) (h₂ : d₂.Ok) {pi : 𝓞 E}
    (H : d₁.til (ST := ST) pi = d₂.til (ST := ST) pi) : d₁ = d₂ := by
  have hN : d₁.N = d₂.N := by
    have hT : tilN d₁.N = tilN d₂.N := congrArg Deco.N H
    ext x
    have key : ∀ M : Submodule (𝓞 E) (Sp E n), x ∈ M ↔ incl E n x ∈ tilN M := fun M => by
      rw [mem_tilN, initL_incl, incl_last]
      exact ⟨fun h => ⟨h, 0, map_zero _⟩, fun h => h.1⟩
    rw [key, key, hT]
  apply Deco.ext
  · exact hN
  · funext P
    exact absurd P.2 (Finset.notMem_empty _)
  · funext w y
    by_cases hy : y ∈ localization₂ w.1.asIdeal d₁.N
    · have hbe := congrArg (fun e : Deco E (n + 1) ST SG => e.be w (incl E n y)) H
      have hy' : incl E n y ∈ localization₂ w.1.asIdeal (tilN d₁.N) := by
        rw [mem_localization_tilN, initL_incl, incl_last]
        exact ⟨hy, 0, 1, fun h1 => w.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
      have hy'' : incl E n y ∈ localization₂ w.1.asIdeal (tilN d₂.N) := by
        rw [← hN]
        exact hy'
      simp only [Deco.til, if_pos hy', if_pos hy'', initL_incl] at hbe
      have h2 := congrArg Fin.init hbe
      simp only [Fin.init_snoc] at h2
      exact h2
    · have hy2 : y ∉ localization₂ w.1.asIdeal d₂.N := by
        rw [← hN]
        exact hy
      rw [h₁.be_off w y hy, h₂.be_off w y hy2]
end Deco
end Formalism.L2.Col
