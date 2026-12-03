-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.til_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:01:31.871592+00:00
-- url     : https://prove2.me/submissions/5c99d8e2-3149-43ed-96e2-ca0d64b51748

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ∅ SG} (hd : d.Ok) {pi : 𝓞 E}
    (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
    (hpi : ∀ P : ST, pi ∈ P.1.asIdeal)
    (hdvd : ∀ r : 𝓞 E, (∀ P : ST, r ∈ P.1.asIdeal) → pi ∣ r) :
    (d.til (ST := ST) pi).L = d.N.map ((incl E n).restrictScalars (𝓞 E)) ⊔
      Submodule.span (𝓞 E) {z0 E n (algebraMap (𝓞 E) E pi)} := by
  have hok := hd.til (ST := ST) hT hG
  have hf : ∀ (P : ST) (x : Sp E (n + 1)) (r : 𝓞 E), x ∈ tilN d.N →
      algebraMap (𝓞 E) E r = x (Fin.last n) →
      (d.til (ST := ST) pi).f P x = Ideal.Quotient.mk P.1.asIdeal (cO E pi * r) := by
    intro P x r hx hr
    have : (d.til (ST := ST) pi).f P x =
        redP P.1 (hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) x) := if_pos (le_locP _ _ hx)
    rw [this, hermStd_lastVector_apply, ← hr, ← map_mul, reduction_coe]
  ext x
  rw [hok.mem_L]
  constructor
  · rintro ⟨hx, h0⟩
    replace hx : x ∈ tilN d.N := hx
    obtain ⟨h1, r, hr⟩ := (mem_tilN _ _).1 hx
    obtain ⟨c, rfl⟩ := hdvd r fun P => by
      have := h0 P
      rw [hf P x r hx hr, Ideal.Quotient.eq_zero_iff_mem] at this
      exact (P.1.isPrime.mem_or_mem this).resolve_left (hT P)
    rw [sp_decomp x, ← hr]
    refine Submodule.add_mem_sup (Submodule.mem_map_of_mem h1) ?_
    have : algebraMap (𝓞 E) E (pi * c) • eLast E n = c • z0 E n (algebraMap (𝓞 E) E pi) := by
      rw [z0, ← algebraMap_smul E c, smul_smul, map_mul, mul_comm]
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨y0, hy0, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hlast : algebraMap (𝓞 E) E (c * pi) =
        ((incl E n).restrictScalars (𝓞 E) y0 + c • z0 E n (algebraMap (𝓞 E) E pi)) (Fin.last n) := by
      simp [z0, Algebra.smul_def]
    have hmem : (incl E n).restrictScalars (𝓞 E) y0 + c • z0 E n (algebraMap (𝓞 E) E pi) ∈
        tilN d.N := by
      rw [mem_tilN]
      refine ⟨?_, c * pi, hlast⟩
      rw [map_add, initL_osmul]
      simpa [z0] using hy0
    refine ⟨hmem, fun P => ?_⟩
    rw [hf P _ _ hmem hlast, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (hpi P))
end Deco.Ok
end Formalism.L2.Col
