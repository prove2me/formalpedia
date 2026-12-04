-- Prove2me | solution 1 for Formalism.L2.Col.ChainCounts.be_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:24:54.957727+00:00
-- url     : https://prove2.me/submissions/5b65854e-57d5-4e64-8947-2242a4b1117f

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_ff.hex_08.Thm_P2M_Formalism_L2_Col_ChainCounts_mem_localization_of_smul_mem__f04ca9c88b1f
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Col.ChainCounts
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col.ChainCounts
theorem _root_.solution {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {d : Deco E n ST SG} (hd : d.Ok) (w : SG) (hU : UnifAt w.1)
    {y y' : Sp E n} (hy : ((qOf w.1 : ℕ) : E) • y ∈ d.at w.1) (hy' : ((qOf w.1 : ℕ) : E) • y' ∈ d.at w.1)
    (h : d.be w (((qOf w.1 : ℕ) : E) • y) = d.be w (((qOf w.1 : ℕ) : E) • y')) : y - y' ∈ d.at w.1 := by
  have hq : ((qOf w.1 : ℕ) : E) ≠ 0 := qOf_ne_zero w.1
  have hzm : ((qOf w.1 : ℕ) : E) • y - ((qOf w.1 : ℕ) : E) • y' ∈ d.at w.1 := sub_mem hy hy'
  have hbe : d.be w (((qOf w.1 : ℕ) : E) • y - ((qOf w.1 : ℕ) : E) • y') = 0 := by
    have h1 := hd.be_add w _ hzm _ hy'
    rw [sub_add_cancel, h] at h1
    exact (add_eq_right.mp h1.symm)
  obtain ⟨s, hs, hsz⟩ := (mem_locP w.1 d.N _).1 hzm
  have hbe2 : d.be w (s • (((qOf w.1 : ℕ) : E) • y - ((qOf w.1 : ℕ) : E) • y')) = 0 := by
    rw [hd.be_smul w s _ hzm, hbe, smul_zero]
  have hker := hd.be_ker w _ hsz hbe2
  have key : ((qOf w.1 : ℕ) : E)⁻¹ • (s • (((qOf w.1 : ℕ) : E) • y - ((qOf w.1 : ℕ) : E) • y')) ∈ localization₂ w.1.asIdeal d.N := by
    refine Submodule.smul_induction_on hker (fun a ha x hx => ?_) (fun x x' hx hx' => ?_)
    · have hI := hU (algebraMap (𝓞 E) E a) (IntAt.coe _ a)
        (by rw [reduction_coe]; exact Ideal.Quotient.eq_zero_iff_mem.2 ha)
      obtain ⟨r, s', hs', hr⟩ := hI
      refine (mem_locP w.1 d.N _).2 ⟨s', hs', ?_⟩
      have e1 : s' • (((qOf w.1 : ℕ) : E)⁻¹ • (a • x)) = r • x := by
        rw [algebra_compatible_smul E a x, algebra_compatible_smul E s', algebra_compatible_smul E r, smul_smul, smul_smul]
        congr 1
        rw [← hr]
        ring
      rw [e1]
      exact d.N.smul_mem r hx
    · rw [smul_add]
      exact add_mem hx hx'
  have key2 : s • (((qOf w.1 : ℕ) : E)⁻¹ • (((qOf w.1 : ℕ) : E) • y - ((qOf w.1 : ℕ) : E) • y')) ∈ localization₂ w.1.asIdeal d.N := by
    rw [algebra_compatible_smul E s, smul_smul, mul_comm, ← smul_smul, ← algebra_compatible_smul E s]
    exact key
  have := mem_localization_of_smul_mem₂ w.1 d.N hs key2
  rwa [smul_sub, inv_smul_smul₀ hq, inv_smul_smul₀ hq] at this
end Formalism.L2.Col.ChainCounts
