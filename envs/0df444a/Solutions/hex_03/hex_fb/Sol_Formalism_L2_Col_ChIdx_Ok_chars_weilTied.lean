-- Prove2me | solution 1 for Formalism.L2.Col.ChIdx.Ok.chars_weilTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:59:31.472615+00:00
-- url     : https://prove2.me/submissions/3143473b-0172-4b3b-b5ff-c44f47fef228

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_e4.hex_04.Thm_Formalism_L2_Col_ciIntAt_div
import Theorems.hex_fc.hex_15.Thm_Formalism_L2_Col_ciIntAt_sub
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Col_redP_sub
import Theorems.hex_7c.hex_39.Thm_Formalism_L2_Col_ciIntAt_intCast
import Theorems.hex_7e.hex_04.Thm_Formalism_L2_Col_redP_intCast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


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
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)
variable {Ch}
open Classical
namespace Formalism.L2.Col
namespace ChIdx.Ok
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
    {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m}
    {m2 : ℕ} (hL : L.Ok Ch sel mu cst G m2) : Ch.WeilTied G.σ₀ G.xi0 := by
  intro w c b h
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
  let P : rowSG Pr sel mu := ⟨w.1, Finset.mem_union_left _ w.2⟩
  have hq := ciQ_mem (E := X.E) w.1
  have hu := ciQ_notMem_sq hX hPr w.2
  have hq0 : (qOf w.1 : X.E) ≠ 0 := ciQ_ne_zero hu
  have hy : IntAt w.1 (algebraMap (𝓞 X.E) X.E y) := IntAt.coe w.1 y
  have h1 := hL.psi0 P (algebraMap (𝓞 X.E) X.E y) w.2 hy
  have hD : cst.D P = 1 := hL.depthG P w.2
  have hxi : IntAt w.1 G.xi0 := (hL.xiUnitAtPrime P).1
  have e2 : G.xi0 * (algebraMap (𝓞 X.E) X.E y / (qOf w.1 : X.E)) - (b : X.E) / (qOf w.1 : X.E) =
      (G.xi0 * algebraMap (𝓞 X.E) X.E y - (b : X.E)) / (qOf w.1 : X.E) := by ring
  have hab : IntAt P.1 (G.xi0 * (algebraMap (𝓞 X.E) X.E y / (qOf w.1 : X.E)) - (b : X.E) / (qOf P.1 : X.E) ^ cst.D P) := by
    rw [hD, pow_one]
    show IntAt w.1 (G.xi0 * (algebraMap (𝓞 X.E) X.E y / (qOf w.1 : X.E)) - (b : X.E) / (qOf w.1 : X.E))
    rw [e2]
    refine ciIntAt_div hq hu (ciIntAt_sub (hxi.mul hy) (ciIntAt_intCast b)) ?_
    rw [redP_sub (hxi.mul hy) (ciIntAt_intCast b), reduction_mul hxi hy, redP_intCast, reduction_coe, h, sub_self]
  have ha : IntAt P.1 ((qOf P.1 : X.E) ^ cst.D P * (algebraMap (𝓞 X.E) X.E y / (qOf w.1 : X.E))) := by
    rw [hD, pow_one]
    show IntAt w.1 ((qOf w.1 : X.E) * (algebraMap (𝓞 X.E) X.E y / (qOf w.1 : X.E)))
    rw [mul_div_cancel₀ _ hq0]
    exact hy
  have h2 := hL.weil P _ b ha hab
  rw [h1, hD, pow_one] at h2
  have e : psi0P Ch P.1 (redP P.1 (algebraMap (𝓞 X.E) X.E y)) = Ch.psi0 w (Ideal.Quotient.mk w.1.asIdeal y) := by
    show psi0P Ch w.1 (redP w.1 (algebraMap (𝓞 X.E) X.E y)) = _
    unfold psi0P
    rw [dif_pos w.2, reduction_coe]
  rw [e] at h2
  exact h2
end ChIdx.Ok
end Formalism.L2.Col
