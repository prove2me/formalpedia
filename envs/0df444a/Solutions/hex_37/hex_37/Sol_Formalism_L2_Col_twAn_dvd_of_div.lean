-- Prove2me | solution 1 for Formalism.L2.Col.twAn_dvd_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:00:59.551558+00:00
-- url     : https://prove2.me/submissions/833f7860-0cc0-4e09-afe6-bd98a444699f

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_Col_ciIntAt_q
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_53.hex_19.Thm_Formalism_L2_Col_owedC_intCast_eq_iff
import Theorems.hex_7e.hex_04.Thm_Formalism_L2_Col_redP_intCast
import Theorems.hex_bd.hex_08.Thm_Formalism_L2_Col_redP_natCast_eq_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {P : HeightOneSpectrum (𝓞 X.E)} (hq : (qOf P).Prime) (k : ℕ) (h : IntAt P ((k : X.E) / (qOf P : X.E))) :
    qOf P ∣ k := by
  have hq0 : (qOf P : X.E) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h3 : redP P (((k : ℤ) : X.E)) = 0 := by
    have e : (((k : ℤ) : X.E)) = (qOf P : X.E) * ((k : X.E) / (qOf P : X.E)) := by push_cast; field_simp
    rw [e, reduction_mul (ciIntAt_q (P := P) (q := qOf P)) h, redP_natCast_eq_zero (ciQ_mem P), zero_mul]
  rw [redP_intCast] at h3
  have h4 := (owedC_intCast_eq_iff (A := 𝓞 X.E ⧸ P.asIdeal) hq (ciCard P) (k : ℤ) 0).1 (by rw [h3, Int.cast_zero])
  rw [sub_zero] at h4
  exact_mod_cast h4
end Formalism.L2.Col
