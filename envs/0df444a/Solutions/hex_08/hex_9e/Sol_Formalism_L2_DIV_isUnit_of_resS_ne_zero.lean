-- Prove2me | solution 1 for Formalism.L2.DIV.isUnit_of_resS_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:12:22.345699+00:00
-- url     : https://prove2.me/submissions/e33abaae-0caf-4903-8650-c689841921db

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_cd.hex_49.Thm_Formalism_L2_DIV_resS_adS_eq_zero
import Theorems.hex_30.hex_b3.Thm_Formalism_L2_DIV_isUnit_intAd
import Theorems.hex_0f.hex_ed.Thm_Formalism_L2_DIV_exists_overPl
import Theorems.hex_e4.hex_03.Thm_Formalism_L2_DIV_sigS_coe
import Theorems.hex_ea.hex_a2.Thm_Formalism_L2_DIV_sigS_sigS
import Theorems.hex_11.hex_29.Thm_Formalism_L2_DIV_resS_sigS_eq_zero_iff
import Theorems.hex_48.hex_b0.Thm_Formalism_L2_DIV_isConjPl_conjPl
import Theorems.hex_5a.hex_1d.Thm_Formalism_L2_DIV_exists_adele_of_fixed
import Theorems.hex_9c.hex_6e.Thm_Formalism_L2_DIV_mem_intAd_of_tmul_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.DIV
theorem _root_.solution (hc : CMData F E) (c : intAf F E) (h : ∀ PP : Pl E, resS F PP c ≠ 0) :
    IsUnit c := by
  obtain ⟨a, ha⟩ := exists_adele_of_fixed hc ((c * sigS hc c : intAf F E) : E ⊗[F] Af F) (by
    rw [← sigS_coe, map_mul, sigS_sigS, mul_comm])
  have haI : a ∈ intAd F := mem_intAd_of_tmul_mem (E := E) a (by rw [← ha]; exact (c * sigS hc c).2)
  have hN : c * sigS hc c = adS F E ⟨a, haI⟩ := Subtype.ext ha
  have hu : IsUnit (⟨a, haI⟩ : intAd F) := by
    refine isUnit_intAd _ fun v => ?_
    obtain ⟨PP, hPP⟩ := exists_overPl (E := E) v
    have hle : Valued.v (a v) ≤ 1 := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (haI v)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have h0 := resS_adS_eq_zero PP v hPP ⟨a, haI⟩ hlt
    rw [← hN, map_mul] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact h PP h1
    · exact h (conjPl PP) ((resS_sigS_eq_zero_iff hc (isConjPl_conjPl PP).symm c).1 h1)
  have : IsUnit (c * sigS hc c) := by rw [hN]; exact hu.map _
  exact isUnit_of_mul_isUnit_left this
end Formalism.L2.DIV
