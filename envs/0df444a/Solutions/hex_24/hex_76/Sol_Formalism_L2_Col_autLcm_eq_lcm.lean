-- Prove2me | solution 1 for Formalism.L2.Col.autLcm_eq_lcm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:49:51.543048+00:00
-- url     : https://prove2.me/submissions/159fe800-ba92-4e9b-a331-6c93a12610af

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_4a.hex_ae.Thm_Formalism_L2_Col_autLcm_dvd
import Theorems.hex_f0.hex_af.Thm_Formalism_L2_Col_card_autU_dvd_autLcm
import Theorems.hex_ab.hex_cf.Thm_Formalism_L2_Col_finite_autU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
variable {E n}
namespace Formalism.L2.Col
theorem _root_.solution (hE : PosStar E) [Fintype (UniCl E n)] :
    autLcm E n = Finset.univ.lcm fun c : UniCl E n => Nat.card (autU E n (Quotient.out c)) := by
  classical
  apply Nat.dvd_antisymm
  · apply autLcm_dvd
    · apply Nat.pos_of_ne_zero
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨c, -, hc⟩
      haveI := finite_autU hE (Quotient.out c)
      exact (Nat.card_pos (α := autU E n (Quotient.out c))).ne' hc
    · intro N
      have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk'' N : UniCl E n))
      have hc : Nat.card (autU E n (Quotient.out (Quotient.mk'' N : UniCl E n))) = Nat.card (autU E n N) :=
        Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel hrel).toEquiv
      rw [← hc]
      exact Finset.dvd_lcm (Finset.mem_univ _)
  · exact Finset.lcm_dvd fun c _ => card_autU_dvd_autLcm hE _
end Formalism.L2.Col
