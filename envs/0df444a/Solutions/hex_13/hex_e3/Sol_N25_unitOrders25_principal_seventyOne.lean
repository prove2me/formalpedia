-- Prove2me | solution 1 for N25.unitOrders25_principal_seventyOne
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:58:11.812205+00:00
-- url     : https://prove2.me/submissions/2832275b-bf2c-4978-be75-91265ddbea3a

import Mathlib
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Theorems.hex_3d.hex_9e.Thm_N25_Endgame_cuspChoice25_spec
import Theorems.hex_0d.hex_df.Thm_N25_unitOrders25_annihilator_certificate
import Theorems.hex_cf.hex_e2.Thm_N25_unitOrders25_principal_combination
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Definitions.hex_24.hex_b0.Def_ModularCurve_ComplexPlaceDictionaryOf
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_exists_ringHom_place_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_27.hex_02.Thm_ModularCurve_ord_eq_neg_width_of_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_8a.hex_b9.Thm_ModularCurve_exists_tendsto_realizeOf_mul_exp_of_not_mem_toValuationSubring
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Definitions.hex_33.hex_e4.Def_ModularCurve_SiegelFunction
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Theorems.hex_18.hex_9c.Thm_ModularCurve_realizeOf_eq_div
import Theorems.hex_8e.hex_86.Thm_ModularCurve_exists_complexPlaceDictionaryOf
import Theorems.hex_fe.hex_bd.Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_pt_eq_of_mem

set_option autoImplicit false

open AlgebraicCurve N25.Endgame

namespace N25

theorem _root_.solution (i j : Fin 5) :
    Divisor.IsPrincipal ((71 : ℤ) •
      (Finsupp.single (pG25 i) 1-Finsupp.single (pG25 j) 1)) := by
  classical
  let C : Fin 5 → Fin 5 → ℤ :=
    ![![0,0,0,0,0], ![12,1,17,26,0], ![1,6,31,14,0],
      ![17,31,30,25,0], ![26,14,25,9,0]]
  have hc := unitOrders25_annihilator_certificate
  change ∀ i j k : Fin 5, (∑ r : Fin 5, (C j r-C i r)*unitOrders25 r k) =
    71*((if k=i then 1 else 0)-(if k=j then 1 else 0)) at hc
  have hp := unitOrders25_principal_combination (fun r => C j r-C i r)
  have hinj : Function.Injective pG25 := cuspChoice25_spec.2.2.1
  have heq : (∑ r : Fin 5, (C j r-C i r) •
      ∑ k : Fin 5, Finsupp.single (pG25 k) (unitOrders25 r k)) =
      (71 : ℤ) • (Finsupp.single (pG25 i) 1-Finsupp.single (pG25 j) 1) := by
    ext P
    by_cases hP : ∃ k : Fin 5, P = pG25 k
    · obtain ⟨k, rfl⟩ := hP
      simpa [Finset.sum_apply, Finsupp.single_apply, hinj.eq_iff, eq_comm]
        using hc i j k
    · have hn (k : Fin 5) : pG25 k ≠ P := by
        intro h
        exact hP ⟨k,h.symm⟩
      simp [Finset.sum_apply, hn]
  rwa [heq] at hp

end N25
