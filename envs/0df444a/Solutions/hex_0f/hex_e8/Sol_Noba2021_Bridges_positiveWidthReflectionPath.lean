-- Prove2me | solution 1 for Noba2021.Bridges.positiveWidthReflectionPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:12:41.572672+00:00
-- url     : https://prove2.me/submissions/b7aa58cf-c89b-4341-a7ea-51d17f6284eb

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Theorems.hex_be.hex_22.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_post_support
import Theorems.hex_bd.hex_c5.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_regular
import Mathlib.Tactic
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2 Kyprianou.Ch08.StorageV2.DeterministicConstruction
set_option autoImplicit false

theorem solution (y : ℝ → ℝ) (a : ℝ) (hy : PathHyp y a) :
    let F := Lst y a
    let G := Rst y a
    (∀ t, y t - F t + G t ∈ Icc 0 a) ∧
    ∃ U L : StieltjesFunction ℝ, (⇑U = F) ∧ (⇑L = G) ∧
      U.measure {t : ℝ | y t - F t + G t < a} = 0 ∧
      L.measure {t : ℝ | 0 < y t - F t + G t} = 0 := by
  dsimp only
  have h := (cadlag_capped_skorokhod_fixed_point y a hy).1
  exact ⟨(fixed_point_regulators_regular y a _ _ h hy.pos hy.rc).2.2.2.2,
    fixed_point_regulators_post_support y a _ _ h hy.pos hy.rc⟩
