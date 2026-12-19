-- Prove2me | solution 1 for KrennGu.NoGo64.eqSystem_no_solution_6_4_pureCore
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T21:32:53.033173+00:00
-- url     : https://prove2.me/submissions/5647aa68-e273-4172-89be-1262f05f49a8

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
import Definitions.hex_d5.hex_29.Def_KrennGu_NoGo64_Bridge
import Theorems.hex_c8.hex_ce.Thm_KrennGu_NoGo64_pureCore_class_0
import Theorems.hex_c1.hex_80.Thm_KrennGu_NoGo64_pureCore_class_1
import Theorems.hex_b9.hex_95.Thm_KrennGu_NoGo64_pureCore_class_2
import Theorems.hex_6d.hex_0b.Thm_KrennGu_NoGo64_pureCore_class_3
import Theorems.hex_bb.hex_62.Thm_KrennGu_NoGo64_pureCore_class_4
import Theorems.hex_7d.hex_42.Thm_KrennGu_NoGo64_pureCore_class_5
import Theorems.hex_d6.hex_53.Thm_KrennGu_NoGo64_pureCore_class_6
import Theorems.hex_d9.hex_ba.Thm_KrennGu_NoGo64_pureCore_class_7
import Theorems.hex_db.hex_1d.Thm_KrennGu_NoGo64_pureCore_class_8
import Theorems.hex_50.hex_85.Thm_KrennGu_NoGo64_pureCore_class_9
import Theorems.hex_6a.hex_5b.Thm_KrennGu_NoGo64_pureCore_class_10
import Theorems.hex_8b.hex_2c.Thm_KrennGu_NoGo64_pureCore_class_11
import Theorems.hex_63.hex_df.Thm_KrennGu_NoGo64_pureCore_class_12
import Theorems.hex_46.hex_e4.Thm_KrennGu_NoGo64_pureCore_class_13
import Theorems.hex_7e.hex_c4.Thm_KrennGu_NoGo64_pureCore_class_14
import Theorems.hex_de.hex_72.Thm_KrennGu_NoGo64_pureCore_class_15
import Theorems.hex_30.hex_8a.Thm_KrennGu_NoGo64_pureCore_class_16
import Theorems.hex_a1.hex_c0.Thm_KrennGu_NoGo64_pureCore_class_17
import Theorems.hex_8c.hex_ce.Thm_KrennGu_NoGo64_pureCore_class_18
import Theorems.hex_29.hex_aa.Thm_KrennGu_NoGo64_pureCore_class_19
import Theorems.hex_6e.hex_30.Thm_KrennGu_NoGo64_pureCore_class_20
import Theorems.hex_52.hex_8f.Thm_KrennGu_NoGo64_pureCore_class_21
import Theorems.hex_4c.hex_6c.Thm_KrennGu_NoGo64_pureCore_class_22
import Theorems.hex_a4.hex_ee.Thm_KrennGu_NoGo64_pureCore_class_23
import Theorems.hex_8c.hex_94.Thm_KrennGu_NoGo64_pureCore_class_24
import Theorems.hex_10.hex_3a.Thm_KrennGu_NoGo64_pureCore_class_25
import Theorems.hex_d0.hex_c5.Thm_KrennGu_NoGo64_pureCore_class_26
import Theorems.hex_02.hex_9e.Thm_KrennGu_NoGo64_pureCore_class_27
import Theorems.hex_11.hex_3e.Thm_KrennGu_NoGo64_pureCore_class_28
import Theorems.hex_c1.hex_4f.Thm_KrennGu_NoGo64_pureCore_class_29
import Theorems.hex_2f.hex_71.Thm_KrennGu_NoGo64_pureCore_class_30
import Theorems.hex_d4.hex_b3.Thm_KrennGu_NoGo64_pureCore_class_31

set_option autoImplicit false

open KrennGu KrennGu.NoGo64 in
theorem solution {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (S : Fin 6 → Fin 6) (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (S u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    False := by
  obtain ⟨pv, pc, t, ht_mem, hS_eq⟩ := exists_perm_canonS S
  have hW' : EqSystemN 6 4 (relabelW W pv pc) := eqSystemN_6_4_relabel W pv pc hW
  have hpure' := relabel_pureCore W pv pc S v_of hpure
  rw [hS_eq] at hpure'
  simp only [canonSList, List.mem_cons, List.not_mem_nil, or_false] at ht_mem
  rcases ht_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact KrennGu.NoGo64.pureCore_class_0 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_1 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_2 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_3 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_4 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_5 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_6 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_7 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_8 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_9 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_10 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_11 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_12 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_13 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_14 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_15 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_16 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_17 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_18 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_19 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_20 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_21 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_22 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_23 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_24 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_25 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_26 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_27 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_28 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_29 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_30 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
  · exact KrennGu.NoGo64.pureCore_class_31 (relabelW W pv pc) hW' (fun u c => pv.symm (v_of (pv u) (pc c))) hpure'
