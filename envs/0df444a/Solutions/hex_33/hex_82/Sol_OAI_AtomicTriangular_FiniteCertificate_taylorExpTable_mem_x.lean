-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.taylorExpTable_mem_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:40:33.188445+00:00
-- url     : https://prove2.me/submissions/d3546a78-2b3f-4acf-b231-481e1946d1cc

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011
import Definitions.hex_01.hex_03.Def_OAIQ257X020
import Theorems.hex_f5.hex_8f.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_12_mem_x
import Theorems.hex_fa.hex_05.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_13_mem_x
import Theorems.hex_70.hex_86.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_1_mem_x
import Theorems.hex_0b.hex_cc.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_3_mem_x
import Theorems.hex_05.hex_46.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_4_mem_x
import Theorems.hex_f6.hex_d2.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_7_mem_x
import Theorems.hex_56.hex_41.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_0_9_mem_x
import Theorems.hex_a6.hex_3b.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_12_mem_x
import Theorems.hex_e6.hex_86.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_13_mem_x
import Theorems.hex_b0.hex_09.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_1_mem_x
import Theorems.hex_9c.hex_3d.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_3_mem_x
import Theorems.hex_2c.hex_f9.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_4_mem_x
import Theorems.hex_d0.hex_98.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_7_mem_x
import Theorems.hex_ea.hex_00.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp0_1_9_mem_x
import Theorems.hex_81.hex_67.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_12_mem_x
import Theorems.hex_74.hex_46.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_13_mem_x
import Theorems.hex_99.hex_b3.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_1_mem_x
import Theorems.hex_33.hex_39.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_3_mem_x
import Theorems.hex_fd.hex_3a.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_4_mem_x
import Theorems.hex_72.hex_6e.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_7_mem_x
import Theorems.hex_ad.hex_b4.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_0_9_calc_x
import Theorems.hex_37.hex_32.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_12_mem_x
import Theorems.hex_07.hex_5a.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_13_mem_x
import Theorems.hex_6f.hex_ad.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_1_mem_x
import Theorems.hex_33.hex_c0.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_3_mem_x
import Theorems.hex_07.hex_be.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_4_mem_x
import Theorems.hex_98.hex_90.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_7_mem_x
import Theorems.hex_ef.hex_d8.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_9_mem_x

section
-- module Solutions.OAIQ250_TR.Triangular_Certificate_WaveIntervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators Topology
open Complex Filter Set

noncomputable section
open scoped BigOperators

namespace AtomicTriangular.Interval

lemma RI.mem_pow {a : RI} {x : ℝ} (hx : a.Mem x) (n : ℕ) : (a.pow n).Mem (x^n) := by
  induction n with
  | zero => simpa [RI.pow] using RI.mem_point 1
  | succ n ih => simpa [RI.pow,pow_succ] using RI.mem_mul ih hx

lemma RI.mem_invPos {a : RI} {x : ℝ} (hx : a.Mem x) (ha : 0 < a.lo) :
    a.invPos.Mem x⁻¹ := by
  have halo : (0:ℝ) < a.lo := by exact_mod_cast ha
  have hsx : 0 < (scale:ℝ)*x := halo.trans_le hx.1
  have hahi : (0:ℝ) < a.hi := hsx.trans_le hx.2
  have hahi' : (0:ℤ) < a.hi := by exact_mod_cast hahi
  have hl := (div_floor_bounds (scale^2) a.hi hahi').1
  have hu := (div_floor_bounds (scale^2) a.lo ha).2
  push_cast at hl hu
  have hlow : (((scale^2/a.hi:ℤ):ℝ)) ≤ (scale:ℝ)^2/((scale:ℝ)*x) := by
    exact ((le_div_iff₀ hahi).mpr hl).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hsx hx.2)
  have hupp : (scale:ℝ)^2/((scale:ℝ)*x) ≤ (((scale^2/a.lo+1:ℤ):ℝ)) := by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) halo hx.1).trans
      ((div_le_iff₀ halo).mpr (by simpa only [Int.cast_add,Int.cast_one] using hu))
  have heq : (scale:ℝ)^2/((scale:ℝ)*x) = (scale:ℝ)*x⁻¹ := by
    field_simp [ne_of_gt scale_pos]
  simpa only [heq,RI.Mem,RI.invPos] using And.intro hlow hupp

end AtomicTriangular.Interval

noncomputable section
open scoped BigOperators

noncomputable section
open scoped BigOperators Topology
open Finset Filter

noncomputable section
open scoped BigOperators

noncomputable section

noncomputable section
open scoped BigOperators

noncomputable section
open scoped BigOperators

noncomputable section

noncomputable section
open scoped BigOperators FourierTransform

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex

lemma dampingBox_mem (q : Fin 2) : (dampingBox q).Mem (damping q) := by
  unfold dampingBox damping h H
  split_ifs
  · simpa using RI.mem_divNat (RI.mem_point 17) (by norm_num : 0<(50:ℕ))
  · simpa using RI.mem_divNat (RI.mem_point 27) (by norm_num : 0<(50:ℕ))
lemma realFrequencyBox_mem (j : Fin 31) : (realFrequencyBox j).Mem (frequency j) := by
  have hh := RI.mem_divNat (RI.mem_point ((j.val:ℤ)-15)) (by norm_num : 0<(18:ℕ))
  simpa only [realFrequencyBox, frequency, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    Nat.cast_ofNat] using hh

lemma denBox_mem (q : Fin 2) (j : Fin 31) :
    (denBox q j).Mem (waveDen (damping q) (frequency j)) := by
  exact RI.mem_add (RI.mem_pow (dampingBox_mem q) 2) (RI.mem_pow (realFrequencyBox_mem j) 2)
lemma denBox_pos (q : Fin 2) (j : Fin 31) : 0 < (denBox q j).lo := by
  revert q j
  decide +kernel
lemma xwaveBox_mem (q : Fin 2) (j : Fin 31) :
    (xwaveBox q j).Mem (Xwave (damping q) (frequency j)) := by
  unfold Xwave
  rw [div_eq_mul_inv]
  exact RI.mem_mul (by simpa using RI.mem_divNat (RI.mem_point 4) (by norm_num : 0<(3:ℕ)))
    (RI.mem_invPos (denBox_mem q j) (denBox_pos q j))

lemma zetaBox_mem (q v : Fin 2) (j : Fin 31) :
    (zetaBox q v j).Mem (zeta (damping q) (damping v) (frequency j)) := by
  have hh := CI.mem_add (CI.mem_ofReal (RI.mem_neg
    (RI.mem_mul (realFrequencyBox_mem j) (xwaveBox_mem q j))))
    (CI.mem_mul CI.mem_imag (CI.mem_ofReal
      (RI.mem_sub (RI.mem_mul (dampingBox_mem q) (xwaveBox_mem q j)) (dampingBox_mem v))))
  simpa only [zetaBox,zeta,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul] using hh

lemma wavePhaseBox_mem (q v : Fin 2) (j : Fin 31) :
    (wavePhaseBox q v j).Mem (I*Real.pi*zeta (damping q) (damping v) (frequency j)) :=
  CI.mem_mul (CI.mem_mul CI.mem_imag (CI.mem_ofReal piBox_mem)) (zetaBox_mem q v j)
end AtomicTriangular.FiniteCertificate
end
end
end
end
end
end
end
end
end
end
end

end OAI
end

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma taylorPhaseBox_mem (q branch : Fin 2) (j : Fin 31) :
    (taylorPhaseBox q branch j).Mem (taylorPhase q branch (frequency j)) := by
  unfold taylorPhaseBox taylorPhase
  split_ifs
  · exact CI.mem_sub (CI.mem_mul (CI.mem_mul CI.mem_imag (CI.mem_ofReal piBox_mem)) (CI.mem_ofReal (realFrequencyBox_mem j)))
      (CI.mem_ofReal (RI.mem_mul piBox_mem (RI.mem_sub (dampingBox_mem q) (dampingBox_mem 0))))
  · exact wavePhaseBox_mem q 0 j

lemma taylorPhase1_0_calc (j : Fin 31) : taylorPhaseBox 1 0 j = taylorPhase1_0 j := by
  revert j
  decide +kernel
lemma taylorPhase1_0_mem (j : Fin 31) : (taylorPhase1_0 j).Mem (taylorPhase 1 0 (frequency j)) := by
  rw [← taylorPhase1_0_calc]
  exact taylorPhaseBox_mem 1 0 j

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorExp10
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma taylorExp1_0_9_mem (j : Fin 31) : (taylorExp1_0_9 j).Mem (exp (taylorPhase 1 0 (frequency j)*((9:ℤ):ℂ))) := by
  rw [← taylorExp1_0_9_calc_x]
  exact CI.mem_exp_checked (CI.mem_mul (taylorPhase1_0_mem j) (CI.mem_point 9)) (by
    revert j
    decide +kernel)

end AtomicTriangular.FiniteCertificate
end

end OAI
end

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorExp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma taylorExpTable_mem_x_oai (q br : Fin 2) (n : Fin 7) (j : Fin 31) :
    (taylorExpTable q br n j).Mem (exp (taylorPhase q br (frequency j)*(nearNode n:ℂ))) := by
  fin_cases q <;> fin_cases br <;> fin_cases n
  · exact taylorExp0_0_1_mem_x j
  · exact taylorExp0_0_3_mem_x j
  · exact taylorExp0_0_4_mem_x j
  · exact taylorExp0_0_7_mem_x j
  · exact taylorExp0_0_9_mem_x j
  · exact taylorExp0_0_12_mem_x j
  · exact taylorExp0_0_13_mem_x j
  · exact taylorExp0_1_1_mem_x j
  · exact taylorExp0_1_3_mem_x j
  · exact taylorExp0_1_4_mem_x j
  · exact taylorExp0_1_7_mem_x j
  · exact taylorExp0_1_9_mem_x j
  · exact taylorExp0_1_12_mem_x j
  · exact taylorExp0_1_13_mem_x j
  · exact taylorExp1_0_1_mem_x j
  · exact taylorExp1_0_3_mem_x j
  · exact taylorExp1_0_4_mem_x j
  · exact taylorExp1_0_7_mem_x j
  · exact taylorExp1_0_9_mem j
  · exact taylorExp1_0_12_mem_x j
  · exact taylorExp1_0_13_mem_x j
  · exact taylorExp1_1_1_mem_x j
  · exact taylorExp1_1_3_mem_x j
  · exact taylorExp1_1_4_mem_x j
  · exact taylorExp1_1_7_mem_x j
  · exact taylorExp1_1_9_mem_x j
  · exact taylorExp1_1_12_mem_x j
  · exact taylorExp1_1_13_mem_x j
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.taylorExpTable_mem_x_oai := @OAI.AtomicTriangular.FiniteCertificate.taylorExpTable_mem_x_oai
