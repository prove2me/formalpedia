-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.hermitian_part_levi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:58:03.091858+00:00
-- url     : https://prove2.me/submissions/e71f505c-5e58-4a46-af22-1902e0720050

import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_3e.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoApply
import Definitions.hex_8b.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichApply
import Definitions.hex_17.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPartLevi
import Theorems.hex_13.hex_e9.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_hpk_col_eI
import Theorems.hex_5a.hex_e8.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_hpk_col_esI
import Theorems.hex_b4.hex_9d.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_hpk_row_eI
import Theorems.hex_f8.hex_c2.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_hpk_row_esI
import Theorems.hex_65.hex_f9.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_sandwich_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Matrix
noncomputable section
namespace Formalism.QuantumDeterminants
namespace WeylGroupFacts
variable {k r : ℕ}
theorem hpk_row (i m : Fin (2 * r + k + 1)) :
    Hpk k r i m = if m = tau k r i then sgn k r i else 0 := by
  have hi := i.isLt
  have hm := m.isLt
  unfold Hpk tau sgn
  simp only [Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (exfalso; omega) | norm_num
end WeylGroupFacts
end Formalism.QuantumDeterminants
end
end
section
open Matrix
noncomputable section
namespace Formalism.QuantumDeterminants
namespace WeylGroupFacts
variable {k r : ℕ}
theorem hpk_mul_apply (A : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (i j : Fin (2 * r + k + 1)) : (Hpk k r * A) i j = sgn k r i * A (tau k r i) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (tau k r i)]
  · rw [hpk_row, if_pos rfl]
  · intro p hp
    rw [hpk_row, if_neg hp, zero_mul]
end WeylGroupFacts
end Formalism.QuantumDeterminants
end
end
section
open Matrix
noncomputable section
namespace Formalism.QuantumDeterminants
namespace WeylGroupFacts
variable {k r : ℕ}
theorem sgn_mul_self (i : Fin (2 * r + k + 1)) : sgn k r i * sgn k r i = 1 := by
  unfold sgn
  split_ifs <;> norm_num
end WeylGroupFacts
end Formalism.QuantumDeterminants
end
end
section
open Matrix
noncomputable section
namespace Formalism.QuantumDeterminants
namespace WeylGroupFacts
variable {k r : ℕ}
theorem sgn_tau (i : Fin (2 * r + k + 1)) : sgn k r (tau k r i) = sgn k r i := by
  have hi := i.isLt
  simp only [sgn, tau, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (exfalso; omega) | norm_num
end WeylGroupFacts
end Formalism.QuantumDeterminants
end
end
section
open Matrix
noncomputable section
namespace Formalism.QuantumDeterminants
namespace WeylGroupFacts
variable {k r : ℕ}
theorem tau_tau (i : Fin (2 * r + k + 1)) : tau k r (tau k r i) = i := by
  have hi := i.isLt
  apply Fin.ext
  simp only [tau, Fin.val_mk]
  split_ifs <;> omega
end WeylGroupFacts
end Formalism.QuantumDeterminants
end
end
section
open Matrix
noncomputable section
namespace Formalism.QuantumDeterminants
namespace WeylGroupFacts
variable {k r : ℕ}
end WeylGroupFacts
end Formalism.QuantumDeterminants
end
end
section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem hpk_inv' (k r : ℕ) : (Hpk k r)⁻¹ = Hpk k r :=
  Matrix.inv_eq_left_inv (Formalism.QuantumDeterminants.WeylGroupFacts.hpk_sq (k := k) (r := r))
end Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
end
end
section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem hpartLevi : HpartLevi := by
  intro k r j hj a b
  have ha := a.isLt
  have hb := b.isLt
  have hcI : (starRingEnd ℂ) (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    rw [map_div₀, map_one, map_mul, Complex.conj_I, map_ofNat, mul_neg, div_neg]
  have hc2 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext p q <;>
    simp only [hpart1, hpart2, hpk_inv', Matrix.conjTranspose_single, star_one, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.add_apply, sandwich_apply, hpk_col_eI, hpk_row_eI, hpk_col_esI, hpk_row_esI] <;>
    simp only [levi, Matrix.of_apply, Matrix.single_apply, eI, esI, Fin.ext_iff, Fin.val_castLE, smul_eq_mul,
      Matrix.smul_apply] <;>
    split_ifs <;> first | (exfalso; omega) | skip
  all_goals first
    | (exfalso; omega)
    | (simp; done)
    | (simp [Complex.conj_I]; done)
    | (simp [Complex.conj_I]; ring; done)
    | (simp only [mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, map_neg, hcI, hc2, neg_neg,
        neg_mul] <;> ring)
end Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
theorem solution : Formalism.FourierDecayAlt.P.WirtingerOperators.HpartLevi := by
  exact Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.hpartLevi
