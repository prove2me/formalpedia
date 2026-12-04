-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.offdiag_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:55.913346+00:00
-- url     : https://prove2.me/submissions/f6f656a0-0a0e-4045-8e7b-309acb35190c

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution (p : D.what₂.Tau → ℕ) (τ : D.what₂.Tau) (k : Matrix (Fin m) (Fin m) ℂ)
    (hk : k * sgnDiag p τ = sgnDiag p τ * k) (i j : Fin m) (hij : ((i : ℕ) < p τ ↔ ¬ (j : ℕ) < p τ)) : k i j = 0 := by
  have h := congrFun (congrFun hk i) j
  rw [sgnDiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  by_cases hi : (i : ℕ) < p τ
  · have hj : ¬ (j : ℕ) < p τ := hij.mp hi
    rw [if_pos hi, if_neg hj] at h
    linear_combination (-1 / 2 : ℂ) * h
  · have hj : (j : ℕ) < p τ := by by_contra hj; exact hi (hij.mpr hj)
    rw [if_neg hi, if_pos hj] at h
    linear_combination (1 / 2 : ℂ) * h
end Formalism.IndefR.Fock.IoExist
