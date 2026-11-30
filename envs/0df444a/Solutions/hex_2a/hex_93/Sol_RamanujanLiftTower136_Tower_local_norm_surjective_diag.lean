-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.local_norm_surjective_diag
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:19.430317+00:00
-- url     : https://prove2.me/submissions/83227c88-ecde-432a-841a-473b1e042f8e

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower.DU136

theorem diag_mem (R : Place) (m : ℕ) (u : LocalIntegers R) :
    (!![(u : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) ∈ localStandard R m ∧
    Matrix.det (!![(u : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) = u := by
  refine ⟨⟨?_, 0, by simp⟩, by simp [Matrix.det_fin_two]⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> first | exact u.2 | exact zero_mem _ | exact one_mem _

theorem diag_unit (R : Place) (m : ℕ) (u : (LocalIntegers R)ˣ) :
    (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) ∈
        localStandard R m ∧
    (!![(((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R), 0; 0, 1] :
        Matrix (Fin 2) (Fin 2) (LocalField R)) ∈ localStandard R m ∧
    (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) *
      !![(((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R), 0; 0, 1] = 1 ∧
    Matrix.det (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] :
      Matrix (Fin 2) (Fin 2) (LocalField R)) = ((u : LocalIntegers R) : LocalField R) := by
  refine ⟨(diag_mem R m u).1, (diag_mem R m _).1, ?_, (diag_mem R m u).2⟩
  have h : ((u : LocalIntegers R) : LocalField R) *
      (((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R) = 1 := by
    have h1 : ((u : LocalIntegers R) * ((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R)) = 1 := u.mul_inv
    have h2 := congrArg (fun z : LocalIntegers R => (z : LocalField R)) h1
    exact h2
  rw [Matrix.mul_fin_two, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

end RamanujanLiftTower136.Tower.DU136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ (R : Place) (m : ℕ) (u : (LocalIntegers R)ˣ),
    (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) ∈
        localStandard R m ∧
    (!![(((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R), 0; 0, 1] :
        Matrix (Fin 2) (Fin 2) (LocalField R)) ∈ localStandard R m ∧
    (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) *
      !![(((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R), 0; 0, 1] = 1 ∧
    Matrix.det (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] :
      Matrix (Fin 2) (Fin 2) (LocalField R)) = ((u : LocalIntegers R) : LocalField R) :=
  fun R m u => RamanujanLiftTower136.Tower.DU136.diag_unit R m u
