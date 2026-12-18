-- Prove2me | solution 1 for P06_MinimumAffineQueryRankByZeroSumPacking
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:22:50.730729+00:00
-- url     : https://prove2.me/submissions/cea4ac65-c595-4e76-8263-05df1febcc74

import Definitions.hex_b1.hex_2f.Def_P06_AffineQueryRankModel

open Finset

namespace AffineRank

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {n m : ℕ}

/-- Every legal residual system has query rank at least nullity minus the
maximum zero-sum packing number. -/
theorem minimumResidualQueryRank_lower (A : Fin n → Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
      zeroSumPackingNumber A ≤ minimumResidualQueryRank A := by
  classical
  unfold minimumResidualQueryRank
  rcases Nat.find_spec (exists_legalResidualQueryRank A) with
    ⟨E, P, hlegal, hcost⟩
  have hdim := legalResidual_finrank_le_zeroSumPackingNumber A E P hlegal
  calc
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        zeroSumPackingNumber A ≤
      Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        Module.finrank (ZMod 2) (paritySystemSubmodule E P) :=
      Nat.sub_le_sub_left hdim _
    _ = Nat.find (exists_legalResidualQueryRank A) := hcost

/-- A maximum packing induces a legal parity system attaining the lower bound. -/
theorem minimumResidualQueryRank_upper (A : Fin n → Fin m → ZMod 2) :
    minimumResidualQueryRank A ≤
      Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        zeroSumPackingNumber A := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_max_zeroSumPacking A
  obtain ⟨hlegal, hdim⟩ := packingBlockResidual_legal A F hF
  unfold minimumResidualQueryRank
  apply Nat.find_min' (exists_legalResidualQueryRank A)
  refine ⟨packingBlockEdges F, packingOutsidePins F, hlegal, ?_⟩
  simp [residualQueryRank, hdim, hcard]

theorem minimumResidualQueryRank_eq (A : Fin n → Fin m → ZMod 2) :
    minimumResidualQueryRank A =
      Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) -
        zeroSumPackingNumber A :=
  le_antisymm (minimumResidualQueryRank_upper A)
    (minimumResidualQueryRank_lower A)

theorem matrixAction_rank_nullity (A : Fin n → Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) +
      Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (matrixActionLinearMap A)
  simpa [Nat.add_comm, Module.finrank_fintype_fun_eq_card] using h

theorem matrixAction_kernel_finrank (A : Fin n → Fin m → ZMod 2) :
    Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)) =
      n - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) := by
  have h := matrixAction_rank_nullity A
  exact (Nat.add_sub_cancel_right
    (Module.finrank (ZMod 2) (LinearMap.ker (matrixActionLinearMap A)))
    (Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)))).symm.trans
      (congrArg (fun d : ℕ =>
        d - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A))) h)

theorem minimumResidualQueryRank_eq_n_sub_rank_sub_Z
    (A : Fin n → Fin m → ZMod 2) :
    minimumResidualQueryRank A =
      n - Module.finrank (ZMod 2) (LinearMap.range (matrixActionLinearMap A)) -
        zeroSumPackingNumber A := by
  rw [minimumResidualQueryRank_eq, matrixAction_kernel_finrank]

end AffineRank

/-- Exact homogeneous unary/binary query rank from the zero-sum packing number. -/
theorem solution {n m : ℕ} (A : Fin n → Fin m → ZMod 2) :
    AffineRank.minimumResidualQueryRank A =
      n - Module.finrank (ZMod 2)
          (LinearMap.range (AffineRank.matrixActionLinearMap A)) -
        AffineRank.zeroSumPackingNumber A := by
  exact AffineRank.minimumResidualQueryRank_eq_n_sub_rank_sub_Z A

#print axioms solution
