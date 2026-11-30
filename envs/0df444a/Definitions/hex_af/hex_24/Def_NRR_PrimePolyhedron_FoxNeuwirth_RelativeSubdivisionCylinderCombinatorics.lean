-- Prove2me | Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:17:25.701294+00:00
-- url     : https://prove2.me/theorems/af24a5a3-5cfb-59ca-a4c7-f614ec3b8e07
-- title:
--   Relative Subdivision Cylinder Combinatorics
-- statement:
--   Definitions and structural lemmas for Relative Subdivision Cylinder Combinatorics, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Theorems.hex_fc.hex_fd.Thm_NRR_AffineSubdivisionDeterminant_iterVertexMatrix_zero
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] NRR.AffineSubdivisionDeterminant.iterVertexMatrix_zero
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
def Cell : Nat → Type
  | 0 => Unit ⊕ Equiv.Perm (Fin 1)
  | d + 1 =>
      Unit ⊕ (Equiv.Perm (Fin (d + 2)) ⊕ (Fin (d + 2) × Cell d))
noncomputable instance cellDecidableEq (d : Nat) : DecidableEq (Cell d) :=
  Classical.decEq _
noncomputable instance cellFintype : (d : Nat) → Fintype (Cell d)
  | 0 => by
      change Fintype (Unit ⊕ Equiv.Perm (Fin 1))
      infer_instance
  | d + 1 => by
      letI : Fintype (Cell d) := cellFintype d
      change Fintype (Unit ⊕ (Equiv.Perm (Fin (d + 2)) ⊕ (Fin (d + 2) × Cell d)))
      infer_instance
def lowerCell : (d : Nat) → Cell d
  | 0 => Sum.inl ()
  | _ + 1 => Sum.inl ()
def upperCell : (d : Nat) → Equiv.Perm (Fin (d + 1)) → Cell d
  | 0, pi => Sum.inr pi
  | _ + 1, pi => Sum.inr (Sum.inl pi)
def sideCell (d : Nat) (k : Fin (d + 2)) (q : Cell d) : Cell (d + 1) :=
  Sum.inr (Sum.inr (k, q))
noncomputable def apex (d : Nat) : Delta d × Set.Icc (0 : Real) 1 :=
  (deltaBarycenter d, ⟨(1 : Real) / 2, by constructor <;> norm_num⟩)
noncomputable def lowerBoundaryVertex
    (d : Nat) (i : Fin (d + 1)) : Delta d × Set.Icc (0 : Real) 1 :=
  (stdSimplex.vertex (S := Real) i, ⟨0, by norm_num⟩)
noncomputable def upperBoundaryVertex
    (d : Nat) (pi : Equiv.Perm (Fin (d + 1))) (i : Fin (d + 1)) :
    Delta d × Set.Icc (0 : Real) 1 :=
  (prefixBarycenter d pi i, ⟨1, by norm_num⟩)
noncomputable def sidePoint
    (d : Nat) (k : Fin (d + 2))
    (z : Delta d × Set.Icc (0 : Real) 1) :
    Delta (d + 1) × Set.Icc (0 : Real) 1 :=
  (stdSimplex.map (S := Real) k.succAbove z.1, z.2)
@[simp] theorem sidePoint_spatial_succAbove
    (d : Nat) (k : Fin (d + 2))
    (z : Delta d × Set.Icc (0 : Real) 1) (i : Fin (d + 1)) :
    (sidePoint d k z).1 (k.succAbove i) = z.1 i := by
  unfold sidePoint
  change (stdSimplex.map (S := Real) k.succAbove z.1 : Fin (d + 2) → Real) (k.succAbove i) = z.1 i
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have h_filter : (Finset.univ.filter (fun j => k.succAbove j = k.succAbove i)) = {i} := by
    ext j
    simp [Fin.succAbove_right_injective.eq_iff]
  rw [h_filter, Finset.sum_singleton]
@[simp] theorem sidePoint_spatial_deleted
    (d : Nat) (k : Fin (d + 2))
    (z : Delta d × Set.Icc (0 : Real) 1) :
    (sidePoint d k z).1 k = 0 := by
  change (stdSimplex.map (S := Real) k.succAbove z.1 : Fin (d + 2) → Real) k = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact (Fin.succAbove_ne k i (Finset.mem_filter.mp hi).2).elim
noncomputable def vertex :
    (d : Nat) → Cell d → Fin (d + 2) → Delta d × Set.Icc (0 : Real) 1
  | 0, q, i =>
      Fin.cases (apex 0)
        (fun j =>
          match q with
          | Sum.inl _ => lowerBoundaryVertex 0 j
          | Sum.inr pi => upperBoundaryVertex 0 pi j)
        i
  | d + 1, q, i =>
      Fin.cases (apex (d + 1))
        (fun j =>
          match q with
          | Sum.inl _ => lowerBoundaryVertex (d + 1) j
          | Sum.inr (Sum.inl pi) => upperBoundaryVertex (d + 1) pi j
          | Sum.inr (Sum.inr (k, r)) => sidePoint d k (vertex d r j))
        i
@[simp] theorem vertex_zero (d : Nat) (q : Cell d) :
    vertex d q 0 = apex d := by
  cases d <;> rfl
@[simp] theorem vertex_succ_lower
    (d : Nat) (j : Fin (d + 1)) :
    vertex d (lowerCell d) j.succ = lowerBoundaryVertex d j := by
  cases d <;> rfl
@[simp] theorem vertex_succ_upper
    (d : Nat) (pi : Equiv.Perm (Fin (d + 1))) (j : Fin (d + 1)) :
    vertex d (upperCell d pi) j.succ = upperBoundaryVertex d pi j := by
  cases d <;> rfl
@[simp] theorem vertex_succ_side
    (d : Nat) (k : Fin (d + 2)) (q : Cell d) (j : Fin (d + 2)) :
    vertex (d + 1) (sideCell d k q) j.succ = sidePoint d k (vertex d q j) :=
  rfl
noncomputable def spatialPoint
    (d : Nat) (q : Cell d) (w : Delta (d + 1)) : Delta d :=
  ⟨fun c => ∑ i : Fin (d + 2), w i * (vertex d q i).1 c, by
    constructor
    · intro c
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (stdSimplex.zero_le w i) (stdSimplex.zero_le (vertex d q i).1 c)
    · rw [Finset.sum_comm]
      calc
        ∑ i : Fin (d + 2), ∑ c : Fin (d + 1),
            w i * (vertex d q i).1 c =
            ∑ i : Fin (d + 2), w i *
              (∑ c : Fin (d + 1), (vertex d q i).1 c) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.mul_sum]
        _ = ∑ i : Fin (d + 2), w i := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [stdSimplex.sum_eq_one, mul_one]
        _ = 1 := stdSimplex.sum_eq_one w⟩
noncomputable def timePoint
    (d : Nat) (q : Cell d) (w : Delta (d + 1)) : Set.Icc (0 : Real) 1 :=
  ⟨∑ i : Fin (d + 2), w i * (vertex d q i).2.1, by
    constructor
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (stdSimplex.zero_le w i) (vertex d q i).2.2.1
    · calc
        ∑ i : Fin (d + 2), w i * (vertex d q i).2.1
            ≤ ∑ i : Fin (d + 2), w i * 1 := by
              apply Finset.sum_le_sum
              intro i hi
              exact mul_le_mul_of_nonneg_left (vertex d q i).2.2.2
                (stdSimplex.zero_le w i)
        _ = 1 := by simp [stdSimplex.sum_eq_one w]⟩
noncomputable def chart
    (d : Nat) (q : Cell d) (w : Delta (d + 1)) :
    Delta d × Set.Icc (0 : Real) 1 :=
  (spatialPoint d q w, timePoint d q w)
theorem sum_succ_eq_one_sub
    (n : Nat) (w : Delta (n + 1)) :
    (∑ i : Fin (n + 1), w i.succ) = 1 - w 0 := by
  have hsum := stdSimplex.sum_eq_one w
  rw [Fin.sum_univ_succ] at hsum
  linarith
noncomputable def coneTail
    {n : Nat} (w : Delta (n + 1)) : Delta n :=
  if h : w 0 = 1 then deltaBarycenter n else
    ⟨fun i => w i.succ / (1 - w 0), by
      constructor
      · intro i
        exact div_nonneg (stdSimplex.zero_le w i.succ)
          (sub_nonneg.mpr (stdSimplex.le_one w 0))
      · calc
          ∑ i : Fin (n + 1), w i.succ / (1 - w 0) =
              (∑ i : Fin (n + 1), w i.succ) / (1 - w 0) := by
                rw [Finset.sum_div]
          _ = (1 - w 0) / (1 - w 0) := by
                rw [sum_succ_eq_one_sub n w]
          _ = 1 := div_self (sub_ne_zero.mpr (Ne.symm h))⟩
namespace Oriented
open SphereOddDegree.AffineBarycentricSubdivision
def coefficientInt : (d : Nat) → Cell d → Int
  | 0, Sum.inl _ => -1
  | 0, Sum.inr pi => Equiv.Perm.sign pi
  | d + 1, Sum.inl _ => -1
  | d + 1, Sum.inr (Sum.inl pi) => Equiv.Perm.sign pi
  | d + 1, Sum.inr (Sum.inr (k, q)) =>
      -((-1 : Int) ^ k.1) * coefficientInt d q
noncomputable def coefficient
    (R : Type) [CommRing R] : (d : Nat) → Cell d → R
  | 0, Sum.inl _ => -1
  | 0, Sum.inr pi => permSignCoeff R pi
  | d + 1, Sum.inl _ => -1
  | d + 1, Sum.inr (Sum.inl pi) => permSignCoeff R pi
  | d + 1, Sum.inr (Sum.inr (k, q)) =>
      -((-1 : R) ^ k.1) * coefficient R d q
noncomputable def baseFacetVertex
    (d : Nat) (q : Cell d) (i : Fin (d + 1)) :
    Delta d × Set.Icc (0 : Real) 1 :=
  vertex d q i.succ
noncomputable def baseFacetPairing
    (R : Type) [CommRing R]
    (d : Nat)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) : R :=
  ∑ q : Cell d, coefficient R d q * W (baseFacetVertex d q)
noncomputable def lowerPairing
    (R : Type) [CommRing R]
    (d : Nat)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) : R :=
  -W (lowerBoundaryVertex d)
noncomputable def upperPairing
    (R : Type) [CommRing R]
    (d : Nat)
    (W : (Fin (d + 1) → Delta d × Set.Icc (0 : Real) 1) → R) : R :=
  ∑ pi : Equiv.Perm (Fin (d + 1)),
    permSignCoeff R pi * W (upperBoundaryVertex d pi)
noncomputable def sidePairing
    (R : Type) [CommRing R]
    (d : Nat)
    (W : (Fin (d + 2) → Delta (d + 1) × Set.Icc (0 : Real) 1) → R) : R :=
  ∑ k : Fin (d + 2),
    ∑ q : Cell d,
      (-((-1 : R) ^ k.1) * coefficient R d q) *
        W (fun i => sidePoint d k (vertex d q i))
end Oriented
end RelativeSubdivisionCylinderCombinatorics
end FoxNeuwirthOrderComplex
end NRR
namespace NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
end NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics


