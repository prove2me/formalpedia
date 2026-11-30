-- Prove2me | Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
-- name    : FD1D_Symmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T07:48:18.107051+00:00
-- url     : https://prove2.me/theorems/e661d67d-266e-46ff-94ab-52a1ee22e939
-- title:
--   Symmetry
-- statement:
--   Definitions and structural lemmas for Symmetry, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.weightedLevel_zero


set_option autoImplicit true
namespace FD1D
noncomputable section
open scoped BigOperators
namespace TreeSymmetry
def liftNodePerm {k : ℕ} (e : Equiv.Perm (DyadicNode k)) :
    Equiv.Perm (DyadicNode (k + 1)) :=
  (childrenEquiv k).symm.trans
    ((e.prodCongr (Equiv.refl (Fin 2))).trans (childrenEquiv k))
@[simp] theorem liftNodePerm_leftChild {k : ℕ}
    (e : Equiv.Perm (DyadicNode k)) (w : DyadicNode k) :
    liftNodePerm e (leftChild w) = leftChild (e w) := by
  simp [liftNodePerm, leftChild]
@[simp] theorem liftNodePerm_rightChild {k : ℕ}
    (e : Equiv.Perm (DyadicNode k)) (w : DyadicNode k) :
    liftNodePerm e (rightChild w) = rightChild (e w) := by
  simp [liftNodePerm, rightChild]
def subtreeSwap {d : ℕ} (v : DyadicNode d) :
    (r : ℕ) → Equiv.Perm (DyadicNode ((d + 1) + r))
  | 0 => Equiv.swap (leftChild v) (rightChild v)
  | r + 1 => liftNodePerm (subtreeSwap v r)
@[simp] theorem subtreeSwap_zero_left {d : ℕ} (v : DyadicNode d) :
    subtreeSwap v 0 (leftChild v) = rightChild v :=
  Equiv.swap_apply_left _ _
@[simp] theorem subtreeSwap_zero_right {d : ℕ} (v : DyadicNode d) :
    subtreeSwap v 0 (rightChild v) = leftChild v :=
  Equiv.swap_apply_right _ _
@[simp] theorem subtreeSwap_succ_leftChild {d r : ℕ}
    (v : DyadicNode d) (w : DyadicNode ((d + 1) + r)) :
    subtreeSwap v (r + 1) (leftChild w) =
      leftChild (subtreeSwap v r w) := by
  simp [subtreeSwap]
@[simp] theorem subtreeSwap_succ_rightChild {d r : ℕ}
    (v : DyadicNode d) (w : DyadicNode ((d + 1) + r)) :
    subtreeSwap v (r + 1) (rightChild w) =
      rightChild (subtreeSwap v r w) := by
  simp [subtreeSwap]
theorem liftNodePerm_involutive {k : ℕ}
    (e : Equiv.Perm (DyadicNode k))
    (he : ∀ w, e (e w) = w) :
    ∀ w, liftNodePerm e (liftNodePerm e w) = w := by
  intro w
  let z := (childrenEquiv k).symm w
  have hz : childrenEquiv k z = w :=
    (childrenEquiv k).apply_symm_apply w
  rw [← hz]
  rcases z with ⟨u, side⟩
  simp only [liftNodePerm, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.symm_apply_apply]
  change childrenEquiv k (e (e u), side) = childrenEquiv k (u, side)
  rw [he]
@[simp] theorem subtreeSwap_involutive {d r : ℕ}
    (v : DyadicNode d) (w : DyadicNode ((d + 1) + r)) :
    subtreeSwap v r (subtreeSwap v r w) = w := by
  induction r with
  | zero =>
      exact Equiv.swap_apply_self _ _ _
  | succ r ih =>
      exact liftNodePerm_involutive (subtreeSwap v r) ih w
def ancestorNode {k : ℕ} : (r : ℕ) → DyadicNode (k + r) → DyadicNode k
  | 0, w => w
  | r + 1, w => ancestorNode r (parent w)
@[simp] theorem ancestorNode_zero {k : ℕ} (w : DyadicNode k) :
    ancestorNode 0 w = w :=
  rfl
@[simp] theorem ancestorNode_succ_leftChild {k r : ℕ}
    (w : DyadicNode (k + r)) :
    ancestorNode (r + 1) (leftChild w) = ancestorNode r w := by
  simp [ancestorNode]
@[simp] theorem ancestorNode_succ_rightChild {k r : ℕ}
    (w : DyadicNode (k + r)) :
    ancestorNode (r + 1) (rightChild w) = ancestorNode r w := by
  simp [ancestorNode]
theorem conjugate_involutive
    {α β : Type*} (c : α ≃ β) (e : Equiv.Perm α)
    (he : ∀ x, e (e x) = x) (y : β) :
    (c.symm.trans (e.trans c))
        ((c.symm.trans (e.trans c)) y) = y := by
  simp only [Equiv.trans_apply, c.symm_apply_apply]
  rw [he]
  simp
instance inventoryStateNonempty
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ} :
    Nonempty (InventoryState ι m) :=
  ⟨⟨fun i => if i = Classical.arbitrary ι then m else 0, by simp⟩⟩
def inventoryPerm {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) : Equiv.Perm (InventoryState ι m) where
  toFun x :=
    ⟨fun i => x.1 (e.symm i), by
      calc
        ∑ i, x.1 (e.symm i) = ∑ i, x.1 i :=
          Equiv.sum_comp e.symm x.1
        _ = m := x.2⟩
  invFun x :=
    ⟨fun i => x.1 (e i), by
      calc
        ∑ i, x.1 (e i) = ∑ i, x.1 i :=
          Equiv.sum_comp e x.1
        _ = m := x.2⟩
  left_inv x := by
    apply InventoryState.ext
    intro i
    simp
  right_inv x := by
    apply InventoryState.ext
    intro i
    simp
@[simp] theorem inventoryPerm_apply_count
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) (x : InventoryState ι m) (i : ι) :
    (inventoryPerm e x).1 i = x.1 (e.symm i) :=
  rfl
@[simp] theorem inventoryPerm_apply_image_count
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (e : Equiv.Perm ι) (x : InventoryState ι m) (i : ι) :
    (inventoryPerm e x).1 (e i) = x.1 i := by
  simp [inventoryPerm]
def leafSwapWithGap {d L : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L) : Equiv.Perm (DyadicNode L) :=
  let c : DyadicNode ((d + 1) + r) ≃ DyadicNode L :=
    Equiv.cast (congrArg DyadicNode hlevel)
  c.symm.trans ((subtreeSwap v r).trans c)
def leafSwap {d L : ℕ} (hdL : d < L) (v : DyadicNode d) :
    Equiv.Perm (DyadicNode L) :=
  leafSwapWithGap v (L - (d + 1)) (by omega)
def inventorySwap {d L m : ℕ} (hdL : d < L) (v : DyadicNode d) :
    Equiv.Perm (InventoryState (DyadicNode L) m) :=
  inventoryPerm (leafSwap hdL v)
def inventorySwapWithGap {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L) :
    Equiv.Perm (InventoryState (DyadicNode L) m) :=
  inventoryPerm (leafSwapWithGap v r hlevel)
@[simp] theorem leafSwap_involutive {d L : ℕ} (hdL : d < L)
    (v : DyadicNode d) (w : DyadicNode L) :
    leafSwap hdL v (leafSwap hdL v w) = w := by
  unfold leafSwap
  unfold leafSwapWithGap
  exact conjugate_involutive _ _ (subtreeSwap_involutive v) w
@[simp] theorem leafSwapWithGap_rfl {d n : ℕ} (v : DyadicNode d) :
    leafSwapWithGap v n rfl = subtreeSwap v n := by
  rfl
@[simp] theorem inventorySwapWithGap_rfl {d n m : ℕ}
    (v : DyadicNode d) :
    (inventorySwapWithGap v n rfl :
      Equiv.Perm (InventoryState (DyadicNode ((d + 1) + n)) m)) =
        inventoryPerm (subtreeSwap v n) := by
  rfl
@[simp] theorem inventorySwap_apply_image_count
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (inventorySwap hdL v x).1 (leafSwap hdL v w) = x.1 w :=
  inventoryPerm_apply_image_count _ _ _
def stateLeafInventory {L m : ℕ}
    (x : InventoryState (DyadicNode L) m) : LeafInventory L m where
  count := x.1
  total_count := x.2
def stateAggregate {L m : ℕ}
    (x : InventoryState (DyadicNode L) m) : AggregatedInventory L m :=
  (stateLeafInventory x).aggregate
@[simp] theorem stateAggregate_leaf_count {L m : ℕ}
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateAggregate x).count L w = x.1 w := by
  change ((stateLeafInventory x).aggregate).count L w = x.1 w
  rw [(stateLeafInventory x).aggregate.count_leaf]
  rfl
def singletonInventoryState {L : ℕ} (w : DyadicNode L) :
    InventoryState (DyadicNode L) 1 where
  val z := if z = w then 1 else 0
  property := by simp
open LocalHazard
def permuteLaw {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm α) (μ : FiniteLaw α) : FiniteLaw α where
  mass x := μ.mass (e.symm x)
  mass_nonneg x := μ.mass_nonneg _
  sum_mass := by
    calc
      ∑ x, μ.mass (e.symm x) = ∑ x, μ.mass x :=
        Equiv.sum_comp e.symm μ.mass
      _ = 1 := μ.sum_mass
end TreeSymmetry
end
end FD1D


