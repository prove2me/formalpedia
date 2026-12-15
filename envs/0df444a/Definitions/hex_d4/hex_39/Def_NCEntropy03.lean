-- Prove2me | Definitions.hex_d4.hex_39.Def_NCEntropy03
-- name    : NCEntropy03
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:38.703101+00:00
-- url     : https://prove2.me/theorems/d439abb6-5b34-5bd8-9d9e-4cacfca1b8fb
-- title:
--   Pauli subspaces and masked Bell pairs
-- statement:
--   A binary subspace of Pauli labels can be embedded into a tensor factor by preserving its commutation form and correcting the phases. The kernel of the restricted form bounds the extra width needed. On a Bell pair, independent displacement averages preserve precisely the common labels, and the resulting state is uniform on its support.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.Payload, Noncomputability.PortRadical, Noncomputability.PortFlags, Noncomputability.FlattenPorts.

import Definitions.hex_bc.hex_5c.Def_NCEntropy02
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

/- Noncomputability.Payload -/
section
/-! # The exact common classical part of the three readout masks

The payload is coupled to the first control. The correction on each
helper removes every other cross term. A switched flag omits exactly
the first-control phase coordinates paired with the retained payload.
-/
namespace Noncomputability.Graph
open Sharing RandomPair Survival
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem payload_form {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (x : Mask.Label (widths b)) (a : Mask.Block b) :
    RealPauli.commForm (physical L w).toAddMonoidHom x (payload a) =
      dot (join b a) (firstPhase x) + pair (x (.inr ())) a := by
  let t := shear (signs L) kind w
  let y := pack b (payload a)
  have hy : y = ((0,join b a),0) := (pack b).apply_symm_apply _
  refine (flat_genForm b (t (pack b x)) (t y)).trans ?_
  rw [hy]
  refine (shear_form _ _ _ (signs_rule L) (swap b) (pack b x) ((0,join b a),0)).trans ?_
  rw [show (pack b x).1.2 = join b (x (.inr ())) from rfl]
  erw [swap_dot_join (b := b) (x (.inr ())) a]
  simp [firstPhase,pack,ctrlForm,pair,dot]
  rfl

private theorem payload_coord {b : ℕ} (a : Mask.Block b) : payload a (.inr ()) = a :=
  (join b).symm_apply_apply a

theorem switch_commutes {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (t : Fin 3) (x : Mask.Label (widths b)) (h : Retained t x) (v : Word b) :
    RealPauli.commForm (physical L w).toAddMonoidHom x (payload (v,0)) = 0 := by
  rw [payload_form,dot_symm,firstPhase,switch_first t (h _) v]
  change (0 : ZMod 2) + (dot (x (.inr ())).2 v + dot (0 : Word b) (x (.inr ())).1) = 0
  rw [(switch_payload t _).mp (h _)]
  rw [zero_add]
  change dot (0 : Word b) v + dot (0 : Word b) (x (.inr ())).1 = 0
  simp [dot]

theorem switch_common {b : ℕ} (x : Mask.Label (widths b)) :
    (∀ t : Fin 3, Retained t x) ↔ ∃ v : Word b, x = payload (v,0) := by
  constructor
  · intro h
    refine ⟨(x (.inr ())).1,?_⟩
    funext i
    rcases i with i|⟨⟩
    · have eq := switch_joint i (x := x (.inl i)) (fun t => h t _)
      rcases i with i|j <;> exact eq
    · rw [payload_coord]
      exact Prod.ext rfl ((switch_payload 0 _).mp (h 0 _))
  · rintro ⟨v,rfl⟩ t i
    rcases i with i|⟨⟩
    · rcases i with i|j <;> exact Submodule.zero_mem _
    · rw [payload_coord]
      exact (switch_payload t _).mpr rfl

end Noncomputability.Graph
end

/- Noncomputability.PortRadical -/
section
/-! # Exact additivity of the commutation nullity over ports

A block union may choose unrelated subsets on the different ports. Its
commutation form is the sum of the forms of those subsets. Testing one
port at a time then identifies its radical with their direct product.
-/
noncomputable section
namespace Noncomputability.Mask

open RealPauli Finset

variable {Ω : Type} [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
  {n : ℕ} (S : Finset (Fin n × Ω)) (i : Fin n)

omit [DecidableEq Ω] in
theorem mem_portSet (j : Ω) : j ∈ portSet S i ↔ (i,j) ∈ S := Finset.mem_preimage

private def part (x : Pieces (portWidths d n) S) : Pieces d (portSet S i) :=
  fun j => x ⟨(i,j.val), (mem_portSet S i j.val).mp j.property⟩

private def combine (x : ∀ k, Pieces d (portSet S k)) : Pieces (portWidths d n) S :=
  fun t => x t.val.1 ⟨t.val.2, (mem_portSet S t.val.1 t.val.2).mpr t.property⟩

omit [DecidableEq Ω] in
private theorem part_combine (x : ∀ k, Pieces d (portSet S k)) :
    part d S i (combine d S x) = x i := rfl

private theorem include_part (x : Pieces (portWidths d n) S) :
    (fun j => includeBlocks (portWidths d n) S x (i,j)) =
      includeBlocks d (portSet S i) (part d S i x) := by
  funext j
  by_cases h : (i,j) ∈ S <;> simp [includeBlocks, part, mem_portSet, h]
  rfl

private theorem cross_parts (x y : Pieces (portWidths d n) S) :
    let p := localLabels (portWidths d n) (portEquiv d e n) S
    cross (p x) (p y) =
      ∑ k, cross (localLabels d e (portSet S k) (part d S k x))
        (localLabels d e (portSet S k) (part d S k y)) := by
  dsimp only [cross]
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_one]
  change Survival.dot ((e (fun j => includeBlocks (portWidths d n) S x (k,j))).2 0)
    ((e (fun j => includeBlocks (portWidths d n) S y (k,j))).1 0) = _
  rw [include_part, include_part]
  rfl

private theorem form_parts (x y : Pieces (portWidths d n) S) :
    commForm (localLabels (portWidths d n) (portEquiv d e n) S) x y =
      ∑ k, commForm (localLabels d e (portSet S k)) (part d S k x) (part d S k y) := by
  unfold commForm
  rw [cross_parts, cross_parts, sum_add_distrib]

private theorem radical_parts (x : Pieces (portWidths d n) S) :
    x ∈ radical (localLabels (portWidths d n) (portEquiv d e n) S) ↔
      ∀ k, part d S k x ∈ radical (localLabels d e (portSet S k)) := by
  constructor
  · intro hx k t
    let y : ∀ j, Pieces d (portSet S j) := Pi.single k t
    have h := hx (combine d S y)
    rw [form_parts] at h
    simp only [part_combine] at h
    rw [sum_eq_single_of_mem k (mem_univ _)] at h
    · simpa only [y, Pi.single_eq_same] using h
    · intro j _ hj
      rw [show y j = 0 from Pi.single_eq_of_ne hj _]
      simp [commForm, cross, Survival.dot]
  · intro hx y
    rw [form_parts]
    exact sum_eq_zero fun k _ => hx k _

private def splitRadical :
    radical (localLabels (portWidths d n) (portEquiv d e n) S) ≃ₗ[ZMod 2]
      ∀ k, radical (localLabels d e (portSet S k)) where
  toFun x k := ⟨part d S k x, (radical_parts d e S x).mp x.property k⟩
  invFun x := ⟨combine d S (fun k => x k), (radical_parts d e S _).mpr fun k => (x k).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equality holds for an arbitrary block union across all ports. -/
theorem port_nullity_eq (n : ℕ) (S : Finset (Fin n × Ω)) :
    nullity (portWidths d n) (portEquiv d e n) S = ∑ k, nullity d e (portSet S k) := by
  unfold nullity
  rw [(splitRadical d e S).finrank_eq, Module.finrank_pi_fintype]

/-- A single-port bound gives the geometric hypothesis of ordinary entropy. -/
theorem port_nullity (small : ∀ T, nullity d e T ≤ 240) (n : ℕ) (S : Finset (Fin n × Ω)) :
    nullity (portWidths d n) (portEquiv d e n) S ≤ 240*n := by
  rw [port_nullity_eq]
  refine (sum_le_sum fun k _ => small (portSet S k)).trans ?_
  simp [mul_comm]

end Noncomputability.Mask
end
end

/- Noncomputability.PortFlags -/
section
/-! # Product formulas for the port observables, flag law, and mask test -/
namespace Noncomputability.Mask

open Finset
variable {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)

private theorem total_sign {K : Type} [Fintype K] (f : K → ZMod 2) :
    RealPauli.sign (∑ k, f k) = ∏ k, RealPauli.sign (f k) := by
  classical
  induction (univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, RealPauli.sign_add, ih]

private theorem singleW_apply (x : Label d) (u v : Sharing.Word b) :
    singleW d e x u v = if u = v + (e x).1 0 then
      RealPauli.sign (Survival.dot ((e x).2 0) v) else 0 := by
  have eq : (fun _ : Fin 1 => u) = (fun _ => v) + (e x).1 ↔ u = v + (e x).1 0 := by
    refine ⟨fun h => congrFun h 0, fun h => ?_⟩
    funext j
    rw [Fin.eq_zero j]
    exact h
  simp [singleW, RealPauli.W_apply, eq, Survival.parity]

/-- The repeated Pauli observable is the tensor product on its ports. -/
theorem port_w (n : ℕ) (x : Label (portWidths d n)) (u v : Survival.Rows b n) :
    RealPauli.W (portEquiv d e n x) u v =
      ∏ j, singleW d e (fun i => x (j,i)) (u j) (v j) := by
  rw [RealPauli.W_apply, Survival.parity, total_sign]
  by_cases hu : u = v + (portEquiv d e n x).1
  · rw [if_pos hu]
    refine prod_congr rfl fun j _ => ?_
    erw [singleW_apply d e (fun i => x (j,i)) (u j) (v j), if_pos (congrFun hu j)]
    rfl
  · rw [if_neg hu]
    obtain ⟨j,hj⟩ : ∃ j, u j ≠ (v + (portEquiv d e n x).1) j :=
      not_forall.mp (fun h => hu (funext h))
    symm
    apply prod_eq_zero (mem_univ j)
    erw [singleW_apply d e (fun i => x (j,i)) (u j) (v j), if_neg hj]

variable [Fintype Ω]

theorem port_weight [DecidableEq Ω] (n : ℕ) (g : Fin n → Flag d) :
    weight (portWidths d n) (flagEquiv d n g) = ∏ j, weight d (g j) := by
  unfold weight
  rw [← Fintype.card_congr (flagEquiv d n), Fintype.card_fun]
  simp

theorem port_keep (n : ℕ) (g : Fin n → Flag d) (x : Label (portWidths d n)) :
    keep (portWidths d n) (flagEquiv d n g) x = true ↔
      ∀ j, keep d (g j) (fun i => x (j,i)) = true := by
  simp [keep, flagEquiv]
  rfl

end Noncomputability.Mask
end

/- Noncomputability.FlattenPorts -/
section
/-! # Concatenating ports preserves the Pauli law

A common permutation of shift and phase coordinates preserves their binary
dot product. Hence the matrices agree after the basis permutation, and the
commutation radical of every block union remains the very same subspace.
-/

namespace Noncomputability.Mask

open RealPauli

variable {b n : ℕ}

@[simp] theorem flatWords_bit (x : Survival.Rows b n) (i : Fin n) (j : Fin b) :
    flatWords b n x (portBit b n (i,j)) = x i j := by
  simp [flatWords]

theorem flat_dot (x y : Survival.Rows b n) :
    Survival.dot (flatWords b n x) (flatWords b n y) = ∑ i, Survival.dot (x i) (y i) := by
  let f (z : Fin n × Fin b) := x z.1 z.2 * y z.1 z.2
  exact ((portBit b n).symm.sum_comp f).trans (Fintype.sum_prod_type f)

theorem flat_cross (x y : Survival.Label b n) :
    cross (flatLabels b n x) (flatLabels b n y) = cross x y := by
  rw [cross, Fin.sum_univ_one]
  exact flat_dot x.2 y.1

theorem flat_parity (x y : Survival.Rows b n) :
    Survival.parity (flatRows b n x, flatRows b n y) = Survival.parity (x,y) := by
  rw [Survival.parity, Fin.sum_univ_one]
  exact flat_dot x y

variable {Ω : Type} (d : Ω → ℕ) (e : Label d ≃+ Survival.Label b 1)

/-- The computational basis change introduces no extra phase. -/
theorem flat_W (n : ℕ) (z : Label (portWidths d n)) (u v : Survival.Rows b n) :
    W (flatEquiv d e n z) (flatRows b n u) (flatRows b n v) = W (portEquiv d e n z) u v := by
  let x := portEquiv d e n z
  rw [W_apply, W_apply]
  change (if flatRows b n u = flatRows b n v + flatRows b n x.1 then
    sign (Survival.parity (flatRows b n x.2,flatRows b n v)) else 0) = _
  simp only [← map_add, (flatRows b n).injective.eq_iff, flat_parity, x]

theorem flat_singleW (n : ℕ) (z : Label (portWidths d n)) (u v : Survival.Rows b n) :
    singleW (portWidths d n) (flatEquiv d e n) z (flatWords b n u) (flatWords b n v) =
      ∏ j, singleW d e (fun i => z (j,i)) (u j) (v j) :=
  (flat_W d e n z u v).trans (port_w d e n z u v)

variable [DecidableEq Ω]

theorem flat_radical (n : ℕ) (S : Finset (Fin n × Ω)) :
    radical (localLabels (portWidths d n) (flatEquiv d e n) S) =
      radical (localLabels (portWidths d n) (portEquiv d e n) S) := by
  let p := localLabels (portWidths d n) (portEquiv d e n) S
  have eq (x) : localLabels (portWidths d n) (flatEquiv d e n) S x = flatLabels b n (p x) := rfl
  ext x
  simp only [mem_radical, eq, flat_cross]
  rfl

theorem flat_nullity (n : ℕ) (S : Finset (Fin n × Ω)) :
    nullity (portWidths d n) (flatEquiv d e n) S =
      nullity (portWidths d n) (portEquiv d e n) S := by
  rw [nullity, flat_radical]
  rfl

/-- A single-port geometric hypothesis suffices even for unrelated choices
of retained blocks on the n ports. -/
theorem flat_small (small : ∀ T, nullity d e T ≤ 240) (n : ℕ) (S : Finset (Fin n × Ω)) :
    nullity (portWidths d n) (flatEquiv d e n) S ≤ 240*n := by
  rw [flat_nullity]
  exact port_nullity d e small n S

end Noncomputability.Mask
end

/- Noncomputability.PayloadCross -/
section
/-! # Multiplication signs on the payload

For each helper, both corrections are shifts or both are phases. Their
ordered product has no extra sign. The same holds for control shifts.
-/
namespace Noncomputability.Control
open Graph RealPauli Survival Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {b : ℕ} (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
    (n : ℕ)

private theorem payload_port (a : Survival.Label b n) (j : Fin n) :
    physical L w (fun i => payloadArray b n a (j,i)) =
      let p := join b (a.1 j,a.2 j)
      flat b ((controlShift p,p),helperShift kind w p) := by
  have hp : pack b (fun i => payloadArray b n a (j,i)) =
      ((0,join b (a.1 j,a.2 j)),0) := rfl
  change flat b (shear (signs L) kind w (pack b (fun i => payloadArray b n a (j,i)))) =
    flat b _
  rw [hp]
  apply congrArg (flat b)
  let p := join b (a.1 j,a.2 j)
  have eq : shear (signs L) kind w ((0,p),0) =
      ((0 + signs L 0 + controlShift p,p), helperChange w 0 + helperShift kind w p) := rfl
  refine eq.trans ?_
  have hz : helperChange w 0 = 0 := by
    funext i
    exact Prod.ext (map_zero (w i)) rfl
  rw [hz, map_zero (signs L), zero_add, zero_add, zero_add]

theorem payload_cross (a c : Survival.Label b n) :
    cross (payloadMap L w n a) (payloadMap L w n c) = cross a c := by
  let l := Mask.portEquiv (widths b) (physical L w) n
  change cross (Mask.flatLabels _ n (l (payloadArray b n a)))
    (Mask.flatLabels _ n (l (payloadArray b n c))) = _
  rw [Mask.flat_cross, cross, cross]
  refine sum_congr rfl fun j _ => ?_
  change dot ((physical L w (fun i => payloadArray b n a (j,i))).2 0)
    ((physical L w (fun i => payloadArray b n c (j,i))).1 0) = _
  rw [payload_port, payload_port]
  let x := join b (a.1 j,a.2 j)
  let y := join b (c.1 j,c.2 j)
  let F (p : V b) : Data b := ((controlShift p,p),helperShift kind w p)
  have form := Graph.flat_cross b (F x) (F y)
  rw [cross, Fin.sum_univ_one] at form
  refine form.trans ?_
  have ctrl (i : Fin 3) : dot (controlShift x i).2 (controlShift y i).1 = 0 := by
    by_cases h : i = 0 <;> simp [controlShift,h,dot]
  have extra (i : Fin 56) :
      dot (helperShift kind w x i).2 (helperShift kind w y i).1 = 0 := by
    change dot (correction (kind i) (w i) x).2 (correction (kind i) (w i) y).1 = 0
    rcases kind i with _|(_|_) <;> simp [correction,dot]
  simp only [F, ctrl, extra, sum_const_zero, zero_add]
  rw [show (join b).symm x = _ from (join b).symm_apply_apply (a.1 j, a.2 j),
    show (join b).symm y = _ from (join b).symm_apply_apply (c.1 j, c.2 j)]

theorem payload_supported (x : Mask.Label (Mask.portWidths (widths b) n))
    (hx : Mask.support (Mask.portWidths (widths b) n) x ⊆ payloadSites n) :
    ∃ a, x = payloadArray b n a := by
  refine ⟨(fun j => (x (j,.inr ())).1,fun j => (x (j,.inr ())).2), ?_⟩
  funext ⟨j,t⟩
  rcases t with i|⟨⟩
  · have hz : x (j,.inl i) = 0 := by
      by_contra h
      have ht := hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [payloadSites] at ht
    rcases i with i|i <;> exact hz
  · rfl

end Noncomputability.Control
end

/- Noncomputability.ProjectLabelModel -/
section
/-! # The displacement average on arbitrary register matrices -/

noncomputable section
namespace Noncomputability.Mask
open RealPauli
open scoped Matrix Classical

variable {Ω : Type} [Fintype Ω] (d : Ω → ℕ) (S : Finset Ω) {b m : ℕ}

/-- Average the unitary conjugations that preserve the retained labels. -/
def projection (U : Dual d → unitary (Register b m)) (X : Register b m) : Register b m :=
  (Fintype.card (forget d S) : ℂ)⁻¹ •
    ∑ g : forget d S, (U g.val).val * X * (U g.val).valᴴ

end Noncomputability.Mask
end
end

/- Noncomputability.BlockUnion -/
section
/-! # Dimension and support of a block union -/
namespace Noncomputability.Mask
open ReferencePurity

variable {Ω : Type} [DecidableEq Ω] (d : Ω → ℕ)
  {b m : ℕ} (e : Label d ≃+ Survival.Label b m) (S : Finset Ω)

omit [DecidableEq Ω] in
theorem pieces_dim : Module.finrank (ZMod 2) (Pieces d S) = 2 * width d S := by
  have h (i : ↥S) : Module.finrank (ZMod 2) (Block (d i.val)) = 2*d i.val := by
    unfold Block
    rw [Module.finrank_prod]
    simp [Sharing.Word, Module.finrank_fintype_fun_eq_card,two_mul]
  unfold Pieces
  rw [Module.finrank_pi_fintype]
  simp only [h,← Finset.mul_sum, width]
  exact congrArg (2 * ·) (Finset.sum_attach S d)

theorem local_inj : Function.Injective (localLabels d e S) := by
  intro x y eq
  have h := e.injective (show e (includeBlocks d S x) = e (includeBlocks d S y) from eq)
  funext i
  simpa [includeBlocks, i.property] using congrFun h i.val

variable [Fintype Ω]

def restrict (x : ↥(fibre (support d) S)) : Pieces d S := fun i => x.val i.val

theorem restrict_eq (x : ↥(fibre (support d) S)) :
    includeBlocks d S (restrict d S x) = x.val := by
  have hs := (Finset.mem_filter.mp x.property).2
  funext i
  by_cases hi : i ∈ S
  · simp [includeBlocks,restrict,hi]
  · have hz : x.val i = 0 := by
      rw [← hs] at hi
      simpa [support] using hi
    simp [includeBlocks,hi,hz]

theorem restrict_inj : Function.Injective (restrict d S) := by
  intro x y h
  exact Subtype.ext <| (restrict_eq d S x).symm.trans
    ((congrArg (includeBlocks d S) h).trans (restrict_eq d S y))

end Noncomputability.Mask
end

/- Noncomputability.PhaseLift -/
section
/-!
# Correcting Pauli phases on a binary subspace

Identical commutation forms give a symmetric difference of multiplication
signs. Its diagonal is linear. A fourth root of unity corrects the diagonal
and a binary quadratic refinement supplies the remaining signs.
-/

noncomputable section
namespace Noncomputability.RealPauli
open Survival Purity Finset
open scoped Matrix

private theorem phase_conj (z : ℂ) (hz : Complex.normSq z = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]

variable {b m a n : ℕ}

/-- Changing each Pauli by its own unit phase preserves the trace basis. -/
theorem phase_basis (t : Label b m → ℂ) (ht : ∀ v, Complex.normSq (t v) = 1) :
    TraceBasis (fun v => t v • W v) where
  card := W_basis.card
  gram x y := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, W_basis.gram, smul_smul]
    by_cases h : x = y
    · subst y
      rw [mul_comm, phase_conj _ (ht x), one_smul]
    · rw [if_neg h, smul_zero]

theorem phase_unitary (z : ℂ) (hz : Complex.normSq z = 1) (v : Label b m) :
    z • W v ∈ unitary _ := by
  have h := Unitary.mem_iff.mp (W_unitary v)
  have h' : star z * z = 1 := (mul_comm _ _).trans (phase_conj _ hz)
  rw [Unitary.mem_iff]
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    h', phase_conj _ hz, one_smul, h.1, h.2, and_self]

private def quarter (u : ZMod 2) : ℂ := if u = 0 then 1 else Complex.I

private theorem quarter_mul (u v : ZMod 2) :
    quarter u * quarter v = sign (u * v) * quarter (u + v) := by
  have bits : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  rcases bits u with rfl|rfl <;> rcases bits v with rfl|rfl <;>
    simp [quarter, show (1 : ZMod 2) + 1 = 0 by decide]

variable {S : Type} [AddCommGroup S] [Module (ZMod 2) S] [Module.Finite (ZMod 2) S]

/-- Any symmetric binary bilinear form admits a normalized complex phase
correction, even when it is not alternating. -/
theorem symmetric_phase (D : S → S → ZMod 2)
    (left : ∀ x y z, D (x+y) z = D x z + D y z)
    (right : ∀ x y z, D x (y+z) = D x y + D x z)
    (symm : ∀ x y, D x y = D y x) :
    ∃ t : S → ℂ, t 0 = 1 ∧ (∀ x, Complex.normSq (t x) = 1) ∧
      ∀ x y, t x * t y = sign (D x y) * t (x+y) := by
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  let ℓ (x : S) := D x x
  have add (x y) : ℓ (x+y) = ℓ x + ℓ y := by
    unfold ℓ
    rw [left, right, right, symm y x, add_assoc, ← add_assoc (D x y), twice, zero_add]
  have zero : ℓ 0 = 0 := by simpa only [zero_add, twice] using add 0 0
  let A (x y : S) := D x y + ℓ x * ℓ y
  have al (x y z) : A (x+y) z = A x z + A y z := by
    simp only [A, left, add, add_mul]
    ac_rfl
  have ar (x y z) : A x (y+z) = A x y + A x z := by
    simp only [A, right, add, mul_add]
    ac_rfl
  have diag (x) : A x x = 0 :=
    (by decide : ∀ r : ZMod 2, r + r * r = 0) (D x x)
  obtain ⟨s, s0, hs⟩ := refinement A al ar diag
  refine ⟨fun x => sign (s x) * quarter (ℓ x), by simp [s0, zero, quarter], ?_, ?_⟩
  · intro x
    rw [Complex.normSq_mul, sign_normSq, one_mul]
    unfold quarter
    split <;> simp
  · intro x y
    have phase : s x + s y + ℓ x * ℓ y = D x y + s (x+y) := by
      rw [hs]
      unfold A
      rw [add_left_comm (D x y), ← add_assoc (D x y), twice, zero_add]
    dsimp only
    calc
      _ = sign (s x) * sign (s y) * (quarter (ℓ x) * quarter (ℓ y)) := by ac_rfl
      _ = sign (s x + s y + ℓ x * ℓ y) * quarter (ℓ x + ℓ y) := by
        rw [quarter_mul, ← sign_add, ← mul_assoc, ← sign_add]
      _ = _ := by rw [phase, sign_add, add, mul_assoc]

variable (p : S →+ Label b m) (q : S →+ Label a n)
  (h : ∀ x y, cross (p x) (p y) + cross (p y) (p x) =
    cross (q x) (q y) + cross (q y) (q x))

include h

/-- Match the projective multiplication law on S, with the identity fixed.
Neither additive map needs to be injective or surjective. -/
theorem phase_lift_zero :
    ∃ t : S → ℂ, t 0 = 1 ∧ (∀ x, Complex.normSq (t x) = 1) ∧
      ∀ x y, (t x • W (q x)) * (t y • W (q y)) =
        sign (cross (p x) (p y)) • (t (x+y) • W (q (x+y))) := by
  let D (x y : S) := cross (p x) (p y) + cross (q x) (q y)
  have left (x y z) : D (x+y) z = D x z + D y z := by
    simp only [D, map_add, cross, Prod.snd_add, Pi.add_apply, dot_add_left, sum_add_distrib]
    ac_rfl
  have right (x y z) : D x (y+z) = D x y + D x z := by
    simp only [D, map_add, cross, Prod.fst_add, Pi.add_apply, dot_add, sum_add_distrib]
    ac_rfl
  have symm (x y) : D x y = D y x :=
    (by decide : ∀ a b c d : ZMod 2, a + b = c + d → a + c = b + d) _ _ _ _ (h x y)
  obtain ⟨t, t0, ht, mul⟩ := symmetric_phase D left right symm
  refine ⟨t, t0, ht, fun x y => ?_⟩
  have phase : t x * t y * sign (cross (q x) (q y)) =
      sign (cross (p x) (p y)) * t (x+y) := by
    rw [mul]
    unfold D
    rw [sign_add, mul_right_comm, mul_assoc (sign (cross (p x) (p y))),
      sign_mul_self, mul_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, W_mul, map_add, smul_smul, smul_smul, smul_smul, phase]

theorem phase_lift :
    ∃ t : S → ℂ, (∀ x, Complex.normSq (t x) = 1) ∧
      ∀ x y, (t x • W (q x)) * (t y • W (q y)) =
        sign (cross (p x) (p y)) • (t (x+y) • W (q (x+y))) := by
  obtain ⟨t, _, ht, mul⟩ := phase_lift_zero p q h
  exact ⟨t, ht, mul⟩

end Noncomputability.RealPauli
end
end

/- Noncomputability.Extract -/
section
/-!
# Extracting a family of observables into a tensor factor

Two projective representations have the same multiplication phases.
The first is trace orthogonal, but need not span the full matrix algebra.
Vectorizing it and pairing with the adjoint of the second representation
gives an intertwiner. Orthogonality fixes its normalization exactly.
-/
noncomputable section
namespace Noncomputability.ReferencePurity
open Finset
open scoped Matrix Kronecker

variable {S A B : Type}

private def pair (V : Matrix A A ℂ) (P : Matrix B B ℂ) : Matrix (A × (A × B)) B ℂ :=
  fun i j => V i.1 i.2.1 * P i.2.2 j

variable [Fintype A] [Fintype B]

private theorem pair_gram (V W : Matrix A A ℂ) (P Q : Matrix B B ℂ) :
    (pair V P)ᴴ * pair W Q = (Vᴴ * W).trace • (Pᴴ * Q) := by
  ext i j : 1
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, pair, Matrix.conjTranspose_apply,
    Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
    sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

variable [DecidableEq A] [DecidableEq B]

private theorem pair_mul (V W : Matrix A A ℂ) (P Q : Matrix B B ℂ) :
    (V ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) * pair W P * Q = pair (V * W) (P * Q) := by
  ext ⟨a,k,b⟩ j : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, pair,
    ite_mul, mul_ite, sum_mul, mul_sum, mul_assoc]

variable [Fintype S]

private def intertwiner (V : S → Matrix A A ℂ) (P : S → Matrix B B ℂ) :=
  ∑ s, pair (V s) (P s)ᴴ

omit [DecidableEq A] in
private theorem normalization [DecidableEq S] (V : S → Matrix A A ℂ) (P : S → Matrix B B ℂ)
    (hP : ∀ x, P x ∈ unitary (Matrix B B ℂ))
    (gram : ∀ x y, ((V x)ᴴ * V y).trace = if x = y then (Fintype.card A : ℂ) else 0) :
    (intertwiner V P)ᴴ * intertwiner V P =
      (((Fintype.card S : ℝ) * Fintype.card A : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
  have term (x : S) :
      (pair (V x) (P x)ᴴ)ᴴ * intertwiner V P = (Fintype.card A : ℂ) • (1 : Matrix B B ℂ) := by
    rw [intertwiner, Matrix.mul_sum, sum_eq_single_of_mem x (mem_univ _)]
    · have hx : P x * (P x)ᴴ = 1 := (hP x).2
      rw [pair_gram, gram, if_pos rfl, Matrix.conjTranspose_conjTranspose, hx]
    · intro y _ hy
      rw [pair_gram, gram, if_neg (Ne.symm hy), zero_smul]
  unfold intertwiner at *
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
  simp_rw [term]
  rw [← Finset.sum_smul, sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast]

variable [AddGroup S]

private theorem equivariance (V : S → Matrix A A ℂ) (P : S → Matrix B B ℂ) (c : S → S → ℂ)
    (hP : ∀ x, P x ∈ unitary (Matrix B B ℂ))
    (hc : ∀ x y, Complex.normSq (c x y) = 1)
    (hVmul : ∀ x y, V x * V y = c x y • V (x+y))
    (hPmul : ∀ x y, P x * P y = c x y • P (x+y)) (x : S) :
    (V x ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) * intertwiner V P =
      intertwiner V P * P x := by
  have h : (V x ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) * intertwiner V P * (P x)ᴴ =
      intertwiner V P := by
    rw [intertwiner, Matrix.mul_sum, Matrix.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft x) (fun s => pair (V s) (P s)ᴴ))
    refine sum_congr rfl fun s _ => ?_
    rw [Equiv.coe_addLeft, pair_mul, ← Matrix.conjTranspose_mul, hVmul, hPmul,
      Matrix.conjTranspose_smul]
    ext i j : 1
    simp only [pair, Matrix.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, Complex.star_def, Complex.mul_conj, hc, Complex.ofReal_one, one_mul]
  have hx : (P x)ᴴ * P x = 1 := (hP x).1
  have e := congrArg (fun M : Matrix (A × (A × B)) B ℂ => M * P x) h
  rwa [Matrix.mul_assoc _ (P x)ᴴ, hx, Matrix.mul_one] at e

/-- A common multiplication law and trace orthogonality suffice to recover
all observables P by compressing the corresponding observables V on A.
No irreducibility or dimension equality is required. -/
theorem extract [DecidableEq S] [Nonempty A]
    (V : S → Matrix A A ℂ) (P : S → Matrix B B ℂ) (c : S → S → ℂ)
    (hP : ∀ x, P x ∈ unitary (Matrix B B ℂ))
    (hc : ∀ x y, Complex.normSq (c x y) = 1)
    (hVmul : ∀ x y, V x * V y = c x y • V (x+y))
    (hPmul : ∀ x y, P x * P y = c x y • P (x+y))
    (gram : ∀ x y, ((V x)ᴴ * V y).trace = if x = y then (Fintype.card A : ℂ) else 0) :
    ∃ J : Matrix (A × (A × B)) B ℂ, Jᴴ * J = 1 ∧
      ∀ x, P x = Jᴴ * (V x ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) * J := by
  let r := (Fintype.card S : ℝ) * Fintype.card A
  have hr : 0 < r := by unfold r; positivity
  let t := (Real.sqrt r)⁻¹
  have ht : t * t * r = 1 := by
    rw [show t * t = r⁻¹ by unfold t; rw [← mul_inv, Real.mul_self_sqrt hr.le]]
    exact inv_mul_cancel₀ hr.ne'
  let J := (t : ℂ) • intertwiner V P
  have hJ : Jᴴ * J = 1 := by
    unfold J
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      normalization V P hP gram, smul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ht, Complex.ofReal_one, one_smul]
  refine ⟨J, hJ, fun x => ?_⟩
  have e : (V x ⊗ₖ (1 : Matrix (A × B) (A × B) ℂ)) * J = J * P x := by
    unfold J
    rw [Matrix.mul_smul, Matrix.smul_mul, equivariance V P c hP hc hVmul hPmul x]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hJ, Matrix.one_mul]

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.PauliExtraction -/
section
/-! # Extracting an embedded Pauli family by an isometry

Matching the symplectic form gives the correct multiplication signs
after a phase change. Extending that change by one off the image
keeps the trace basis complete.
-/
namespace Noncomputability.RealPauli
open Survival Purity
open scoped Matrix Kronecker

theorem extract_paulis {S : Type} [AddCommGroup S] [Module (ZMod 2) S]
    [Module.Finite (ZMod 2) S] [Fintype S] [DecidableEq S] {b m a : ℕ}
    (p : S →+ Label b m) (q : S →+ Label a 1) (hq : Function.Injective q)
    (h : ∀ x y, cross (p x) (p y) + cross (p y) (p x) =
      cross (q x) (q y) + cross (q y) (q x)) :
    ∃ (Q : Label a 1 → Matrix (Rows a 1) (Rows a 1) ℂ)
      (J : Matrix (Rows a 1 × (Rows a 1 × Rows b m)) (Rows b m) ℂ),
      TraceBasis Q ∧ Jᴴ * J = 1 ∧ ∀ x,
      W (p x) = Jᴴ * (Q (q x) ⊗ₖ (1 : Matrix (Rows a 1 × Rows b m) (Rows a 1 × Rows b m) ℂ)) * J := by
  obtain ⟨t,ht,mul⟩ := phase_lift p q h
  let u := Function.extend q t (fun _ => 1)
  have hu (x : S) : u (q x) = t x := hq.extend_apply _ _ _
  have norm (z : Label a 1) : Complex.normSq (u z) = 1 := by
    by_cases hz : z ∈ Set.range q
    · obtain ⟨x,rfl⟩ := hz
      rw [hu,ht]
    · simp [u,Function.extend_apply' _ _ _ hz]
  let Q := fun z => u z • W z
  have basis : TraceBasis Q := phase_basis u norm
  let c := fun x y => sign (cross (p x) (p y))
  have prodQ (x y) : Q (q x) * Q (q y) = c x y • Q (q (x+y)) := by
    simpa only [Q,c,hu] using mul x y
  have prodP (x y) : W (p x) * W (p y) = c x y • W (p (x+y)) := by
    rw [W_mul,map_add]
  have gram (x y) : ((Q (q x))ᴴ * Q (q y)).trace =
      if x = y then (Fintype.card (Rows a 1) : ℂ) else 0 := by
    simp only [basis.gram,hq.eq_iff]
  obtain ⟨J,hJ,incl⟩ := ReferencePurity.extract (fun x => Q (q x)) (fun x => W (p x)) c
    (fun _ => W_unitary _) (fun _ _ => sign_normSq _) prodQ prodP gram
  exact ⟨Q,J,basis,hJ,incl⟩

end Noncomputability.RealPauli
end

/- Noncomputability.SymplecticEmbedding -/
section
/-! # Compressing binary Pauli labels while preserving commutators

A noncommuting pair spans a hyperbolic plane. Projecting off that plane
leaves the radical unchanged, and storing its two coordinates costs one
qubit. The final radical is stored in shift coordinates alone.
-/
noncomputable section
namespace Noncomputability.RealPauli

open Survival Module

private abbrev Bit := ZMod 2

variable {S : Type} [AddCommGroup S] {b m : ℕ}

theorem commForm_comm (p : S →+ Label b m) (x y : S) : commForm p x y = commForm p y x :=
  add_comm _ _

theorem commForm_self (p : S →+ Label b m) (x : S) : commForm p x x = 0 :=
  (by decide : ∀ z : ZMod 2, z + z = 0) _

theorem commForm_add_right (p : S →+ Label b m) (x y z : S) :
    commForm p x (y+z) = commForm p x y + commForm p x z := by
  rw [commForm_comm, commForm_add, commForm_comm p y, commForm_comm p z]

section Split

variable [Module (ZMod 2) S] (p : S →+ Label b m) (u v : S)

private def coords : S →ₗ[Bit] Bit × Bit where
  toFun x := (commForm p x v, commForm p x u)
  map_add' x y := Prod.ext (commForm_add p x y v) (commForm_add p x y u)
  map_smul' c x := Prod.ext (commForm_smul p c x v) (commForm_smul p c x u)

private def plane (c : Bit × Bit) : S := c.1 • u + c.2 • v

private theorem plane_add (c d : Bit × Bit) : plane u v (c+d) = plane u v c + plane u v d := by
  simp only [plane, Prod.fst_add, Prod.snd_add, add_smul]
  exact add_add_add_comm _ _ _ _

private theorem pairing_plane (x : S) (d : Bit × Bit) :
    commForm p x (plane u v d) =
      (coords p u v x).2 * d.1 + (coords p u v x).1 * d.2 := by
  rw [commForm_comm, plane, commForm_add, commForm_smul, commForm_smul,
    commForm_comm p u, commForm_comm p v, mul_comm d.1, mul_comm d.2]
  rfl

variable (h : commForm p u v = 1)

include h in
private theorem coords_plane (d : Bit × Bit) : coords p u v (plane u v d) = d := by
  have h' := (commForm_comm p v u).trans h
  ext <;> simp [coords, plane, commForm_add, commForm_smul, commForm_self, h, h']

private def remainder (h : commForm p u v = 1) : S →+ (coords p u v).ker where
  toFun x := ⟨x - plane u v (coords p u v x), by
    rw [LinearMap.mem_ker, map_sub, coords_plane p u v h, sub_self]⟩
  map_zero' := by ext; simp [plane]
  map_add' x y := by
    apply Subtype.ext
    change x + y - plane u v (coords p u v (x + y)) =
      (x - plane u v (coords p u v x)) + (y - plane u v (coords p u v y))
    rw [map_add, plane_add]
    abel

private theorem recover (x : S) :
    (remainder p u v h x : S) + plane u v (coords p u v x) = x := sub_add_cancel _ _

private theorem ortho (t : (coords p u v).ker) (d : Bit × Bit) :
    commForm p (t : S) (plane u v d) = 0 := by
  rw [pairing_plane, LinearMap.mem_ker.mp t.property]
  simp

private theorem split_form (x y : S) :
    commForm p x y =
      commForm p (remainder p u v h x) (remainder p u v h y) +
      ((coords p u v x).2 * (coords p u v y).1 + (coords p u v x).1 * (coords p u v y).2) := by
  calc
    _ = commForm p ((remainder p u v h x : S) + plane u v (coords p u v x))
        ((remainder p u v h y : S) + plane u v (coords p u v y)) := by rw [recover, recover]
    _ = _ := by
      rw [commForm_add, commForm_add_right, commForm_add_right, ortho,
        commForm_comm p (plane u v (coords p u v x)) (remainder p u v h y : S), ortho,
        pairing_plane, coords_plane p u v h, add_zero, zero_add]

include h in
private theorem kernel_dim [Module.Finite (ZMod 2) S] :
    2 + finrank Bit (coords p u v).ker = finrank Bit S := by
  have surj : Function.Surjective (coords p u v) := fun d => ⟨_, coords_plane p u v h d⟩
  have hd := (coords p u v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_prod, Module.finrank_self] at hd
  exact hd

private def restricted : (coords p u v).ker →+ Label b m :=
  p.comp (coords p u v).ker.subtype.toAddMonoidHom

include h in
private theorem radical_dim :
    finrank Bit (radical (restricted p u v)) = finrank Bit (radical p) := by
  let T := (coords p u v).ker
  let R := radical (restricted p u v)
  have lift (x : R) : ((x : T) : S) ∈ radical p := by
    intro y
    have hz : commForm p ((x : T) : S) (remainder p u v h y) = 0 :=
      x.property (remainder p u v h y)
    change commForm p ((x : T) : S) y = 0
    rw [← recover p u v h y, commForm_add_right, hz, ortho, zero_add]
  let f : R →ₗ[Bit] radical p := (T.subtype.comp R.subtype).codRestrict _ lift
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : radical p => (z : S)) e))
    · intro x
      let t : T := ⟨x, LinearMap.mem_ker.mpr (Prod.ext (x.property v) (x.property u))⟩
      exact ⟨⟨t, fun y => x.property y⟩, rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

end Split

section Append

/-- Store the two plane coordinates as the first shift and phase bits. -/
private def prepend (a : ℕ) : (Bit × Bit) × Label a 1 →+ Label (a+1) 1 where
  toFun z := (fun i => Fin.cons z.1.1 (z.2.1 i), fun i => Fin.cons z.1.2 (z.2.2 i))
  map_zero' := by
    ext i j <;> cases j using Fin.cases <;> simp
  map_add' x y := by
    ext i j <;> cases j using Fin.cases <;> simp

private theorem prepend_inj (a : ℕ) : Function.Injective (prepend a) := by
  intro x y h
  have f (i : Fin 1) : x.1.1 = y.1.1 ∧ x.2.1 i = y.2.1 i :=
    by simpa [prepend] using congrArg (fun z : Label (a+1) 1 => z.1 i) h
  have g (i : Fin 1) : x.1.2 = y.1.2 ∧ x.2.2 i = y.2.2 i :=
    by simpa [prepend] using congrArg (fun z : Label (a+1) 1 => z.2 i) h
  exact Prod.ext (Prod.ext (f 0).1 (g 0).1)
    (Prod.ext (funext fun i => (f i).2) (funext fun i => (g i).2))

private theorem prepend_cross {a : ℕ} (c d : Bit × Bit) (x y : Label a 1) :
    cross (prepend a (c,x)) (prepend a (d,y)) = c.2 * d.1 + cross x y := by
  simp [prepend, cross, dot, Fin.sum_univ_succ]

end Append

variable [Module (ZMod 2) S]

private def Fits (p : S →+ Label b m) : Prop :=
  ∃ a : ℕ, 2*a = finrank Bit S + finrank Bit (radical p) ∧
    ∃ q : S →+ Label a 1, Function.Injective q ∧ ∀ x y, commForm p x y = commForm q x y

private theorem fit_plane [Module.Finite (ZMod 2) S] (p : S →+ Label b m) (u v : S)
    (h : commForm p u v = 1) (ih : Fits (restricted p u v)) : Fits p := by
  obtain ⟨a, ha, q, hq, he⟩ := ih
  let c := coords p u v
  let r := remainder p u v h
  let f := (prepend a).comp (c.toAddMonoidHom.prod (q.comp r))
  refine ⟨a+1, ?_, f, ?_, ?_⟩
  · rw [radical_dim p u v h] at ha
    have dim := kernel_dim p u v h
    omega
  · intro x y e
    have eq : (c x, q (r x)) = (c y, q (r y)) := prepend_inj a e
    have h₁ : c x = c y := congrArg Prod.fst eq
    have h₂ : r x = r y := hq (congrArg Prod.snd eq)
    calc
      x = (r x : S) + plane u v (c x) := (recover p u v h x).symm
      _ = (r y : S) + plane u v (c y) := by rw [h₁, h₂]
      _ = y := recover p u v h y
  · intro x y
    rw [split_form p u v h]
    change commForm (restricted p u v) (r x) (r y) +
      ((c x).2 * (c y).1 + (c x).1 * (c y).2) =
        cross (prepend a (c x, q (r x))) (prepend a (c y, q (r y))) +
          cross (prepend a (c y, q (r y))) (prepend a (c x, q (r x)))
    rw [he, prepend_cross, prepend_cross, mul_comm (c y).2, commForm]
    abel

private theorem fit_commuting [Module.Finite (ZMod 2) S] (p : S →+ Label b m)
    (h : ∀ x y, commForm p x y = 0) : Fits p := by
  let e := Module.finBasis Bit S
  let q : S →+ Label (finrank Bit S) 1 :=
    { toFun := fun x => (fun _ i => e.repr x i, 0)
      map_zero' := by ext <;> simp
      map_add' := by intro x y; ext <;> simp }
  refine ⟨finrank Bit S, ?_, q, ?_, ?_⟩
  · have ht : radical p = ⊤ := top_unique (fun x _ => h x)
    rw [ht, finrank_top, two_mul]
  · intro x y he
    apply e.repr.injective
    exact Finsupp.ext fun i => congrArg (fun z => z.1 0 i) he
  · intro x y
    rw [h]
    simp [commForm, q, cross, dot]

private theorem fit_dim (d : ℕ) :
    ∀ {S : Type} [AddCommGroup S] [Module (ZMod 2) S] [Module.Finite (ZMod 2) S]
      (p : S →+ Label b m), finrank Bit S = d → Fits p := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S _ _ _ p hd
    by_cases h : ∀ x y, commForm p x y = 0
    · exact fit_commuting p h
    obtain ⟨u,hu⟩ := not_forall.mp h
    obtain ⟨v,hv⟩ := not_forall.mp hu
    have h₁ : commForm p u v = 1 :=
      ((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) _).resolve_left hv
    apply fit_plane p u v h₁
    have dim := kernel_dim p u v h₁
    exact ih _ (show finrank Bit (coords p u v).ker < d by omega) (restricted p u v) rfl

/-- A family of n binary Pauli directions with an r-dimensional commutation
radical embeds into (n+r)/2 qubits. The map p need not be injective. -/
theorem symplectic_embedding {S : Type} [AddCommGroup S] [Module (ZMod 2) S]
    [Module.Finite (ZMod 2) S] {b m : ℕ} (p : S →+ Label b m) :
    ∃ a : ℕ, 2*a = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) (radical p) ∧
      ∃ q : S →+ Label a 1, Function.Injective q ∧ ∀ x y,
        cross (p x) (p y) + cross (p y) (p x) = cross (q x) (q y) + cross (q y) (q x) :=
  fit_dim _ p rfl

end Noncomputability.RealPauli
end
end

/- Noncomputability.Displacements -/
section
/-!
# Implementing binary commutation characters on Pauli matrices

The block coordinates need only be additive. Distinct blocks need not
commute. Each binary character changes the signs of the Pauli basis in
a way that preserves its multiplication table.
-/
noncomputable section
namespace Noncomputability.Mask
open RealPauli Purity
open scoped Matrix
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
  {b m : ℕ} (e : Label d ≃+ Survival.Label b m)

omit [DecidableEq Ω] in
theorem keep_iff (g : Flag d) (x : Label d) :
    keep d g x = true ↔ ∀ φ : erase d g, sign (φ.val x) = 1 := by
  refine ⟨fun h φ => by rw [φ.property x h,sign_zero],fun h => ?_⟩
  rw [keep,decide_eq_true_eq]
  intro i
  funext j
  let φ : Dual d :=
    { toFun := fun z => (g i (z i)).2 j
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have mem : φ ∈ erase d g := by
    intro z hz
    rw [keep,decide_eq_true_eq] at hz
    exact congrFun (hz i) j
  have eq : sign ((g i (x i)).2 j) = 1 := h ⟨φ,mem⟩
  by_contra hn
  have ne : (g i (x i)).2 j ≠ 0 := hn
  norm_num [sign,ne] at eq

theorem pauli_basis : TraceBasis (fun x => W (e x)) where
  card := (Fintype.card_congr e.toEquiv).trans W_basis.card
  gram := by
    intro x y
    simp only [W_basis.gram,e.injective.eq_iff]

omit [DecidableEq Ω] [Fintype Ω] in
/-- Every dual coordinate is implemented by conjugation. This choice
depends only on the basis and is common to all mask flags and inputs. -/
theorem displacements :
    ∃ U : Dual d → unitary (Register b m), ∀ φ x,
      (U φ).valᴴ * W (e x) * (U φ).val = sign (φ x) • W (e x) := by
  have single (φ : Dual d) : ∃ U : unitary (Register b m), ∀ x,
      U.valᴴ * W (e x) * U.val = sign (φ x) • W (e x) := by
    let s := fun z => φ (e.symm z)
    let g : Survival.LabelGroup b m := 1
    have h0 : s 0 = 0 := by simp [s]
    have hs (x y : Survival.Label b m) :
        s (x+y) + cross x y = s x + s y + cross (g.val x) (g.val y) := by
      change s (x+y) + cross x y = s x + s y + cross x y
      simp [s]
    obtain ⟨U,hu,_,he⟩ := real_unitary_conjugacy W (signed g s)
      W_basis (signed_basis g s) W_zero (signed_zero g s h0)
      W_unitary (signed_unitary g s) W_real (signed_real g s)
      (fun x y => sign (cross x y)) (fun _ _ => sign_normSq _) W_mul (signed_mul g s hs)
    refine ⟨⟨U,hu⟩,fun x => ?_⟩
    have a := undo (U := ⟨U,hu⟩) (g := g) (s := s) he (e x)
    change Uᴴ * W (e x) * U = sign (φ (e.symm (e x))) • W (e x) at a
    rwa [e.symm_apply_apply] at a
  choose U hU using single
  exact ⟨U,hU⟩

end Noncomputability.Mask
end
end

/- Noncomputability.Ordinary -/
section
/-!
# The second ordinary mask with a reference

The displacements act on the masked side alone. We compute the survival
probabilities for the uniform binary flags and apply the reference estimate
to all supports. The only geometric input to the numerical bounds is an
enclosure of each support within the stated dimension.
-/
namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Purity
set_option synthInstance.maxSize 4096

theorem ordinary {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) :
    ∃ U : Dual d → unitary (Matrix (Rows b m) (Rows b m) ℂ),
      ∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)),
      let σ := fun g => twirlState U (erase d g) ρ
      MaskAction (fun x => W (e x)) ρ σ (keep d) ∧
      ∀ (N : ℕ), Fintype.card Ω = 60*N →
      ∀ R : ∀ S, Enclosure (fun x => W (e x)) ρ (fibre (support d) S),
      (∀ S, (R S).dim ≤ 2^(width d S + 120*N)) →
      ((b*m : ℕ) : ℝ) - 180 * N ≤ ∑ g, weight d g * (σ g).vonNeumann ∧
      ∀ M : ℝ, (∀ S, (R S).purity ≤ M) →
        (2 : ℝ)^(b*m) * ∑ g, weight d g * (density (σ g)).purity ≤ 2^(180*N) * M := by
  obtain ⟨U,hU⟩ := displacements d e
  refine ⟨U,?_⟩
  intro E hE de ρ
  let P := fun x => W (e x)
  let σ := fun g => twirlState U (erase d g) ρ
  have act : MaskAction P ρ σ (keep d) :=
    twirl_action P ρ U (erase d) (keep d) (fun φ x => sign (φ x))
      (fun g h x => sign_add (g x) (h x)) hU (keep_iff d)
  refine ⟨act,?_⟩
  intro N hc R dim
  have hd : Fintype.card (Rows b m) = 2^(b*m) := by
    simp only [Rows, Sharing.Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]
  refine ⟨mean_entropy N (b*m) P (pauli_basis d e) ρ σ (weight d)
    (weight_nonneg d) (weight_sum d) (keep d) (support d) (width d)
    hd hc act (survive_le d) R dim,?_⟩
  intro M bound
  exact reference_bound N (b*m) M P (pauli_basis d e) ρ σ (weight d)
    (keep d) (support d) (width d) hd hc act (survive_le d) R dim bound

end Noncomputability.Mask
end

/- Noncomputability.Geometry -/
section
/-!
# From small commutation radicals to the reference entropy estimate

We embed each union of width w into a Pauli space on w + r/2 qubits,
where r is its commutation nullity. A local isometry realizes the embedding
on the observables. The reference register is unchanged.
-/
namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival
open scoped Matrix Kronecker
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 600000 in
theorem enclose_with_purity {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
    {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)) :
    ∀ M : ℝ,
    (∀ (a : ℕ) (L : Matrix (Rows a 1 × (Rows a 1 × Rows b m)) (Rows b m) ℂ)
      (hL : Lᴴ * L = 1), (Purity.density (factorState ρ L hL)).purity ≤ M) →
    ∃ R : Enclosure (fun x => W (e x)) ρ (fibre (support d) S),
      R.dim = 2^(width d S + nullity d e S / 2) ∧ R.purity ≤ M := by
  intro M cut
  let p := localLabels d e S
  obtain ⟨a,ha,q,hq,hform⟩ := symplectic_embedding p
  obtain ⟨Q,J,basis,hJ,incl⟩ := extract_paulis p q hq hform
  let i : ↥(fibre (support d) S) ↪ Survival.Label a 1 :=
    ⟨fun x => q (restrict d S x),hq.comp (restrict_inj d S)⟩
  have match' (x : ↥(fibre (support d) S)) : W (e x.val) =
      Jᴴ * (Q (i x) ⊗ₖ (1 : Matrix (Rows a 1 × Rows b m) (Rows a 1 × Rows b m) ℂ)) * J := by
    have h : p (restrict d S x) = e x.val := congrArg e (restrict_eq d S x)
    exact (congrArg W h.symm).trans (incl _)
  refine ⟨factorEnclosure (fun x => W (e x)) ρ _ J hJ Q basis i match',?_,cut a J hJ⟩
  change Fintype.card (Rows a 1) = _
  change 2*a = Module.finrank (ZMod 2) (Pieces d S) + nullity d e S at ha
  rw [pieces_dim] at ha
  have dim : a = width d S + nullity d e S / 2 := by omega
  simp only [Rows,Sharing.Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_one,dim]

theorem enclose {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
    {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)) :
    ∃ R : Enclosure (fun x => W (e x)) ρ (fibre (support d) S),
      R.dim = 2^(width d S + nullity d e S / 2) := by
  obtain ⟨R,dim,_⟩ := enclose_with_purity d e S ρ 1 (fun _ _ _ => purity_le_one _)
  exact ⟨R,dim⟩

theorem ordinary_entropy {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) (N : ℕ)
    (hc : Fintype.card Ω = 60*N) (small : ∀ S, nullity d e S ≤ 240*N) :
    ∃ U : Dual d → unitary (Matrix (Rows b m) (Rows b m) ℂ),
      ∀ (E : Type) [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)),
      let σ := fun g => twirlState U (erase d g) ρ
      MaskAction (fun x => W (e x)) ρ σ (keep d) ∧
      ((b*m : ℕ) : ℝ) - 180 * N ≤ ∑ g, weight d g * (σ g).vonNeumann := by
  obtain ⟨U,hU⟩ := ordinary d e
  refine ⟨U,?_⟩
  intro E hE de ρ
  choose R dim using fun S => enclose d e S ρ
  have size (S) : (R S).dim ≤ 2^(width d S + 120*N) := by
    rw [dim]
    exact Nat.pow_le_pow_right (by decide) (by have := small S; omega)
  exact ⟨(hU E ρ).1, ((hU E ρ).2 N hc R size).1⟩

end Noncomputability.Mask
end

/- Noncomputability.RetainPurity -/
section
/-! # Purity of a fixed retained block union

Twirl over the annihilator of a block union S. Exactly the labels whose
support lies inside S survive, including the identity. Embed this entire
family into one Pauli factor chosen independently of the reference and
input state.
-/

namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Purity Finset
open scoped Matrix Kronecker
set_option synthInstance.maxSize 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
  {b m : ℕ} (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)

omit [DecidableEq Ω] in
private theorem outside_zero {x : Mask.Label d} {i : Ω}
    (hx : support d x ⊆ S) (hi : i ∉ S) : x i = 0 := by
  by_contra h
  exact hi (hx (mem_filter.mpr ⟨mem_univ i, h⟩))

omit [DecidableEq Ω] in
/-- An omitted nonzero block is detected by one of its binary coordinates. -/
theorem forget_iff (x : Mask.Label d) :
    support d x ⊆ S ↔ ∀ φ : forget d S, sign (φ.val x) = 1 := by
  refine ⟨fun h φ => by rw [φ.property x h, sign_zero], fun h => ?_⟩
  intro i hi
  by_contra hs
  have vanish (v : Block (d i) →+ Sharing.Word (d i)) : v (x i) = 0 := by
    funext j
    let φ : Dual d :=
      { toFun := fun z => v (z i) j
        map_zero' := by simp
        map_add' := fun _ _ => by simp }
    have mem : φ ∈ forget d S := by
      intro z hz
      change v (z i) j = 0
      rw [outside_zero d S hz hs, map_zero]
      rfl
    have eq : sign (v (x i) j) = 1 := h ⟨φ, mem⟩
    by_contra hn
    have ne : v (x i) j ≠ 0 := hn
    norm_num [sign, ne] at eq
  exact (mem_filter.mp hi).2 <|
    Prod.ext (vanish (AddMonoidHom.fst _ _)) (vanish (AddMonoidHom.snd _ _))

variable (U : Dual d → unitary (Register b m))
  (hU : ∀ φ x, (U φ).valᴴ * W (e x) * (U φ).val = sign (φ x) • W (e x))
include hU

/-- The twirl preserves or kills each full matrix of reference coefficients. -/
theorem retain_coeff {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m))
    (x : Mask.Label d) :
    coeff (twirlState U (forget d S) ρ).matrix (W (e x)) =
      if support d x ⊆ S then coeff ρ.matrix (W (e x)) else 0 := by
  have act := twirl_action (fun x => W (e x)) ρ U (forget d)
    (fun T x => decide (support d x ⊆ T)) (fun φ x => sign (φ x))
    (fun φ ψ x => sign_add (φ x) (ψ x)) hU
    (fun T x => by rw [decide_eq_true_eq]; exact forget_iff d T x)
  simpa only [decide_eq_true_eq] using act S x

/-- Parseval for a fixed mask, including labels with support strictly smaller than S. -/
theorem retain_parseval {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)) :
    (2 : ℝ)^(b*m) * (density (twirlState U (forget d S) ρ)).purity =
      ∑ x ∈ univ.filter (fun x : Mask.Label d => support d x ⊆ S),
        hsSq (coeff ρ.matrix (W (e x))) := by
  have hd : (Fintype.card (Rows b m) : ℝ) = (2 : ℝ)^(b*m) := by
    simp [Rows, Sharing.Word, ZMod.card, pow_mul]
  rw [← hd, ← parseval_state (fun x => W (e x)) (pauli_basis d e), sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [retain_coeff d e S U hU ρ x]
  split <;> simp [hsSq]

set_option maxHeartbeats 700000 in
/-- The same local isometry works for every reference and every joint input. -/
theorem retain_purity :
    ∃ (a : ℕ) (J : Matrix (Rows a 1 × (Rows a 1 × Rows b m)) (Rows b m) ℂ)
      (hJ : Jᴴ * J = 1), a = width d S + nullity d e S / 2 ∧
      ∀ {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Rows b m)),
        (2 : ℝ)^(b*m) * (density (twirlState U (forget d S) ρ)).purity ≤
          (2 : ℝ)^a * (density (factorState ρ J hJ)).purity := by
  let p := localLabels d e S
  obtain ⟨a,ha,q,hq,hform⟩ := symplectic_embedding p
  obtain ⟨Q,J,basis,hJ,incl⟩ := extract_paulis p q hq hform
  change 2*a = Module.finrank (ZMod 2) (Pieces d S) + nullity d e S at ha
  rw [pieces_dim] at ha
  refine ⟨a,J,hJ,by omega,?_⟩
  let K := univ.filter (fun x : Mask.Label d => support d x ⊆ S)
  let cut (x : ↥K) : Pieces d S := fun i => x.val i.val
  have restore (x : ↥K) : includeBlocks d S (cut x) = x.val := by
    funext i
    by_cases hi : i ∈ S
    · simp [includeBlocks, cut, hi]
    · have hz := outside_zero d S (mem_filter.mp x.property).2 hi
      simp [includeBlocks, hi, hz]
  have inj : Function.Injective cut := by
    intro x y h
    exact Subtype.ext ((restore x).symm.trans
      ((congrArg (includeBlocks d S) h).trans (restore y)))
  let index : ↥K ↪ Survival.Label a 1 := ⟨fun x => q (cut x), hq.comp inj⟩
  have matching (x : ↥K) : W (e x.val) =
      Jᴴ * (Q (index x) ⊗ₖ (1 : Matrix (Rows a 1 × Rows b m) (Rows a 1 × Rows b m) ℂ)) * J := by
    have h : p (cut x) = e x.val := congrArg e (restore x)
    exact (congrArg W h.symm).trans (incl _)
  intro E hE de ρ
  have hd : (Fintype.card (Rows a 1) : ℝ) = (2 : ℝ)^a := by
    simp [Rows, Sharing.Word, ZMod.card]
  rw [retain_parseval d e S U hU ρ, ← hd]
  exact factor_projection (fun x => W (e x)) ρ K J hJ Q basis index matching

end Noncomputability.Mask
end

/- Noncomputability.ProjectLabel -/
section
/-! # The Pauli action of a fixed displacement average

The conjugations in the state picture have the same binary signs as
their adjoints. Averaging those signs retains precisely the labels in
the designated union of blocks.
-/

namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Finset
open scoped Matrix Classical
set_option synthInstance.maxSize 4096

variable {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b m : ℕ}
  (e : Mask.Label d ≃+ Survival.Label b m) (S : Finset Ω)
  (U : Dual d → unitary (Register b m))

theorem projection_add (X Y : Register b m) :
    projection d S U (X + Y) = projection d S U X + projection d S U Y := by
  simp only [projection, Matrix.mul_add, Matrix.add_mul, sum_add_distrib, smul_add]

theorem projection_smul (c : ℂ) (X : Register b m) :
    projection d S U (c • X) = c • projection d S U X := by
  simp only [projection, Matrix.mul_smul, Matrix.smul_mul, ← smul_sum]
  exact smul_comm _ _ _

omit [Fintype Ω] in
/-- A binary sign is its own inverse. -/
theorem forward_sign (hU : ActsBySigns d e U) (φ : Dual d) (x : Mask.Label d) :
    (U φ).val * W (e x) * (U φ).valᴴ = sign (φ x) • W (e x) := by
  have hu : (U φ).val * (U φ).valᴴ = 1 := (U φ).property.2
  have h := congrArg (fun M : Register b m => (U φ).val * M * (U φ).valᴴ) (hU φ x)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] at h
  have eq := congrArg (fun M : Register b m => sign (φ x) • M) h
  simpa only [smul_smul, sign_mul_self, one_smul] using eq.symm

/-- Character averaging with the chosen enumeration of the subgroup. -/
private theorem mean_on {G : Type} [AddGroup G] [Fintype G] (χ : G → ℂ)
    (mul : ∀ x y, χ (x+y) = χ x * χ y) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g, χ g =
      if (∀ g, χ g = 1) then 1 else 0 := by
  split
  · rename_i h
    simp [h, Fintype.card_ne_zero]
  · rename_i h
    obtain ⟨a,ha⟩ := not_forall.mp h
    have eq : χ a * (∑ g, χ g) = ∑ g, χ g := by
      simp only [mul_sum, ← mul]
      exact Equiv.sum_comp (Equiv.addLeft a) χ
    have hz : (χ a - 1) * (∑ g, χ g) = 0 := by
      rw [sub_mul, one_mul, eq, sub_self]
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha), mul_zero]

private theorem sign_projection (hU : ActsBySigns d e U) (x : Mask.Label d) :
    projection d S U (W (e x)) =
      if (∀ g : forget d S, sign (g.val x) = 1) then W (e x) else 0 := by
  unfold projection
  simp_rw [forward_sign d e U hU]
  rw [← sum_smul, smul_smul]
  have h := mean_on (fun g : forget d S => sign (g.val x))
    (fun φ ψ => sign_add (φ.val x) (ψ.val x))
  rw [h]
  split <;> simp

theorem project_label [DecidableEq Ω] (hU : ActsBySigns d e U) (x : Mask.Label d) :
    projection d S U (W (e x)) = if support d x ⊆ S then W (e x) else 0 := by
  rw [sign_projection d e S U hU x]
  simp only [← forget_iff d S x]

end Noncomputability.Mask
end

/- Noncomputability.BellCorrection -/
section
/-! # Correcting a switched payload without disturbing the old blocks -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli Finset
open scoped Matrix Kronecker
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

theorem flip_payload (y v : Word b) : flipCharacter y (payload (v,0)) = dot y v := by
  have label : payload (v,0) (.inr ()) = (v,0) := (join b).symm_apply_apply _
  change dot y (payload (v,0) (.inr ())).1 = _
  rw [label]

theorem flip_old (y : Word b) (x : Mask.Label (widths b)) (old : x (.inr ()) = 0) :
    flipCharacter y x = 0 := by
  change dot y (x (.inr ())).1 = 0
  rw [old]
  change dot y 0 = 0
  simp [dot]

/-- Each retained Pauli commutes with every sector projector. -/
theorem switch_projector (t : Fin 3) (x : Mask.Label (widths b)) (hx : Retained t x)
    (y : Word b) : W (physical L w x) * payloadProjector L w y =
      payloadProjector L w y * W (physical L w x) := by
  have comm (v : Word b) : W (physical L w x) * W (physical L w (payload (v,0))) =
      W (physical L w (payload (v,0))) * W (physical L w x) := by
    have eq : cross (physical L w x) (physical L w (payload (v,0))) =
        cross (physical L w (payload (v,0))) (physical L w x) :=
      add_right_cancel ((switch_commutes L w t x hx v).trans
        ((by decide : ∀ a : ZMod 2, a + a = 0) _).symm)
    rw [W_mul, W_mul, eq, add_comm (physical L w x)]
  simp only [payloadProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, comm]

section
variable (U : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (act : Mask.ActsBySigns (widths b) (physical L w) U)
include act

/-- Conjugation translates the sector label by the prescribed binary word. -/
theorem payload_flip (y z : Word b) :
    (U (flipCharacter y)).val * payloadProjector L w z * (U (flipCharacter y)).valᴴ =
      payloadProjector L w (z+y) := by
  simp only [payloadProjector, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul, Mask.forward_sign (widths b) (physical L w) U act, flip_payload,
    smul_smul, dot_add_left, sign_add]

/-- On a common Pauli with no payload coordinate, the corrected
unnormalized sector block is independent of the measured symbol. -/
theorem bell_correction (y : Word b) (x : Mask.Label (widths b)) (old : x (.inr ()) = 0) :
    (U (flipCharacter y)).val * (payloadProjector L w y * W (physical L w x) *
      payloadProjector L w y) * (U (flipCharacter y)).valᴴ =
    payloadProjector L w 0 * W (physical L w x) * payloadProjector L w 0 := by
  let u := (U (flipCharacter y)).val
  have hu : uᴴ * u = 1 := (U (flipCharacter y)).property.1
  have mul (A B : Register (total b) 1) :
      u * (A * B) * uᴴ = (u * A * uᴴ) * (u * B * uᴴ) := by
    conv_rhs =>
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (u * A), hu,
        Matrix.mul_one, Matrix.mul_assoc u A]
  rw [mul, mul]
  unfold u
  rw [payload_flip L w U act, word_add_self, Mask.forward_sign (widths b) (physical L w) U act,
    flip_old _ _ old, RealPauli.sign_zero, one_smul]

end

private theorem shift_cross (v u : Word b) :
    cross (physical L w (payload (v,0))) (physical L w (payload (u,0))) = 0 := by
  let f (x : Word b) : Survival.Label b 1 := (fun _ => x,0)
  let e := Mask.portEquiv (widths b) (physical L w) 1
  have he (v : Word b) : e (Control.payloadArray b 1 (f v)) = physical L w (payload (v,0)) := by
    have labels : ∀ j, (fun i => Control.payloadArray b 1 (f v) (j,i)) = payload (v,0) := by
      intro j
      funext i
      rcases i with ((i|i)|⟨⟩)
      · rfl
      · rfl
      · exact (join b).symm_apply_apply (v,0) |>.symm
    apply Prod.ext <;> funext j <;> rw [Fin.eq_zero j]
    · change (physical L w (fun i => Control.payloadArray b 1 (f v) (0,i))).1 0 = _
      rw [labels]
    · change (physical L w (fun i => Control.payloadArray b 1 (f v) (0,i))).2 0 = _
      rw [labels]
  have h := Control.payload_cross L w 1 (f v) (f u)
  change cross (Mask.flatLabels _ _ (e (Control.payloadArray b 1 (f v))))
    (Mask.flatLabels _ _ (e (Control.payloadArray b 1 (f u)))) = _ at h
  rw [Mask.flat_cross,he,he] at h
  exact h.trans (by simp [f,cross,dot])

private theorem shift_add (v u : Word b) :
    W (physical L w (payload (v,0))) * W (physical L w (payload (u,0))) =
      W (physical L w (payload (v+u,0))) := by
  have eq : payload (v,0) + payload (u,0) = payload (v+u,0) := by
    rw [payload,payload,payload, ← map_add]
    simp only [Prod.mk_add_mk, zero_add, ← map_add]
  rw [W_mul,shift_cross,RealPauli.sign_zero,one_smul,← map_add,eq]

private theorem character_sum (v : Word b) :
    (∑ y : Word b, sign (dot y v)) = if v = 0 then (Fintype.card (Word b) : ℂ) else 0 := by
  by_cases hv : v = 0
  · simp [hv,dot]
  have ne : ((0,fun _ => v) : Survival.Label b 1) ≠ 0 := by
    intro h
    exact hv (congrArg (fun x : Survival.Label b 1 => x.2 0) h)
  rw [if_neg hv]
  have h := W_trace_zero _ ne
  rw [Matrix.trace,← Equiv.sum_comp (oneRow b).toEquiv] at h
  simp only [Matrix.diag_apply,W_apply,add_zero,if_true,parity,Fin.sum_univ_one] at h
  exact (sum_congr rfl fun y _ => congrArg sign (dot_symm y v)).trans h

/-- The Fourier sectors are self-adjoint. -/
theorem payload_projector_adjoint (y : Word b) :
    (payloadProjector L w y)ᴴ = payloadProjector L w y := by
  simp only [payloadProjector,Matrix.conjTranspose_smul,star_inv₀,star_natCast,
    Matrix.conjTranspose_sum,sign_star,W_adjoint,shift_cross,RealPauli.sign_zero,one_smul]

/-- The sector label records all eigenvalues of the payload shifts. -/
theorem payload_eigenvalue (v y : Word b) :
    W (physical L w (payload (v,0))) * payloadProjector L w y =
      sign (dot y v) • payloadProjector L w y := by
  let F (u : Word b) := sign (dot y u) • W (physical L w (payload (u,0)))
  have term (u : Word b) :
      sign (dot y u) • W (physical L w (payload (v+u,0))) = sign (dot y v) • F (v+u) := by
    simp only [F,dot_add,sign_add,smul_smul,← mul_assoc,sign_mul_self,one_mul]
  simp only [payloadProjector, Matrix.mul_smul, Matrix.mul_sum, shift_add, term]
  have translate : (∑ x : Word b, F (v+x)) = ∑ x, F x :=
    Equiv.sum_comp (Equiv.addLeft v) F
  rw [← smul_sum,translate]
  exact smul_comm _ _ _

/-- Distinct sectors are orthogonal and each sector is idempotent. -/
theorem payload_projector_mul (y z : Word b) :
    payloadProjector L w y * payloadProjector L w z =
      if y = z then payloadProjector L w z else 0 := by
  conv_lhs =>
    lhs
    unfold payloadProjector
  simp only [Matrix.smul_mul,Matrix.sum_mul,payload_eigenvalue,smul_smul,← sign_add,
    ← dot_add_left,← sum_smul]
  have eq : (∑ v, sign (dot (y+z) v)) =
      if y+z = 0 then (Fintype.card (Word b) : ℂ) else 0 := by
    simp_rw [dot_symm (y+z)]
    exact character_sum _
  rw [eq]
  by_cases h : y = z
  · subst y
    simp [word_add_self]
  · have hz : y+z ≠ 0 := fun he => h (add_right_cancel (he.trans (word_add_self z).symm))
    simp [hz,h]

theorem payload_projector_sum : (∑ y, payloadProjector L w y) = 1 := by
  have zero : payload ((0 : Word b),0) = 0 := by simp [payload]
  simp only [payloadProjector,← smul_sum]
  rw [sum_comm]
  simp only [← sum_smul,character_sum,ite_smul,zero_smul]
  simp [zero]

end Noncomputability.Graph
end

/- Noncomputability.SectorMapModel -/
section
/-! # Displacement averages and matrix blocks in a local basis -/
noncomputable section
namespace Noncomputability.ReferencePurity
open scoped Matrix Kronecker Classical

variable {A I B G : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [AddGroup G] [Fintype G]

/-- The action on matrices, including off-diagonal blocks of joint states. -/
def noiseMap (U : G → unitary (Matrix A A ℂ)) (H : AddSubgroup G) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun X := (Fintype.card H : ℂ)⁻¹ • ∑ g : H, (U g.val).val * X * (U g.val).valᴴ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    exact smul_comm _ _ _

/-- Split the ports by P, rotate the first factor by L and read one block. -/
def sectorBlock (P : A ≃ I × B) (L : unitary (Matrix I I ℂ)) (i j : I) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun X := block ((L.val ⊗ₖ (1 : Matrix B B ℂ)) * X.submatrix P.symm P.symm *
    (L.val ⊗ₖ (1 : Matrix B B ℂ))ᴴ) i j
  map_add' X Y := by
    rw [show (X + Y).submatrix P.symm P.symm = X.submatrix P.symm P.symm + Y.submatrix P.symm P.symm from rfl,
      Matrix.mul_add,Matrix.add_mul]
    rfl
  map_smul' c X := by
    rw [show (c • X).submatrix P.symm P.symm = c • X.submatrix P.symm P.symm from rfl,
      Matrix.mul_smul,Matrix.smul_mul]
    rfl

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.SectorMap -/
section
/-! # Linear action of a subgroup and a local change of basis -/
namespace Noncomputability.ReferencePurity
open Finset
open scoped Matrix Kronecker Classical

theorem sector_product {A I B : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] [Fintype B] [DecidableEq B] (P : A ≃ I × B)
    (L : unitary (Matrix I I ℂ)) (i j : I) (X : Matrix A A ℂ)
    (Y : Matrix I I ℂ) (Z : Matrix B B ℂ)
    (split : X.submatrix P.symm P.symm = Y ⊗ₖ Z) :
    sectorBlock P L i j X = (L.val * Y * L.valᴴ) i j • Z := by
  change block (_ * X.submatrix P.symm P.symm * _) i j = _
  rw [split, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rfl

theorem noise_block {I B G : Type} [Fintype I] [DecidableEq I] [Fintype B]
    [DecidableEq B] [AddGroup G] [Fintype G] (U : G → unitary (Matrix B B ℂ))
    (H : AddSubgroup G) (ρ : QIT.State (I × B)) (i j : I) :
    block (twirlState U H ρ).matrix i j = noiseMap U H (block ρ.matrix i j) :=
  twirl_block U H ρ i j

end Noncomputability.ReferencePurity

namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Matrix Classical

theorem noise_pauli {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m))
    (act : ActsBySigns d e U) (H : AddSubgroup (Dual d)) (x : Label d) :
    noiseMap U H (W (e x)) = if (∀ φ ∈ H, φ x = 0) then W (e x) else 0 := by
  change (Fintype.card H : ℂ)⁻¹ • (∑ g : H, (U g.val).val * W (e x) * (U g.val).valᴴ) = _
  simp_rw [forward_sign d e U act]
  rw [← sum_smul, smul_smul]
  have c := character_mean H (fun φ => sign (φ x)) (fun φ ψ => sign_add (φ x) (ψ x))
  have eq : (∀ φ : H, sign (φ.val x) = 1) ↔ ∀ φ ∈ H, φ x = 0 := by
    have one (t : ZMod 2) : sign t = 1 ↔ t = 0 := by
      rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) t with rfl | rfl <;> norm_num
    exact ⟨fun h φ hφ => (one _).mp (h ⟨φ,hφ⟩), fun h φ => (one _).mpr (h _ φ.property)⟩
  rw [c]
  by_cases h : ∀ φ ∈ H, φ x = 0
  · simp only [if_pos h, if_pos (eq.mpr h), one_smul]
  · simp only [if_neg h, if_neg (mt eq.mp h), zero_smul]

end Noncomputability.Mask
end

/- Noncomputability.NoiseCharacter -/
section
/-! # Independence of the character average from the finite enumeration -/
namespace Noncomputability.Mask
open ReferencePurity RealPauli
open scoped Classical

private theorem pauli_sum {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m))
    (act : ActsBySigns d e U) (H : AddSubgroup (Dual d)) (x : Label d) (F : Fintype (Dual d)) :
    letI := F
    noiseMap U H (W (e x)) = if (∀ φ ∈ H, φ x = 0) then W (e x) else 0 := by
  rw [show F = dualFintype d from Subsingleton.elim _ _]
  exact noise_pauli d e U act H x

/-- The Pauli projection formula for the explicit equality test on block indices. -/
theorem noise_character {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m))
    (act : ActsBySigns d e U) (H : AddSubgroup (Dual d)) (x : Label d) :
    noiseMap U H (W (e x)) = if (∀ φ ∈ H, φ x = 0) then W (e x) else 0 :=
  pauli_sum d e U act H x inferInstance

end Noncomputability.Mask
end

/- Noncomputability.MaskedBell -/
section
/-! # Exactly the common Pauli labels remain on a masked Bell pair -/

namespace Noncomputability.Mask
open Nonadditivity ReferencePurity RealPauli Survival Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m)

private theorem bell_block (i j : Rows b m) :
    block (bellState b m).matrix i j =
      (Fintype.card (Rows b m) : ℂ)⁻¹ • Matrix.single i j (1 : ℂ) := by
  let r := Real.sqrt (1 / (Fintype.card (Rows b m) : ℝ))
  have rr : (r : ℂ) * (r : ℂ) = (Fintype.card (Rows b m) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, show r * r = 1 / (Fintype.card (Rows b m) : ℝ)
      from Real.mul_self_sqrt (by positivity)]
    simp
  ext k l : 1
  change ((r : ℂ) * W (0 : Survival.Label b m) i k) *
    star ((r : ℂ) * W (0 : Survival.Label b m) j l) = _
  by_cases h : k = i <;> by_cases g : l = j <;>
    simp [W_zero, h, g, Ne.symm, rr]

omit [Fintype Ω] [DecidableEq Ω] in
private theorem sum_block (s : Finset (Label d)) (i j : Rows b m) :
    block (((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
      ∑ x ∈ s, W (e x) ⊗ₖ W (e x)) i j =
      ((Fintype.card (Rows b m) : ℂ)^2)⁻¹ • ∑ x ∈ s, W (e x) i j • W (e x) := by
  ext k l : 1
  simp only [block, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul]

/-- For the real Pauli basis the second factor is the same matrix,
including for basis elements whose transpose has the opposite sign. -/
theorem bell_expansion :
    (bellState b m).matrix = ((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
      ∑ x : Label d, W (e x) ⊗ₖ W (e x) := by
  have blocks (i j : Rows b m) : block (bellState b m).matrix i j =
      block (((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
        ∑ x : Label d, W (e x) ⊗ₖ W (e x)) i j := by
    have real (x : Label d) : star (W (e x) i j) = W (e x) i j := by
      rw [W_apply]
      split <;> simp
    have basis := single_expansion (fun x => W (e x)) (pauli_basis d e) i j
    simp only [real] at basis
    have nz : (Fintype.card (Rows b m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [bell_block, sum_block, ← basis, smul_smul, pow_two, mul_inv, mul_assoc,
      inv_mul_cancel₀ nz, mul_one]
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  exact congrArg (fun M => M k l) (blocks i j)

private theorem twirl_sum (U : Dual d → unitary (Register b m)) (act : ActsBySigns d e U)
    (H : AddSubgroup (Dual d)) (s : Finset (Label d)) (ρ : QIT.State (PairRows b m))
    (expansion : ρ.matrix = ((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
      ∑ x ∈ s, W (e x) ⊗ₖ W (e x)) :
    (twirlState U H ρ).matrix = ((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
      ∑ x ∈ s.filter (fun x => ∀ φ ∈ H, φ x = 0), W (e x) ⊗ₖ W (e x) := by
  let s' := s.filter (fun x => ∀ φ ∈ H, φ x = 0)
  have blocks (i j : Rows b m) : block (twirlState U H ρ).matrix i j =
      block (((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
        ∑ x ∈ s', W (e x) ⊗ₖ W (e x)) i j := by
    rw [noise_block, expansion, sum_block, sum_block, map_smul, map_sum]
    unfold s'
    rw [sum_filter]
    apply congrArg (_ • ·)
    refine sum_congr rfl fun x _ => ?_
    rw [map_smul, noise_character d e U act H x]
    split <;> simp
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  exact congrArg (fun M => M k l) (blocks i j)

/-- The two independent twirls select the intersection of the two
annihilators. This holds for arbitrary subgroups of displacements. -/
theorem masked_bell (U V : Dual d → unitary (Register b m))
    (actU : ActsBySigns d e U) (actV : ActsBySigns d e V)
    (H K : AddSubgroup (Dual d)) :
    (maskedBell d U V H K).matrix = ((Fintype.card (Rows b m) : ℂ)^2)⁻¹ •
      ∑ x ∈ common d H K, W (e x) ⊗ₖ W (e x) := by
  let s := univ.filter (fun x : Label d => ∀ φ ∈ K, φ x = 0)
  have second := twirl_sum d e V actV K univ _ (bell_expansion d e)
  have flip : ((twirlState V K (bellState b m)).reindex (Equiv.prodComm _ _)).matrix =
      ((Fintype.card (Rows b m) : ℂ)^2)⁻¹ • ∑ x ∈ s, W (e x) ⊗ₖ W (e x) := by
    ext ⟨i,k⟩ ⟨j,l⟩ : 1
    change (twirlState V K (bellState b m)).matrix (k,i) (l,j) = _
    rw [second]
    simp only [s, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      mul_comm]
  have keep : common d H K = s.filter (fun x => ∀ φ ∈ H, φ x = 0) := by
    ext x
    simp [common, s, and_comm]
  rw [keep]
  exact twirl_sum d e U actU H s _ flip

end Noncomputability.Mask
end

/- Noncomputability.FlatSpectrum -/
section
/-! # Entropy of a state with constant nonzero eigenvalues -/

namespace Noncomputability.Sampling
open scoped ComplexOrder

/-- A scaled projection has just one possible nonzero eigenvalue.
Trace one fixes the total weight of its eigenspace. -/
theorem flat_spectrum {A : Type} [Fintype A] [DecidableEq A] (ρ : QIT.State A)
    (r : ℝ) (flat : ρ.matrix * ρ.matrix = (r : ℂ) • ρ.matrix) :
    ρ.vonNeumann = -QIT.log2 r := by
  let s := ρ.pos.isHermitian.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ _ (star ρ.pos.isHermitian.eigenvectorUnitary)
  have diag : U ρ.matrix = Matrix.diagonal fun i => (s i : ℂ) :=
    ρ.pos.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have eq := congrArg U flat
  rw [map_mul, map_smul, diag, Matrix.diagonal_mul_diagonal] at eq
  have term (i : A) : QIT.xlog2 (s i) = s i * QIT.log2 r := by
    by_cases hi : s i = 0
    · simp [QIT.xlog2, hi]
    have h := congrFun (congrFun eq i) i
    rw [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul] at h
    have value : s i = r :=
      Complex.ofReal_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hi) h)
    rw [QIT.xlog2, if_neg hi, value]
  have one : ∑ i, s i = 1 := by
    have tr : ∑ i, (s i : ℂ) = 1 :=
      ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
    exact Complex.ofReal_injective (by simpa using tr)
  change -(∑ i, QIT.xlog2 (s i)) = _
  simp only [term, ← Finset.sum_mul, one, one_mul]

end Noncomputability.Sampling
end

/- Noncomputability.MaskedSpectrum -/
section
/-! # Flat spectrum of a Bell pair after arbitrary displacement masks -/

namespace Noncomputability.Mask
open RealPauli Survival Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m)

theorem common_translate (H K : AddSubgroup (Dual d)) (x : Label d)
    (hx : x ∈ common d H K) {A : Type} [AddCommMonoid A] (f : Label d → A) :
    ∑ y ∈ common d H K, f (x+y) = ∑ y ∈ common d H K, f y := by
  obtain ⟨h,k⟩ := (mem_filter.mp hx).2
  refine sum_bij (fun y _ => x+y) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨a,b⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro φ hφ
      rw [map_add, h φ hφ, a φ hφ, zero_add]
    · intro φ hφ
      rw [map_add, k φ hφ, b φ hφ, zero_add]
  · exact fun _ _ _ _ eq => add_left_cancel eq
  · intro y hy
    obtain ⟨a,b⟩ := (mem_filter.mp hy).2
    refine ⟨y-x,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,by
      change x + (y-x) = y
      rw [add_comm,sub_add_cancel]⟩
    · intro φ hφ
      rw [map_sub, a φ hφ, h φ hφ, sub_self]
    · intro φ hφ
      rw [map_sub, b φ hφ, k φ hφ, sub_self]

/-- In the paired representation all projective signs cancel. -/
theorem common_fixed (H K : AddSubgroup (Dual d)) (x : Label d) (hx : x ∈ common d H K) :
    (W (e x) ⊗ₖ W (e x)) * (∑ y ∈ common d H K, W (e y) ⊗ₖ W (e y)) =
      ∑ y ∈ common d H K, W (e y) ⊗ₖ W (e y) := by
  let F (x : Label d) := W (e x) ⊗ₖ W (e x)
  have mul (x y) : F x * F y = F (x+y) := by
    dsimp only [F]
    rw [← Matrix.mul_kronecker_mul, W_mul, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, sign_mul_self, one_smul, map_add]
  change F x * (∑ y ∈ common d H K, F y) = _
  rw [mul_sum]
  simp_rw [mul]
  exact common_translate d H K x hx F

private theorem common_square (H K : AddSubgroup (Dual d)) :
    let P := ∑ x ∈ common d H K, W (e x) ⊗ₖ W (e x)
    P * P = ((common d H K).card : ℂ) • P := by
  dsimp only
  rw [sum_mul, sum_congr rfl (common_fixed d e H K), sum_const, Nat.cast_smul_eq_nsmul]

variable (U V : Dual d → unitary (Register b m))
    (actU : ActsBySigns d e U) (actV : ActsBySigns d e V) (H K : AddSubgroup (Dual d))
include actU actV

theorem masked_bell_flat :
    (maskedBell d U V H K).matrix * (maskedBell d U V H K).matrix =
      ((((common d H K).card : ℝ) / (Fintype.card (Rows b m) : ℝ)^2 : ℝ) : ℂ) •
        (maskedBell d U V H K).matrix := by
  rw [masked_bell d e U V actU actV H K, Matrix.smul_mul, Matrix.mul_smul,
    common_square d e H K, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_natCast, div_eq_mul_inv]
  ac_rfl

/-- The entropy is the logarithm of the squared dimension divided by
the size of the common surviving label space. -/
theorem masked_bell_entropy :
    (maskedBell d U V H K).vonNeumann =
      -QIT.log2 (((common d H K).card : ℝ) / (Fintype.card (Rows b m) : ℝ)^2) :=
  Sampling.flat_spectrum _ _ (masked_bell_flat d e U V actU actV H K)

end Noncomputability.Mask
end


