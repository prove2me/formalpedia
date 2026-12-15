-- Prove2me | Definitions.hex_e1.hex_36.Def_NCEntropy12
-- name    : NCEntropy12
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:32:50.464696+00:00
-- url     : https://prove2.me/theorems/e136c6f6-9b94-5437-9492-b6250e67b23f
-- title:
--   Tensor coordinates for the control and graph measurements
-- statement:
--   For each choice of measurement bases the construction supplies three control factors and seven graph factors. An explicit change of coordinates realizes their phase and shift operators on the selected tensor registers. The labels of the unused control and the chosen helper account for the phases that must cancel.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.MovePair, Noncomputability.DualSpan, Noncomputability.MoveSpan, Noncomputability.MoveJoins.

import Definitions.hex_28.hex_a1.Def_NCEntropy11
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/- Noncomputability.MovePair -/
section
/-! # Commuting a graph or payload array with the controls

In physical coordinates the controls see just the first three components.
One port can be tested at a time, with arbitrary control or graph labels.
-/
noncomputable section
namespace Noncomputability.Control
open Graph Mask RealPauli RandomPair Finset
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

variable {b n : ℕ}
local notation "Λ" => Mask.Label (portWidths (widths b) n)
local notation "C" => controlsSites n univ
local notation "H" => fun i : Fin 56 => helperSites (fun _ : Fin n => i)

def ctrlPart (x : Mask.Label (portWidths (widths b) n)) (k : Fin n) : Ctrl b :=
  fun j => x (k,.inl (.inl j))

def graphPart (i : Fin 56) (x : Mask.Label (portWidths (widths b) n)) (k : Fin n) :
    Graph.V b × Graph.V b := x (k,.inl (.inr i))

def ctrlArray (c : Fin n → Ctrl b) : Mask.Label (portWidths (widths b) n)
  | (k,.inl (.inl j)) => c k j
  | (_,.inl (.inr _)) => 0
  | (_,.inr _) => 0

def graphArray (i : Fin 56) (a : Fin n → Graph.V b × Graph.V b) :
    Mask.Label (portWidths (widths b) n)
  | (_,.inl (.inl _)) => 0
  | (k,.inl (.inr j)) => if j = i then a k else 0
  | (_,.inr _) => 0

theorem ctrlArray_on (c : Fin n → Ctrl b) : ctrlArray c ∈ onSites _ C := by
  rintro ⟨k,(j|u)⟩ h
  · rcases j with j|i
    · simp [controlsSites]
    · exact ((mem_filter.mp h).2 rfl).elim
  · exact ((mem_filter.mp h).2 rfl).elim

theorem graphArray_on (i : Fin 56) (a : Fin n → Graph.V b × Graph.V b) :
    graphArray i a ∈ onSites _ (H i) := by
  rintro ⟨k,(j|u)⟩ h
  · rcases j with j|j
    · exact ((mem_filter.mp h).2 rfl).elim
    · by_cases hji : j = i
      · subst j
        simp [helperSites]
      · exact ((mem_filter.mp h).2 (by simp [graphArray,hji])).elim
  · exact ((mem_filter.mp h).2 rfl).elim

theorem graphArray_part (i : Fin 56) (a : Fin n → Graph.V b × Graph.V b) :
    graphPart i (graphArray i a) = a := by
  funext k
  simp [graphPart, graphArray]

variable (L : Fin 5 → RandomPair.Change (Graph.V b)) (w : Fin 56 → RandomPair.Change (Graph.V b))
local notation "eₙ" => flatEquiv (widths b) (physical L w) n

private theorem ctrl_pair (x y : Λ) (hy : y ∈ onSites _ C) :
    character _ eₙ y x = ∑ k, ctrlForm
      (shear (signs L) kind w (pack b (fun j => x (k,j)))).1.1 (ctrlPart y k) := by
  change commForm (eₙ).toAddMonoidHom x y = _
  rw [Mask.flat_form]
  refine sum_congr rfl fun k _ => ?_
  refine (flat_genForm b (shear (signs L) kind w (pack b (fun j => x (k,j))))
    (shear (signs L) kind w (pack b (fun j => y (k,j))))).trans ?_
  rw [controlsSites_shear L w univ y hy k]
  simp only [genForm, helpForm, pair, Survival.dot, Pi.zero_apply, Prod.fst_zero,
    Prod.snd_zero, mul_zero, zero_mul, sum_const_zero, add_zero]
  rfl

theorem graph_pair (i : Fin 56) (x y : Λ) (hx : x ∈ onSites _ (H i)) (hy : y ∈ onSites _ C) :
    character _ eₙ y x = ∑ k, ctrlForm (signs L (Pi.single i (graphPart i x k))) (ctrlPart y k) := by
  rw [ctrl_pair L w x y hy]
  refine sum_congr rfl fun k _ => ?_
  rw [helperSites_shear L w (fun _ => i) x hx k]
  change ctrlForm (0 + signs L (Pi.single i (graphPart i x k)) + controlShift (0 : Graph.V b)) _ = _
  rw [map_zero, zero_add, add_zero]

theorem payload_pair (x y : Λ) (hx : x ∈ onSites _ (payloadSites n)) (hy : y ∈ onSites _ C) :
    character _ eₙ y x = ∑ k, Survival.dot (join b (x (k,.inr ()))) (ctrlPart y k 0).2 := by
  rw [ctrl_pair L w x y hy]
  refine sum_congr rfl fun k _ => ?_
  have hz (j : Fin 3 ⊕ Fin 56) : x (k,.inl j) = 0 := by
    by_contra h
    have ht := hx (mem_filter.mpr ⟨mem_univ (k,.inl j), h⟩)
    simp [payloadSites] at ht
  have hp : pack b (fun j => x (k,j)) = ((0,join b (x (k,.inr ()))),0) :=
    Prod.ext (Prod.ext (funext fun j => hz (.inl j)) rfl) (funext fun i => hz (.inr i))
  rw [hp]
  change ctrlForm (0 + signs L 0 + controlShift _) _ = _
  rw [map_zero, zero_add, zero_add, ctrlForm, sum_eq_single_of_mem 0 (mem_univ _)]
  · change pair (join b (x (k,.inr ())), 0) (ctrlPart y k 0) = _
    simp only [pair]
    erw [dot_symm (ctrlPart y k 0).2 (join b (x (k,.inr ())))]
    simp [Survival.dot]
  · intro j _ hj
    simp [controlShift,hj,pair,Survival.dot]

theorem phases_inside (i : Fin 56) :
    phaseMoves eₙ (helperIndex i).1 ≤ moves _ eₙ C ⊓ forget _ (H i) := by
  rintro _ ⟨z,rfl⟩
  let x : Λ := phases (helperIndex i).1 z
  have hx : x ∈ onSites _ C := by
    rintro ⟨k,(j|u)⟩ hj
    · rcases j with j|t
      · simp [controlsSites]
      · exact ((mem_filter.mp hj).2 rfl).elim
    · exact ((mem_filter.mp hj).2 rfl).elim
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  intro y hy
  change character _ eₙ x y = 0
  rw [graph_pair L w i y x hy hx]
  refine sum_eq_zero fun k _ => graph_diagonal L i _ _ ?_
  intro j
  cases h : (helperIndex i).1 j <;> simp [ctrlPart,x,phases,h] <;> rfl

end Noncomputability.Control
end
end

/- Noncomputability.DualSpan -/
section
namespace Noncomputability.Mask

/-- An additive subgroup of binary characters separating zero is the whole dual. -/
theorem dual_span {Ω : Type} [Fintype Ω] (d : Ω → ℕ) (K : AddSubgroup (Dual d))
    (h : ∀ x : Label d, (∀ φ ∈ K, φ x = 0) → x = 0) : K = ⊤ := by
  classical
  let e : Dual d ≃+ Module.Dual (ZMod 2) (Label d) := AddMonoidHom.toZModLinearMapEquiv 2
  let W : Subspace (ZMod 2) (Module.Dual (ZMod 2) (Label d)) :=
    AddSubgroup.toZModSubmodule 2 (K.comap e.symm.toAddMonoidHom)
  have mem (φ : Dual d) : e φ ∈ W ↔ φ ∈ K := by
    change e.symm (e φ) ∈ K ↔ _
    rw [e.symm_apply_apply]
  have bot : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    apply h x
    intro φ hφ
    exact (Submodule.mem_dualCoannihilator x).mp hx (e φ) ((mem φ).mpr hφ)
  have top : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), bot,
      Submodule.dualAnnihilator_bot]
  apply eq_top_iff.mpr
  intro φ _
  exact (mem φ).mp (by rw [top]; exact Submodule.mem_top)

end Noncomputability.Mask
end

/- Noncomputability.MoveSpan -/
section
/-! # Two tests for generating the entire character group -/
namespace Noncomputability.Mask
open Finset RealPauli
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

omit [DecidableEq Ω] in
theorem join_forget (S : Finset Ω) (K : AddSubgroup (Dual d))
    (detect : ∀ x ∈ onSites d S, (∀ φ ∈ K, φ x = 0) → x = 0) :
    K ⊔ forget d S = ⊤ := by
  apply dual_span
  intro x h
  refine detect x ((forget_iff d S x).mpr ?_) (fun φ hφ => h φ (show φ ∈ K ⊔ forget d S from
    (le_sup_left : K ≤ K ⊔ forget d S) hφ))
  intro φ
  rw [h φ ((le_sup_right : forget d S ≤ K ⊔ forget d S) φ.property), sign_zero]

theorem moves_cover {b m : ℕ} (e : Label d ≃+ Survival.Label b m) (K : AddSubgroup (Dual d))
    (cover : ∀ i, ∃ S : Finset Ω, i ∈ S ∧ moves d e S ≤ K) : K = ⊤ := by
  apply dual_span
  intro x h
  apply form_separates d e
  intro y
  have split : (∑ i, Pi.single i (y i) : Label d) = y := by
    funext j
    rw [Finset.sum_apply, sum_eq_single_of_mem j (mem_univ _), Pi.single_eq_same]
    exact fun i _ hi => Pi.single_eq_of_ne (Ne.symm hi) _
  change character d e y x = 0
  apply h
  rw [← split, map_sum]
  apply K.sum_mem
  intro i _
  obtain ⟨S,hi,hS⟩ := cover i
  apply hS
  refine ⟨_, ?_, rfl⟩
  intro j hj
  by_cases hji : j = i
  · exact hji.symm ▸ hi
  · exact ((mem_filter.mp hj).2 (Pi.single_eq_of_ne hji _)).elim

end Noncomputability.Mask
end

/- Noncomputability.MoveJoins -/
section
/-! # The five subgroup relations for the physical layout

Each vanishing identity for a full array can be tested against a single
port. The graph blocks separate control labels, and the controls detect
each individual graph and the payload. No choice of expander is needed.
-/

namespace Noncomputability.Control
open Graph Mask RandomPair Finset
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
variable {b : ℕ} (L : Fin 5 → RandomPair.Change (Graph.V b)) (w : Fin 56 → RandomPair.Change (Graph.V b))
    (n : ℕ)
local notation "dₙ" => portWidths (widths b) n
local notation "eₙ" => flatEquiv (widths b) (physical L w) n
local notation "C" => controlsSites n univ
local notation "H" => fun i : Fin 56 => helperSites (fun _ : Fin n => i)
local notation "P" => payloadSites n
local notation "A" => moves dₙ eₙ
local notation "B" => forget dₙ

private theorem zero_on {Ω : Type} [Fintype Ω] {d : Ω → ℕ} {x : Mask.Label d}
    {S : Finset Ω} (hx : x ∈ onSites d S) (h : ∀ i ∈ S, x i = 0) : x = 0 := by
  funext i
  by_contra ne
  exact ne (h i (hx (mem_filter.mpr ⟨mem_univ i, ne⟩)))

theorem graph_join (i : Fin 56) : A C ⊔ B (H i) = ⊤ := by
  apply join_forget
  intro x hx h
  apply zero_on hx
  intro j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  apply graph_detect L i (graphPart i x k)
  intro c
  let y := ctrlArray (Pi.single k c)
  have hy := ctrlArray_on (Pi.single k c)
  have test := h (character _ eₙ y) ⟨y,hy,rfl⟩
  rw [graph_pair L w i x y hx hy] at test
  have parts (t) : ctrlPart y t = (Pi.single k c : Fin n → Ctrl b) t := rfl
  simp_rw [parts] at test
  rw [sum_eq_single_of_mem k (mem_univ _), Pi.single_eq_same] at test
  · exact test
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht]
    simp [ctrlForm, pair, Survival.dot]

theorem controls_join : (⨆ i, A (H i)) ⊔ B C = ⊤ := by
  apply join_forget
  intro x hx h
  have detected (k : Fin n) : ctrlPart x k = 0 := by
    apply control_separated L
    intro i a
    let y := graphArray i (Pi.single k a)
    have hy := graphArray_on i (Pi.single k a)
    have sub : A (H i) ≤ ⨆ t, A (H t) := le_iSup (fun t => A (H t)) i
    have test := h (character _ eₙ y) (sub ⟨y,hy,rfl⟩)
    have eq : character _ eₙ y x = character _ eₙ x y := add_comm _ _
    rw [eq, graph_pair L w i y x hy hx, graphArray_part] at test
    rw [sum_eq_single_of_mem k (mem_univ _), Pi.single_eq_same] at test
    · exact test
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht]
      simp [ctrlForm, pair, Survival.dot]
  apply zero_on hx
  intro t ht
  obtain ⟨⟨k,j⟩,_,rfl⟩ := mem_image.mp ht
  exact congrFun (detected k) j

theorem payload_join : A C ⊔ B P = ⊤ := by
  apply join_forget
  intro x hx h
  apply zero_on hx
  intro t ht
  obtain ⟨k,_,rfl⟩ := mem_image.mp ht
  apply (join b).injective
  refine Eq.trans ?_ (map_zero (join b)).symm
  apply dot_ext
  intro z
  let c : Ctrl b := fun _ => (0,z)
  let y := ctrlArray (Pi.single k c)
  have hy := ctrlArray_on (Pi.single k c)
  have test := h (character _ eₙ y) ⟨y,hy,rfl⟩
  rw [payload_pair L w x y hx hy] at test
  have parts (t) : ctrlPart y t = (Pi.single k c : Fin n → Ctrl b) t := rfl
  simp_rw [parts] at test
  rw [sum_eq_single_of_mem k (mem_univ _), Pi.single_eq_same] at test
  · exact test.trans (by simp [Survival.dot])
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht]
    simp [Survival.dot]

theorem layout_span : (⨆ i, A (H i)) ⊔ A C ⊔ A P = ⊤ := by
  apply moves_cover _ eₙ
  rintro ⟨k,(j|u)⟩
  · rcases j with j|i
    · exact ⟨C, by simp [controlsSites], le_sup_right.trans le_sup_left⟩
    · refine ⟨H i, by simp [helperSites], ?_⟩
      exact (le_iSup (fun t => A (H t)) i).trans (le_sup_left.trans le_sup_left)
  · cases u
    exact ⟨P, by simp [payloadSites], le_sup_right⟩

end Noncomputability.Control
end

/- Noncomputability.FrameActionModel -/
section
/-! # Pauli coordinates in the chosen bases -/
noncomputable section
namespace Noncomputability.Control
open Sharing Survival Graph

variable {b n : ℕ}

abbrev PortLabel (b n : ℕ) := Mask.Label (Mask.portWidths (widths b) n)

def portPauli (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
    (v : PortLabel b n) : Matrix (PortWord b n) (PortWord b n) ℂ :=
  RealPauli.W (Mask.flatEquiv (widths b) (physical L w) n v)

/-- Tensor coordinates with the payload unchanged. -/
def Sends (a : Fin n → Fin 3 → Bool) (c : Fin n → Ctrl b) (h : Fin n → Help b)
    (t u : PortData b n) : Prop :=
  (∀ j k, (portAxis u j).1.1 k =
    (portAxis t j).1.1 k + if a j k then (c j k).1 else (c j k).2) ∧
  (∀ j, u.1.1 j = t.1.1 j + (fun k => (h j k).1)) ∧ u.1.2 = t.1.2

def exponent (a : Fin n → Fin 3 → Bool) (c : Fin n → Ctrl b) (h : Fin n → Help b)
    (t : PortData b n) : ZMod 2 :=
  (∑ j, ∑ k, dot (if a j k then (c j k).2 else (c j k).1) ((portAxis t j).1.1 k)) +
    ∑ j, ∑ k, dot (h j k).2 (t.1.1 j k)

end Noncomputability.Control
end
end

/- Noncomputability.ControlPinModel -/
section
/-! # Measuring all three controls in one fixed choice of bases -/
noncomputable section
namespace Noncomputability.Control
open Graph Survival

/-- The control outcome precedes the other first-side registers. -/
def controlFrame (b n : ℕ) (s : Fin 3 → Bool) :
    Matrix (Past (b+b) n × PortRest b n) (PortWord b n) ℂ :=
  (portFrame b (fun _ => s)).submatrix (Equiv.prodComm (PortRest b n) (Past (b+b) n)).symm id

/-- Binary pairing between a diagonal label and the three recorded words. -/
def phaseAt {b n : ℕ} (z : Fin n → Fin 3 → V b) (i : Past (b+b) n) : ZMod 2 :=
  ∑ j, ∑ k, dot (z j k) ((portAxis ((0 : PortRest b n),i) j).1.1 k)

end Noncomputability.Control
end
end

/- Noncomputability.FactorSitesModel -/
section
/-! # Full tensor coordinates for a specified set of sites -/
namespace Noncomputability.Control
open RealPauli Survival
open scoped Matrix Kronecker

/-- Under one change of coordinates, all supported Paulis act on the
first tensor factor, which has exactly the specified dimension. -/
def FactorSites {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1) (S : Finset Ω) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
    (_ : Fintype.card I = 2^Mask.width d S)
    (_ : Rows b 1 ≃ I × J) (M : Matrix (I × J) (Rows b 1) ℂ),
    Mᴴ * M = 1 ∧
    ∀ u, Mask.support d u ⊆ S →
      ∃ Y : Matrix I I ℂ, M * W (e u) * Mᴴ = Y ⊗ₖ (1 : Matrix J J ℂ)

end Noncomputability.Control
end

/- Noncomputability.PortBasis -/
section
/-! # Matrix entries of the physical Paulis in the port basis -/

namespace Noncomputability.Control
open Graph Sharing Survival RealPauli RandomPair Finset

variable {b n : ℕ}

theorem encodePorts_apply (x : PortData b n) :
    encodePorts b n x = Mask.flatRows (Graph.total b) n (fun j => flattenAxis b (portAxis x j)) :=
  rfl

private theorem flat_axes (y : Data b) :
    flat b y = (fun _ => flattenAxis b (axes b y).1, fun _ => flattenAxis b (axes b y).2) := rfl

set_option maxRecDepth 5000 in
/-- The shift is checked separately on each port. The phase exponent is
the sum of the control, helper and payload contributions over all ports. -/
theorem ports_pauli (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (v : Mask.Label (Mask.portWidths (widths b) n)) (x z : PortData b n) :
    let a (j : Fin n) := axes b (shear (signs L) kind w (pack b (fun i => v (j,i))))
    W (Mask.flatEquiv (widths b) (physical L w) n v) (encodePorts b n x) (encodePorts b n z) =
      if ∀ j, portAxis x j = portAxis z j + (a j).1
      then sign (∑ j, axisDot (a j).2 (portAxis z j)) else 0 := by
  intro a
  let u : Survival.Label (Graph.total b) n :=
    (fun j => flattenAxis b (a j).1, fun j => flattenAxis b (a j).2)
  have hu : Mask.portEquiv (widths b) (physical L w) n v = u := by
    change ((fun j => (physical L w (fun i => v (j,i))).1 0),
      (fun j => (physical L w (fun i => v (j,i))).2 0)) = u
    exact Eq.refl u
  let row (t : PortData b n) (j : Fin n) := flattenAxis b (portAxis t j)
  have shift : row x = row z + u.1 ↔ ∀ j, portAxis x j = portAxis z j + (a j).1 := by
    constructor
    · intro h j
      apply (flattenAxis b).injective
      rw [map_add]
      exact congrFun h j
    · intro h
      funext j
      change flattenAxis b (portAxis x j) =
        flattenAxis b (portAxis z j) + flattenAxis b (a j).1
      rw [h j, map_add]
  have phase : parity (u.2, row z) = ∑ j, axisDot (a j).2 (portAxis z j) :=
    sum_congr rfl fun j _ => flattenAxis_dot (a j).2 (portAxis z j)
  rw [encodePorts_apply, encodePorts_apply, Mask.flat_W, hu, W_apply]
  change (if row x = row z + u.1 then sign (parity (u.2, row z)) else 0) = _
  simp only [shift, phase]

end Noncomputability.Control
end

/- Noncomputability.FrameAction -/
section
/-!
# Physical Pauli action in a product basis of the controls

Work on a column of the concatenated physical matrix. Its unique
nonzero entry shifts the column index in each register. Intertwining
the control gates then gives a shift and phase on the measured rows.
The overall scalar is independent of the row and column.
-/
namespace Noncomputability.Control
open RealPauli Graph Survival RandomPair Finset
open scoped Matrix
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {b n : ℕ}

private def stepColumn (c : Fin n → Ctrl b) (h : Fin n → Help b) (z : PortData b n) :
    PortData b n :=
  (fields b n).symm (((fun j => z.1.1 j + (fun k => (h j k).1)), z.1.2),
    (fields b n z).2 + (fun k => (c k.1 k.2).1))

private theorem step_axis (c : Fin n → Ctrl b) (h : Fin n → Help b) (z : PortData b n)
    (j : Fin n) :
    portAxis (stepColumn c h z) j = portAxis z j + (axes b ((c j,0), h j)).1 := by
  have eq := (fields b n).apply_symm_apply
    (((fun j => z.1.1 j + (fun k => (h j k).1)), z.1.2),
      (fields b n z).2 + (fun k => (c k.1 k.2).1))
  refine Prod.ext (Prod.ext (funext fun k => congrArg (fun t => t.2 (j,k)) eq) rfl) ?_
  change z.1.2 j = z.1.2 j + ((join b).symm 0).1
  simp

private theorem axes_injective {x z : PortData b n} (h : ∀ j, portAxis x j = portAxis z j) :
    x = z := by
  apply (encodePorts b n).injective
  rw [encodePorts_apply, encodePorts_apply]
  simp_rw [h]

variable (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (v : PortLabel b n) (c : Fin n → Ctrl b) (h : Fin n → Help b)
    (lab : ∀ j, shear (signs L) kind w (pack b (fun k => v (j,k))) = ((c j,0),h j))
    (a : Fin n → Fin 3 → Bool)

include lab
set_option maxHeartbeats 700000 in
private theorem frame_column (t z : PortData b n) :
    (portFrame b a * portPauli L w v) t (encodePorts b n z) =
    portFrame b a t (encodePorts b n (stepColumn c h z)) *
      sign ((∑ j, ∑ k, dot (c j k).2 ((portAxis z j).1.1 k)) +
        ∑ j, ∑ k, dot (h j k).2 (z.1.1 j k)) := by
  rw [Matrix.mul_apply, ← (encodePorts b n).sum_comp,
    sum_eq_single_of_mem (stepColumn c h z) (mem_univ _)]
  · unfold portPauli
    rw [ports_pauli]
    simp only [lab]
    rw [if_pos (step_axis c h z)]
    have eq (j : Fin n) : axisDot (axes b ((c j,0),h j)).2 (portAxis z j) =
        (∑ k, dot (c j k).2 ((portAxis z j).1.1 k)) +
          ∑ k, dot (h j k).2 (z.1.1 j k) := by
      change _ + dot ((join b).symm 0).2 (z.1.2 j) = _
      simp [dot]
      rfl
    simp_rw [eq, sum_add_distrib]
  · intro u _ hu
    unfold portPauli
    rw [ports_pauli]
    simp only [lab]
    rw [if_neg (fun h' => hu (axes_injective fun j => (h' j).trans (step_axis c h z j).symm)),
      mul_zero]


private def rawShift (h : Fin n → Help b) : PortRest b n :=
  (fun j k => (h j k).1, 0)

private def helperPhase (h : Fin n → Help b) (z : PortRest b n) : ZMod 2 :=
  ∑ j, ∑ k, dot (h j k).2 (z.1 j k)

private def axisPhase (c : Fin n → Ctrl b) (a : Fin n → Fin 3 → Bool) : ZMod 2 :=
  ∑ j, ∑ k, if a j k then dot (c j k).2 (c j k).1 else 0

set_option maxHeartbeats 1400000 in
theorem frame_action :
    ∃ α : ℂ, ∀ t u : PortData b n, Sends a c h t u →
      ∀ y, (portFrame b a * portPauli L w v) t y =
        α * sign (exponent a c h t) * portFrame b a u y := by
  refine ⟨sign (axisPhase c a + helperPhase h (rawShift h)),?_⟩
  intro t u send y
  obtain ⟨z,rfl⟩ := (encodePorts b n).surjective y
  rw [frame_column L w v c h lab a]
  have us : u.1 = t.1 + rawShift h :=
    Prod.ext (funext send.2.1) (by simpa [rawShift] using send.2.2)
  have step : (stepColumn c h z).1 = z.1 + rawShift h :=
    Prod.ext rfl (by simp [rawShift,stepColumn,fields])
  have twice : rawShift h + rawShift h = 0 := by
    refine Prod.ext ?_ (by simp [rawShift])
    funext j k l
    exact (by decide : ∀ a : ZMod 2, a+a=0) _
  have keep : t.1 = (stepColumn c h z).1 ↔ u.1 = z.1 := by
    rw [step, us]
    constructor
    · intro eq
      rw [eq, add_assoc, twice, add_zero]
    · intro eq
      rw [← eq, add_assoc, twice, add_zero]
  simp only [portFrame, Equiv.symm_apply_apply, keep]
  split
  · rename_i hz
    let p : CtrlArray b n := fun k => (c k.1 k.2).1
    let q : CtrlArray b n := fun k => (c k.1 k.2).2
    let A (k : Fin n × Fin 3) := a k.1 k.2
    have hs : (fields b n (stepColumn c h z)).2 = (fields b n z).2 + p := by
      rw [stepColumn, Equiv.apply_symm_apply]
    have hu : (fields b n u).2 =
        (fields b n t).2 + (fun k => if A k then p k else q k) := by
      funext k
      exact send.1 k.1 k.2
    have phase : helperPhase h z.1 = helperPhase h t.1 + helperPhase h (rawShift h) := by
      rw [← hz, us]
      simp only [helperPhase, Prod.fst_add, Pi.add_apply, dot_add, sum_add_distrib]
    have act := array_intertwine A p q (fields b n t).2 (fields b n z).2
    rw [← hu, Fintype.sum_prod_type, Fintype.sum_prod_type] at act
    simp only [sum_add_distrib] at act
    rw [hs, sign_add, ← mul_assoc]
    change (gateArray (b+b) A (fields b n t).2 ((fields b n z).2 + p) *
      sign (∑ j, ∑ k, dot (q (j,k)) ((fields b n z).2 (j,k)))) * sign (helperPhase h z.1) = _
    rw [act,phase,exponent]
    simp only [A,p,q,axisPhase,helperPhase,fields,sign_add]
    ac_rfl
  · simp

end Noncomputability.Control
end

/- Noncomputability.RowOperator -/
section
/-! # Operators that move one row coordinate

Orthonormal rows give a matrix element immediately after a weighted
row shift. If the shift and its coefficient depend only on the first
coordinate, the second coordinate contributes an identity matrix.
-/

namespace Noncomputability.Control
open scoped Matrix Kronecker

variable {T A I J : Type}

theorem reorder_isometry [_fT : Fintype T] [_fA : Fintype A] [_fI : Fintype I] [_fJ : Fintype J] [_dA : DecidableEq A]
    (M : Matrix T A ℂ) (hM : Mᴴ * M = 1) (s : T ≃ I × J) :
    (M.submatrix s.symm id)ᴴ * M.submatrix s.symm id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hM]

theorem row_operator_eq [_fT : Fintype T] [_fA : Fintype A] [_fI : Fintype I] [_fJ : Fintype J]
    [_dT : DecidableEq T] [_dI : DecidableEq I] [_dJ : DecidableEq J]
    (M : Matrix T A ℂ) (hM : M * Mᴴ = 1) (s : T ≃ I × J) (W : Matrix A A ℂ)
    (move : I → I) (c : I → ℂ)
    (h : ∀ t u, (M * W) t u = c (s t).1 * M (s.symm (move (s t).1, (s t).2)) u) :
    let F := M.submatrix s.symm id
    F * W * Fᴴ =
      Matrix.of (fun i k => if move i = k then c i else 0) ⊗ₖ (1 : Matrix J J ℂ) := by
  dsimp only
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  change ((M * W) * Mᴴ) (s.symm (i,j)) (s.symm (k,l)) = _
  have step (u : A) :
      (M * W) (s.symm (i,j)) u = c i * M (s.symm (move i, j)) u := by
    simpa only [Equiv.apply_symm_apply] using h (s.symm (i,j)) u
  rw [Matrix.mul_apply]
  simp only [step, mul_assoc, ← Finset.mul_sum]
  rw [← Matrix.mul_apply, hM]
  simp only [Matrix.one_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
    s.symm.injective.eq_iff, Prod.mk.injEq]
  by_cases hi : move i = k <;> by_cases hj : j = l <;> simp [hi,hj]

theorem row_operator [_fT : Fintype T] [_fA : Fintype A] [_fI : Fintype I] [_fJ : Fintype J]
    [_dT : DecidableEq T] [_dI : DecidableEq I] [_dJ : DecidableEq J]
    (M : Matrix T A ℂ) (hM : M * Mᴴ = 1) (s : T ≃ I × J) (W : Matrix A A ℂ)
    (move : I → I) (c : I → ℂ)
    (h : ∀ t u, (M * W) t u = c (s t).1 * M (s.symm (move (s t).1, (s t).2)) u) :
    let F := M.submatrix s.symm id
    ∃ Y : Matrix I I ℂ, F * W * Fᴴ = Y ⊗ₖ (1 : Matrix J J ℂ) :=
  ⟨_, row_operator_eq M hM s W move c h⟩

end Noncomputability.Control
end

/- Noncomputability.PortFrame -/
section
/-! # Unitarity of the physical control readout and normalization of its input -/

namespace Noncomputability.Control
open Graph Sharing Survival Finset
open scoped Matrix Kronecker

set_option synthInstance.maxSize 8192

variable {b n : ℕ}

private theorem frame_matrix (b : ℕ) (a : Fin n → Fin 3 → Bool) :
    portFrame b a =
      ((1 : Matrix (PortRest b n) (PortRest b n) ℂ) ⊗ₖ
        gateArray (b+b) (fun i : Fin n × Fin 3 => a i.1 i.2)).submatrix
          (fields b n) ((encodePorts b n).symm.trans (fields b n)) := by
  ext t y : 1
  simp [portFrame, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, fields]

theorem frame_columns (a : Fin n → Fin 3 → Bool) :
    (portFrame b a)ᴴ * portFrame b a = 1 := by
  rw [frame_matrix, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, array_unitary, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem frame_rows (a : Fin n → Fin 3 → Bool) :
    portFrame b a * (portFrame b a)ᴴ = 1 := by
  have rows := mul_eq_one_comm.mp (array_unitary (b+b) (fun i : Fin n × Fin 3 => a i.1 i.2))
  rw [frame_matrix, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, rows, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem total_norm {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (P : Matrix A B ℂ) (hp : Pᴴ * P = 1) (x : B → ℂ) :
    ∑ t, Complex.normSq (∑ y, P t y * x y) = ∑ y, Complex.normSq (x y) := by
  let X : Matrix B Unit ℂ := fun y _ => x y
  have gram {D : Type} [Fintype D] (M : Matrix D Unit ℂ) :
      (M * Mᴴ).trace = ((∑ i, Complex.normSq (M i ()) : ℝ) : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj]
  have h : ((P * X) * (P * X)ᴴ).trace = (X * Xᴴ).trace := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P,
      Matrix.trace_mul_cycle, hp, Matrix.one_mul]
  rw [gram, gram] at h
  exact Complex.ofReal_injective h

/-- The port frame acts on only the first register. The second one may
be arbitrarily entangled with it. -/
theorem portInput_unit (x z : Fin n → Bool) (v : Mask.PairRows (Graph.total b*n) 1 → ℂ)
    (hv : ∑ y, Complex.normSq (v y) = 1) :
    ∑ f, ∑ t, Complex.normSq (portInput x z v f t) = 1 := by
  have slice_norm (w : Word (Graph.total b*n)) :
      (∑ u : PortRest b n, ∑ t, Complex.normSq (portInput x z v (w,u) t)) =
        ∑ y, Complex.normSq (v (y, (rowWord _).symm w)) := by
    have h := total_norm (portFrame b (settings x z (fun _ => true))) (frame_columns _)
      (fun y => v (y, (rowWord _).symm w))
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [Fintype.sum_prod_type]
  simp only [slice_norm]
  rw [sum_comm]
  rw [Fintype.sum_prod_type] at hv
  refine Eq.trans (sum_congr rfl fun y _ => ?_) hv
  exact (rowWord (Graph.total b*n)).symm.sum_comp (fun t => Complex.normSq (v (y,t)))

end Noncomputability.Control
end

/- Noncomputability.PortInput -/
section
/-!
# Reading Y after the fixed X and Z basis changes

The computational Y gate in the initial frame is a Kronecker delta on
the entire Y array. Contracting it with the requested Y gates changes
only that coordinate of the frame.
-/

namespace Noncomputability.Control
open Sharing Survival Graph Finset

variable {b n : ℕ}

private theorem gate_identity {r : ℕ} (i j : BlockWord r n) :
    gateArray r (fun _ => true) i j = if i = j then 1 else 0 := by
  simp only [gateArray, basisGate, if_true, Matrix.one_apply, Fintype.prod_boole]
  by_cases h : i = j
  · rw [if_pos (congrFun h), if_pos h]
  · rw [if_neg (fun e => h (funext e)), if_neg h]

private theorem frame_factor (x z a : Fin n → Bool) (t : PortData b n) (y : PortWord b n) :
    portFrame b (settings x z a) t y =
      let k := (encodePorts b n).symm y
      if t.1 = k.1 then
        gateArray (b+b) x (arrayRead readX t.2) (arrayRead readX k.2) *
        gateArray (b+b) a (arrayRead readY t.2) (arrayRead readY k.2) *
        gateArray (b+b) z (arrayRead readZ t.2) (arrayRead readZ k.2)
      else 0 := by
  simp only [portFrame, gateArray, Fintype.prod_prod_type, Fin.prod_univ_three,
    prod_mul_distrib]
  rfl

private theorem frame_insert (x z a : Fin n → Bool) (t : PortData b n)
    (i : BlockWord (b+b) n) (y : PortWord b n) :
    (∏ j, basisGate (b+b) (a j) (t.2 j).2.2 (i j)) *
        portFrame b (settings x z (fun _ => true))
          (t.1, fun j => ((t.2 j).1,(t.2 j).2.1,i j)) y =
      if i = arrayRead readY ((encodePorts b n).symm y).2 then
        portFrame b (settings x z a) t y else 0 := by
  let k := (encodePorts b n).symm y
  let X := gateArray (b+b) x (arrayRead readX t.2) (arrayRead readX k.2)
  let Z := gateArray (b+b) z (arrayRead readZ t.2) (arrayRead readZ k.2)
  let Y := gateArray (b+b) a (arrayRead readY t.2)
  let u := arrayRead readY k.2
  rw [frame_factor, frame_factor]
  change Y i * (if t.1 = k.1 then X * gateArray (b+b) (fun _ => true) i u * Z else 0) =
    if i = u then (if t.1 = k.1 then X * Y u * Z else 0) else 0
  rw [gate_identity]
  by_cases he : t.1 = k.1 <;> by_cases hi : i = u <;> simp [he, hi]
  ring

/-- The vector with its X and Z gates already applied gives the same
amplitudes as the physical frame with all three settings chosen at once. -/
theorem portInput_link (x z : Fin n → Bool) (v : Mask.PairRows (Graph.total b*n) 1 → ℂ)
    (a : Fin n → Bool) (t : PortData b n) (u : Word (Graph.total b*n)) :
    rotated (portInput x z v) a u t =
      ∑ y, portFrame b (settings x z a) t y * v (y,(rowWord _).symm u) := by
  simp only [rotated, amplitude, portInput, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [frame_insert x z a t, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

end Noncomputability.Control
end

/- Noncomputability.FrameBasis -/
section
/-!
# From the local action of all supported shifts and signs to a basis cut

The change of basis does not depend on the label. A supported Pauli
must shift the retained row and can multiply it by a scalar depending
on that row alone. This proves the full operator identity by unitarity.
-/
namespace Noncomputability.Control
open Graph Sharing RandomPair RealPauli
open scoped Matrix

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {b n : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (x z a : Fin n → Bool) (v : Mask.PairRows (Graph.total b*n) 1 → ℂ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : PortData b n ≃ I × J)

theorem frame_basis (S : Finset (Fin n × Site))
    (size : Fintype.card I = 2^Mask.width (Mask.portWidths (widths b) n) S)
    (acts : ∀ l : PortLabel b n, Mask.support (Mask.portWidths (widths b) n) l ⊆ S →
      ∃ (c : Fin n → Ctrl b) (h : Fin n → Help b),
      (∀ j, shear (signs L) kind w (pack b (fun k => l (j,k))) = ((c j,0),h j)) ∧
      ∃ (move : I → I) (phase : I → ZMod 2), ∀ t : PortData b n,
        Sends (settings x z a) c h t (s.symm (move (s t).1, (s t).2)) ∧
        exponent (settings x z a) c h t = phase (s t).1) :
    BasisCut (Mask.portWidths (widths b) n) (Mask.flatEquiv (widths b) (physical L w) n)
      v (rotated (portInput x z v) a) s := by
  let M := portFrame b (settings x z a)
  refine ⟨S,size,(encodePorts b n).symm.trans s, M.submatrix s.symm id,
    reorder_isometry M (frame_columns _) s, ?_, fun y u => portInput_link x z v a (s.symm y) u⟩
  intro l inside
  obtain ⟨c,h,lab,move,phase,rule⟩ := acts l inside
  obtain ⟨α,action⟩ := frame_action L w l c h lab (settings x z a)
  refine row_operator M (frame_rows _) s (portPauli L w l) move
    (fun i => α * sign (phase i)) ?_
  intro t u
  have hit := action t _ (rule t).1 u
  rw [(rule t).2] at hit
  exact hit

end Noncomputability.Control
end

/- Noncomputability.ControlMoves -/
section
/-! # Control Paulis in the measured cut coordinates

A shift acts on the three control arrays in physical order X, Y, Z.
In the cut coordinates these are stored as X, Z, Y. For a supported
Pauli, the shift fixes the complement and the phase is determined by
the selected arrays alone.
-/

noncomputable section
namespace Noncomputability.Control
open Sharing Survival Graph Finset

variable {b n : ℕ} (a : Fin n → Fin 3 → Bool) (c : Fin n → Ctrl b)

private def delta (k : Fin 3) : BlockWord (b+b) n :=
  fun j => if a j k then (c j k).1 else (c j k).2

private theorem delta_zero (k : Fin 3) (h : ∀ j, c j k = 0) : delta a c k = 0 := by
  funext j
  simp [delta, h]

private def translate (t : PortData b n) : PortData b n :=
  (t.1, (xyzSplit (b+b) n).symm
    (arrayRead readX t.2 + delta a c 0, arrayRead readZ t.2 + delta a c 2,
      arrayRead readY t.2 + delta a c 1))

private theorem translated (t : PortData b n) :
    xyzSplit (b+b) n (translate a c t).2 =
      (arrayRead readX t.2 + delta a c 0, arrayRead readZ t.2 + delta a c 2,
        arrayRead readY t.2 + delta a c 1) :=
  (xyzSplit (b+b) n).apply_symm_apply _

private theorem sends_translate (t : PortData b n) : Sends a c 0 t (translate a c t) := by
  have h := translated a c t
  change (arrayRead readX (translate a c t).2, arrayRead readZ (translate a c t).2,
    arrayRead readY (translate a c t).2) = _ at h
  obtain ⟨hx,hzy⟩ := Prod.mk.inj h
  obtain ⟨hz,hy⟩ := Prod.mk.inj hzy
  refine ⟨?_,?_,rfl⟩
  · intro j k
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k with rfl | rfl | rfl
    · exact congrFun hx j
    · exact congrFun hy j
    · exact congrFun hz j
  · intro j
    change t.1.1 j = t.1.1 j + 0
    rw [add_zero]

private theorem phase_eq (t u : PortData b n)
    (same : ∀ j k, c j k ≠ 0 → (portAxis t j).1.1 k = (portAxis u j).1.1 k) :
    exponent a c 0 t = exponent a c 0 u := by
  have zero (x : V b) : dot 0 x = 0 := by simp [dot]
  simp only [exponent, Pi.zero_apply, Prod.snd_zero, zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hk : c j k = 0
  · simp [hk, zero]
  · rw [same j k hk]

/-- Evaluate the phase on a representative with the given first register
and zero complement. Only active coordinates can contribute. -/
private theorem on_cut {I J : Type} [Zero J] (s : PortData b n ≃ I × J) (m : I → I)
    (update : ∀ t, s (translate a c t) = (m (s t).1, (s t).2))
    (same : ∀ t u, (s t).1 = (s u).1 →
      ∀ j k, c j k ≠ 0 → (portAxis t j).1.1 k = (portAxis u j).1.1 k) :
    ∃ (move : I → I) (phase : I → ZMod 2), ∀ t : PortData b n,
      Sends a c 0 t (s.symm (move (s t).1, (s t).2)) ∧ exponent a c 0 t = phase (s t).1 := by
  refine ⟨m,fun x => exponent a c 0 (s.symm (x,0)),fun t => ⟨?_,?_⟩⟩
  · rw [← update, Equiv.symm_apply_apply]
    exact sends_translate a c t
  · apply phase_eq
    apply same
    rw [Equiv.apply_symm_apply]

theorem first_move (outside : ∀ j k, k ∉ ({0} : Finset (Fin 3)) → c j k = 0) :
    let s := firstCut (PortRest b n) (xyzSplit (b+b) n)
    ∃ (move : BlockWord (b+b) n → BlockWord (b+b) n)
      (phase : BlockWord (b+b) n → ZMod 2), ∀ t : PortData b n,
      Sends a c 0 t (s.symm (move (s t).1, (s t).2)) ∧ exponent a c 0 t = phase (s t).1 := by
  refine on_cut a c (firstCut (PortRest b n) (xyzSplit (b+b) n)) (· + delta a c 0) ?_ ?_
  · intro t
    have hy := delta_zero a c 1 (fun j => outside j 1 (by decide))
    have hz := delta_zero a c 2 (fun j => outside j 2 (by decide))
    simp only [firstCut, Equiv.coe_fn_mk, translated, hy, hz, add_zero]
    rfl
  · intro t u hs j k hk
    have h : k = 0 := by
      by_contra ne
      exact hk (outside j k (by simpa using ne))
    subst k
    exact congrFun hs j

theorem pair_move (outside : ∀ j k, k ∉ ({0,2} : Finset (Fin 3)) → c j k = 0) :
    let s := pairCut (PortRest b n) (xyzSplit (b+b) n)
    ∃ (move : BlockWord (b+b) n × BlockWord (b+b) n → BlockWord (b+b) n × BlockWord (b+b) n)
      (phase : BlockWord (b+b) n × BlockWord (b+b) n → ZMod 2), ∀ t : PortData b n,
      Sends a c 0 t (s.symm (move (s t).1, (s t).2)) ∧ exponent a c 0 t = phase (s t).1 := by
  refine on_cut a c (pairCut (PortRest b n) (xyzSplit (b+b) n))
    (fun x => (x.1 + delta a c 0, x.2 + delta a c 2)) ?_ ?_
  · intro t
    have hy := delta_zero a c 1 (fun j => outside j 1 (by decide))
    simp only [pairCut, Equiv.coe_fn_mk, translated, hy, add_zero]
    rfl
  · intro t u hs j k hk
    have h : k ∈ ({0,2} : Finset (Fin 3)) := by
      by_contra ne
      exact hk (outside j k ne)
    rcases mem_insert.mp h with rfl | h
    · exact congrFun (congrArg Prod.fst hs) j
    · have := mem_singleton.mp h
      subst k
      exact congrFun (congrArg Prod.snd hs) j

theorem all_move :
    let s := Equiv.prodComm (PortRest b n) (Past (b+b) n)
    ∃ (move : Past (b+b) n → Past (b+b) n)
      (phase : Past (b+b) n → ZMod 2), ∀ t : PortData b n,
      Sends a c 0 t (s.symm (move (s t).1, (s t).2)) ∧ exponent a c 0 t = phase (s t).1 := by
  refine on_cut a c (Equiv.prodComm (PortRest b n) (Past (b+b) n))
    (fun x => (translate a c (0,x)).2) (fun _ => rfl) ?_
  intro t u hs j k _
  change t.2 = u.2 at hs
  simp only [portAxis, hs]

end Noncomputability.Control
end
end

/- Noncomputability.RouteShiftModel -/
section
/-! # Shifting the control that is absent from a graph sum -/

noncomputable section
namespace Noncomputability.Control
open Sharing Graph

variable {r n : ℕ}

/-- Apply p to the unused control Y, X or Z. Because the first stored
coordinate is W = X + Z, it changes precisely when X or Z changes. -/
def moveUnused (s : Route) (p : BlockWord r n) (t : Past r n) : Past r n :=
  match s with
  | .inl a =>
    if a = 0 then fun j => (readW (t j), readX (t j), readY (t j) + p j)
    else fun j => (readW (t j) + p j, readX (t j) + p j, readY (t j))
  | .inr _ => fun j => (readW (t j) + p j, readX (t j), readY (t j))

end Noncomputability.Control
end
end

/- Noncomputability.HelperShiftModel -/
section
/-! # Physical shift on the chosen helper at each port -/

noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair

variable {r n : ℕ} {P : Type}

/-- A shift p on the graph acts on the selected helper by its local
image under w. The other helpers and the remaining registers stay fixed. -/
def moveHelper (w : Fin 56 → Change (Word r)) (i : Fin n → Fin 56)
    (p : BlockWord r n) (z : Extra r n P) : Extra r n P :=
  ((fun j => z.1 j + Pi.single (i j) (w (i j) (p j))), z.2)

end Noncomputability.Control
end
end

/- Noncomputability.RouteLaws -/
section
/-! # The physical sum and unused-control coordinates of each route -/

namespace Noncomputability.Control
open Sharing RandomPair Graph

variable {r n : ℕ}

theorem xyzSplit_apply (t : Past r n) :
    xyzSplit r n t = (arrayRead readX t, arrayRead readZ t, arrayRead readY t) := rfl

theorem routeSplit_zero (L : Fin 5 → Change (Word r)) (t : Past r n) :
    routeSplit L (.inl 0) t = (arrayRead readW t, arrayRead readY t, arrayRead readX t) := rfl

theorem routeSplit_one (L : Fin 5 → Change (Word r)) (t : Past r n) :
    routeSplit L (.inl 1) t =
      (arrayRead (fun z => readY z + readZ z) t, arrayRead readX t, arrayRead readZ t) := rfl

theorem routeSplit_linear (L : Fin 5 → Change (Word r)) (k : Fin 5) (t : Past r n) :
    routeSplit L (.inr k) t =
      (arrayRead (readSum (L k)) t, arrayRead readZ t, arrayRead readY t) := rfl

/-- At every port the first two arrays are exactly the two outputs of
the physical graph, whose control coordinates are ordered X, Y, Z. -/
theorem routeSplit_outputs {b : ℕ} (L : Fin 5 → Change (V b)) (s : Route)
    (t : Past (b+b) n) (i : Fin n) :
    ((routeSplit L s t).1 i, (routeSplit L s t).2.1 i) =
      Graph.outputs L s ![readX (t i), readY (t i), readZ (t i)] := by
  rcases s with a | k
  · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl
    · change (readW (t i), readY (t i)) = (readX (t i) + readZ (t i), readY (t i))
      simp [readW, readX, readZ]
    · rfl
  · rfl

end Noncomputability.Control
end

/- Noncomputability.RouteShift -/
section
/-! # Action of a shift on the unused control -/

namespace Noncomputability.Control
open Sharing RandomPair Graph

variable {r n : ℕ}

/-- Neither the observed sum nor the remaining coordinate changes. -/
theorem routeSplit_move (L : Fin 5 → Change (Word r)) (s : Route) (p : BlockWord r n)
    (t : Past r n) :
    routeSplit L s (moveUnused s p t) =
      ((routeSplit L s t).1, (routeSplit L s t).2.1 + p, (routeSplit L s t).2.2) := by
  rcases s with a | k
  · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl
    · rfl
    · rw [routeSplit_one, routeSplit_one]
      have hz : arrayRead readZ (moveUnused (.inl 1) p t) = arrayRead readZ t := by
        funext j
        change (t j).1 + p j - ((t j).2.1 + p j) = (t j).1 - (t j).2.1
        abel
      refine Prod.ext ?_ (Prod.ext rfl hz)
      funext j
      exact congrArg (readY (t j) + ·) (congrFun hz j)
  · rw [routeSplit_linear, routeSplit_linear]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    change (t j).1 + p j - (t j).2.1 = (t j).1 - (t j).2.1 + p j
    abel

/-- In physical control order, the only shift is at the unused coordinate. -/
theorem moveUnused_xyz (s : Route) (p : BlockWord r n) (t : Past r n) (j : Fin n) :
    ![readX (moveUnused s p t j), readY (moveUnused s p t j), readZ (moveUnused s p t j)] =
      ![readX (t j), readY (t j), readZ (t j)] + Pi.single (unused s) (p j) := by
  funext k
  rcases s with a | l
  · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
      fin_cases k <;> simp [moveUnused, unused, readX, readY, readZ, readW]
  · fin_cases k <;> simp [moveUnused, unused, readX, readY, readZ, readW]
    abel

end Noncomputability.Control
end

/- Noncomputability.HelperShift -/
section
/-! # The graph shift in the measured tensor coordinates

The selected helper receives the transformed shift. Its contribution to
the corrected unused control is exactly the original shift, canceling
the direct control contribution in characteristic two.
-/

namespace Noncomputability.Control
open Sharing RandomPair Graph

variable {r n : ℕ} {P : Type}

theorem pick_moveHelper (w : Fin 56 → Change (Word r)) (i : Fin n → Fin 56)
    (p : BlockWord r n) (z : Extra r n P) :
    pick r P i (moveHelper w i p z) =
      ((pick r P i z).1 + (fun j => w (i j) (p j)), (pick r P i z).2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext j
    change (z.1 j + (Pi.single (i j) (w (i j) (p j)) : Fin 56 → Word r)) (i j) =
      z.1 j (i j) + w (i j) (p j)
    rw [Pi.add_apply, Pi.single_eq_same]
  · funext j k
    change (z.1 j + (Pi.single (i j) (w (i j) (p j)) : Fin 56 → Word r)) k.val = z.1 j k.val
    rw [Pi.add_apply, Pi.single_eq_of_ne k.property, add_zero]

theorem corrMap_move (w : Fin 56 → Change (Word r)) (i : Fin n → Fin 56)
    (p x : BlockWord r n) :
    corrMap w i (x + (fun j => w (i j) (p j))) = corrMap w i x + p := by
  funext j
  change (w (i j)).symm (x j + w (i j) (p j)) = (w (i j)).symm (x j) + p j
  rw [map_add, LinearEquiv.symm_apply_apply]

private theorem cancel_shift (x y p : BlockWord r n) : (x+p) + (y+p) = x+y := by
  have twice : p + p = 0 := by
    funext j k
    exact (by decide : ∀ t : ZMod 2, t + t = 0) (p j k)
  rw [add_add_add_comm, twice, add_zero]

/-- The simultaneous physical translation acts on the graph factor
alone, leaving every coordinate of the complementary factor unchanged. -/
theorem graphCut_shift (L : Fin 5 → Change (Word r)) (w : Fin 56 → Change (Word r))
    (i : Fin n → Fin 56) (s : Route) (p : BlockWord r n) (z : Extra r n P) (t : Past r n) :
    graphCut (pick r P i) (routeSplit L s) (corrMap w i) (moveHelper w i p z, moveUnused s p t) =
      let y := graphCut (pick r P i) (routeSplit L s) (corrMap w i) (z,t)
      (y.1 + (fun j => w (i j) (p j)), y.2) := by
  simp only [graphCut, Equiv.coe_fn_mk, pick_moveHelper, routeSplit_move, corrMap_move,
    cancel_shift]
  rw [add_right_comm]

end Noncomputability.Control
end

/- Noncomputability.HelperSign -/
section
/-! # Cancellation of the conjugate helper sign

The unused control contributes the exponent t·p to the commutator.
The phase correction on the physical helper pairs with its transformed
shift to give p·t. The two exponents cancel over the binary field.
-/

namespace Noncomputability.Graph
open Survival RandomPair Finset

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

theorem outputs_unused (r : Route) (p : V b) :
    outputs L r (Pi.single (unused r) p) = (0,p) := by
  rcases r with a | k
  · by_cases h : a = 0 <;> simp [unused, outputs, h, Pi.single_apply]
  · simp [unused, outputs]

private theorem shear_helper (G : Help b →+ Ctrl b) (x : Help b) :
    shear G kind w ((0,0),x) = ((G x,0), helperChange w x) := by
  have h : shear G kind w ((0,0),x) =
      (((0 : Ctrl b) + G x + controlShift (0 : V b), (0 : V b)),
        helperChange w x + helperShift kind w 0) := rfl
  simpa only [zero_add, map_zero, add_zero] using h

theorem graphWord_eq (i : Fin 56) (a : V b × V b) :
    graphWord L w i a = ((helperLabel L i a, 0), Pi.single i (w i a.1, a.2)) := by
  have h : helperChange w (Pi.single i a) = Pi.single i (w i a.1, a.2) := by
    funext j
    change (w j ((Pi.single i a : Help b) j).1, ((Pi.single i a : Help b) j).2) = _
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [graphWord, shear_helper, signs_single, h]

theorem corrected_helper_form (i : Fin 56) (a : V b × V b) (p : V b) :
    helpForm (Pi.single i (w i a.1, a.2)) (Pi.single i (0, inverseTranspose (w i) p)) =
      dot p a.1 := by
  rw [helpForm, sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same, Pi.single_eq_same]
  · change dot a.2 0 + dot (inverseTranspose (w i) p) (w i a.1) = _
    rw [inverseTranspose_dot]
    simp [dot]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj, pair, dot]

/-- The corrected opposite-basis observation commutes with the entire graph block. -/
theorem corrected_commutes (i : Fin 56) (a : V b × V b) (p : V b) :
    genForm (swap b) (graphWord L w i a) (corrected w i p) = 0 := by
  rw [graphWord_eq, corrected, genForm]
  dsimp only
  rw [← signs_single, signs_pair, outputs_unused, corrected_helper_form]
  have hz (x : V b) : dot x 0 = 0 := by simp [dot]
  simp only [hz, add_zero, zero_add]
  rw [dot_symm p a.1]
  exact (by decide : ∀ x : ZMod 2, x + x = 0) _

end Noncomputability.Graph
end

/- Noncomputability.HelperBasis -/
section
/-!
# Choosing the helper for a target measurement

Reverse the defining basis on exactly the unused control. Then the
graph phase gives the helper outcome plus the requested sum, while
both the sum and the corrected unused outcome commute with the graph.
-/
namespace Noncomputability.Graph
open RandomPair Survival Finset

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

private theorem coeff_unused (r : Route) (p : V b) : coefficients L r (0,p) (unused r) = 0 := by
  rcases r with r|k
  · by_cases h : r = 0 <;> simp [coefficients, unused, h]
  · simp [coefficients, unused]

private theorem control_commutes (i : Fin 56) (a : V b × V b) (p : V b) :
    genForm (swap b) (graphWord L w i a) ((helperLabel L i (0,p), 0), 0) = 0 := by
  have h := signs_commute L i a (0,p)
  rw [signs_single, signs_single] at h
  rw [graphWord_eq]
  simp [genForm,h,helpForm,pair,dot]

theorem helper_basis (basis : Fin 3 → Bool) (r : Route) :
    ∃ i : Fin 56, (helperIndex i).2 = r ∧
      (∀ j, (helperIndex i).1 j = if j = unused r then !(basis j) else basis j) ∧
      (∀ p : V b, graphWord L w i (0,p) =
        ((readControl basis (coefficients L r (0,p)), 0), Pi.single i (0,p))) ∧
      (∀ p : V b, corrected w i p =
        ((readControl basis (Pi.single (unused r) p), 0), Pi.single i (0, inverseTranspose (w i) p))) ∧
      ∀ (a : V b × V b) (p : V b),
        genForm (swap b) (graphWord L w i a)
          ((readControl basis (coefficients L r (0,p)),0),0) = 0 ∧
        genForm (swap b) (graphWord L w i a) (corrected w i p) = 0 := by
  let base (j) := if j = unused r then !(basis j) else basis j
  let i := helperIndex.symm (base,r)
  have hi : helperIndex i = (base,r) := helperIndex.apply_symm_apply _
  have phase (p : V b) : helperLabel L i (0,p) = readControl basis (coefficients L r (0,p)) := by
    funext j
    by_cases hj : j = unused r
    · subst j
      cases hb : basis (unused r) <;> simp [helperLabel, hi, readControl, base, coeff_unused, hb]
    · simp [helperLabel, hi, readControl, base, hj]
  refine ⟨i, by rw [hi], fun j => by rw [hi], ?_, ?_, ?_⟩
  · intro p
    rw [graphWord_eq, phase, map_zero]
  · intro p
    have probe_eq : probe (helperIndex i).1 (Pi.single (unused (helperIndex i).2) p) =
        readControl basis (Pi.single (unused r) p) := by
      rw [hi]
      funext j
      by_cases hj : j = unused r
      · subst j
        cases hb : basis (unused r) <;> simp [probe, readControl, base, hb]
      · simp [probe, readControl, base, hj, Pi.single_eq_of_ne]
    rw [corrected, probe_eq]
  · intro a p
    rw [← phase]
    exact ⟨control_commutes L w i a p, corrected_commutes L w i a p⟩

end Noncomputability.Graph
end

/- Noncomputability.Selected -/
section
/-!
# Coordinates and Pauli labels of the selected graph cut

The helper can vary with the port. Its index is determined by the route
and the three local basis bits. These same indices work for the reversible
readout coordinates and for the physical graph labels.
-/

namespace Noncomputability.Control
open Sharing RandomPair Graph

variable {b n : ℕ} {P : Type}

theorem selected_index (basis : Fin n → Fin 3 → Bool) (s : Route) (j : Fin n) :
    helperIndex (selected basis s j) =
      ((fun k => if k = unused s then !(basis j k) else basis j k), s) :=
  helperIndex.apply_symm_apply _

/-- Each component of the cut has the prescribed local readout. -/
theorem selected_cut (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (basis : Fin n → Fin 3 → Bool) (s : Route)
    (z : Extra (b+b) n P × Past (b+b) n) (j : Fin n) :
    let i := selected basis s j
    let y := graphCut (pick (b+b) P (selected basis s)) (routeSplit L s)
      (corrMap w (selected basis s)) z
    let uv := outputs L s ![readX (z.2 j), readY (z.2 j), readZ (z.2 j)]
    y.1 j = z.1.1 j i + uv.1 ∧ y.2.1 j = uv.1 ∧
      y.2.2.1 j = uv.2 + (w i).symm (z.1.1 j i) := by
  dsimp only
  rw [← routeSplit_outputs L s z.2 j]
  exact ⟨rfl, rfl, rfl⟩

/-- The graph phase and corrected unused phase refer to that same helper.
The two complementary labels commute with its entire graph block. -/
theorem selected_basis (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (basis : Fin n → Fin 3 → Bool) (s : Route) (j : Fin n) :
    let i := selected basis s j
    (∀ p : V b, graphWord L w i (0,p) =
      ((readControl (basis j) (coefficients L s (0,p)), 0), Pi.single i (0,p))) ∧
    (∀ p : V b, corrected w i p =
      ((readControl (basis j) (Pi.single (unused s) p), 0),
        Pi.single i (0, inverseTranspose (w i) p))) ∧
    ∀ (a : V b × V b) (p : V b),
      genForm (swap b) (graphWord L w i a)
        ((readControl (basis j) (coefficients L s (0,p)),0),0) = 0 ∧
      genForm (swap b) (graphWord L w i a) (corrected w i p) = 0 := by
  obtain ⟨i, route, bits, labels⟩ := helper_basis L w (basis j) s
  have eq : i = selected basis s j := by
    apply helperIndex.injective
    rw [selected_index]
    exact Prod.ext (funext bits) route
  subst i
  exact labels

end Noncomputability.Control
end

/- Noncomputability.GraphPhase -/
section
/-!
# Graph phases and shifts at the chosen helpers

The first coordinate of the graph cut is the helper plus the requested
control sum. Its binary characters therefore have one helper phase and
the pulled-back phase on the controls. Shifts use the unused control.
-/

namespace Noncomputability.Control
open Sharing RandomPair Graph Survival Finset

variable {b n : ℕ} {P : Type}

theorem graphCut_phase (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (i : Fin n → Fin 56) (s : Route) (q : BlockWord (b+b) n)
    (z : Extra (b+b) n P) (t : Past (b+b) n) :
    let y := graphCut (pick (b+b) P i) (routeSplit L s) (corrMap w i) (z,t)
    (∑ j, (dot (q j) (z.1 j (i j)) + ∑ k, dot (coefficients L s (0,q j) k)
      (![readX (t j),readY (t j),readZ (t j)] k))) =
      ∑ j, dot (q j) (y.1 j) := by
  dsimp only
  apply sum_congr rfl
  intro j _
  rw [coefficients_pair, ← routeSplit_outputs L s t j]
  have zero (x : V b) : dot 0 x = 0 := by simp [dot]
  simp only [zero, add_zero]
  exact (dot_add (q j) (z.1 j (i j)) ((routeSplit L s t).1 j)).symm

private theorem shift_coefficients (L : Fin 5 → Change (V b)) (s : Route) (p : V b) :
    coefficients L s (p,0) = Pi.single (unused s) p := by
  funext k
  rcases s with a | l
  · by_cases h : a = 0 <;> fin_cases k <;> simp [coefficients, unused, h, Pi.single_apply]
  · fin_cases k <;> simp [coefficients, unused]

/-- The selected graph shift acts on the unused control in the opposite
basis and on the selected helper through its assigned linear change. -/
theorem selected_shift (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (basis : Fin n → Fin 3 → Bool) (s : Route) (j : Fin n) (p : V b) :
    let i := selected basis s j
    graphWord L w i (p,0) =
      ((probe (basis j) (Pi.single (unused s) p), 0), Pi.single i (w i p,0)) := by
  have ctrl : helperLabel L (selected basis s j) (p,0) =
      probe (basis j) (Pi.single (unused s) p) := by
    funext k
    by_cases h : k = unused s
    · subst k
      cases e : basis j (unused s) <;>
        simp [helperLabel, selected_index, shift_coefficients, probe, e]
    · simp [helperLabel, selected_index, shift_coefficients, probe, h, Pi.single_eq_of_ne]
  dsimp only
  rw [graphWord_eq, ctrl]

end Noncomputability.Control
end

/- Noncomputability.GraphMove -/
section
/-!
# Action of the selected graph on its first tensor coordinate

In the chosen bases the shift translates the selected helper and the unused
control. Their changes cancel in the complementary coordinate. The phase
is the binary character of the first coordinate alone.
-/

namespace Noncomputability.Control
open Sharing RandomPair Graph Survival Finset

variable {b n : ℕ}

private theorem graph_control (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (a : Fin n → Fin 3 → Bool) (r : Route) (j : Fin n) (p q : V b) :
    (graphWord L w (selected a r j) (p,q)).1.1 =
      probe (a j) (Pi.single (unused r) p) + readControl (a j) (coefficients L r (0,q)) := by
  have shift := selected_shift L w a r j p
  have phase := (selected_basis L w a r j).1 q
  dsimp only at shift
  rw [graphWord_eq] at shift phase ⊢
  let i := selected a r j
  have hp : helperLabel L i (p,0) = probe (a j) (Pi.single (unused r) p) :=
    congrArg (fun d : Data b => d.1.1) shift
  have hq : helperLabel L i (0,q) = readControl (a j) (coefficients L r (0,q)) :=
    congrArg (fun d : Data b => d.1.1) phase
  rw [← hp, ← hq, ← map_add]
  change helperLabel L i (p,q) = helperLabel L i ((p,0) + (0,q))
  simp

private theorem graph_helper (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (i : Fin 56) (p q : V b) :
    (graphWord L w i (p,q)).2 = Pi.single i (w i p, q) := by
  rw [graphWord_eq]

private theorem shift_single (i : Fin 56) (p q : V b) :
    (fun k => ((Pi.single i (p,q) : Help b) k).1) = Pi.single i p := by
  funext k
  by_cases e : k = i
  · subst k
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e]
    rfl

private theorem helper_phase (i : Fin 56) (p q : V b) (z : Fin 56 → V b) :
    (∑ k, dot ((Pi.single i (p,q) : Help b) k).2 (z k)) = dot q (z i) := by
  rw [sum_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
  intro k _ hk
  simp [Pi.single_eq_of_ne hk, dot]

private theorem control_phase (a : Fin 3 → Bool) (x y z : Fin 3 → V b) :
    (∑ k, dot (if a k then ((probe a x + readControl a y) k).2
        else ((probe a x + readControl a y) k).1) (z k)) =
      ∑ k, dot (y k) (z k) := by
  apply sum_congr rfl
  intro k _
  cases e : a k <;> simp [probe, readControl, e]

theorem graph_move (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (a : Fin n → Fin 3 → Bool) (r : Route) (p q : BlockWord (b+b) n) :
    let i := selected a r
    let c := fun j => (graphWord L w (i j) (p j,q j)).1.1
    let h := fun j => (graphWord L w (i j) (p j,q j)).2
    let s := graphCut (pick (b+b) (BlockWord b n) i) (routeSplit L r) (corrMap w i)
    ∃ (move : BlockWord (b+b) n → BlockWord (b+b) n) (phase : BlockWord (b+b) n → ZMod 2),
      ∀ t : PortData b n, Sends a c h t (s.symm (move (s t).1, (s t).2)) ∧
        exponent a c h t = phase (s t).1 := by
  intro i c h s
  refine ⟨fun θ => θ + (fun j => w (i j) (p j)), fun θ => ∑ j, dot (q j) (θ j), ?_⟩
  intro t
  have ctrl (j) : c j =
      probe (a j) (Pi.single (unused r) (p j)) + readControl (a j) (coefficients L r (0,q j)) := by
    dsimp only [c, i]
    exact graph_control L w a r j (p j) (q j)
  have helper (j) : h j = Pi.single (i j) (w (i j) (p j), q j) := by
    dsimp only [h]
    exact graph_helper L w (i j) (p j) (q j)
  have moved : s.symm ((s t).1 + (fun j => w (i j) (p j)), (s t).2) =
      (moveHelper w i p t.1, moveUnused r p t.2) :=
    s.symm_apply_eq.mpr (graphCut_shift L w i r p t.1 t.2).symm
  rw [moved]
  constructor
  · refine ⟨?_, ?_, rfl⟩
    · intro j k
      rw [ctrl j]
      have move := congrFun (moveUnused_xyz r p t.2 j) k
      cases e : a j k <;>
        simpa only [portAxis, Pi.add_apply, probe, readControl, e, Bool.false_eq_true,
          if_false, if_true, Prod.fst_add, Prod.snd_add, add_zero] using move
    · intro j
      rw [helper j, shift_single]
      rfl
  · refine Eq.trans ?_ (graphCut_phase L w i r q t.1 t.2)
    rw [exponent, add_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [ctrl j, helper j, helper_phase, control_phase]
    rfl

end Noncomputability.Control
end

/- Noncomputability.ControlCutsModel -/
section
/-! # The ten tensor decompositions used to measure the controls -/

namespace Noncomputability.Control
open Sharing RandomPair Graph

/-- The first factor of each decomposition is the retained subsystem. -/
abbrev CutProperty (T : Type) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J], (T ≃ I × J) → Prop

set_option synthInstance.maxSize 8192

variable {r n : ℕ} {P : Type} [Fintype P] [DecidableEq P]

/-- The first three cuts retain X, XZ and XYZ. Each further cut retains
one helper graph per port, with indices fixed by the requested basis. -/
def allCuts (L : Fin 5 → Change (Word r)) (w : Fin 56 → Change (Word r))
    (basis : Fin n → Fin 3 → Bool) (B : CutProperty (Extra r n P × Past r n)) : Prop :=
  B (firstCut (Extra r n P) (xyzSplit r n)) ∧
  B (pairCut (Extra r n P) (xyzSplit r n)) ∧
  B (Equiv.prodComm (Extra r n P) (Past r n)) ∧
  ∀ s : Route, let i := selected basis s
    B (graphCut (pick r P i) (routeSplit L s) (corrMap w i))

end Noncomputability.Control
end

/- Noncomputability.PortCuts -/
section
/-! # The three control and seven graph factors of the physical layout -/
namespace Noncomputability.Control
open Sharing Graph RandomPair Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable {b n : ℕ} (L : Fin 5 → Change (Graph.V b)) (w : Fin 56 → Change (Graph.V b))
    (x z : Fin n → Bool) (v : Mask.PairRows (Graph.total b*n) 1 → ℂ) (a : Fin n → Bool)

private theorem card_word (r n : ℕ) : Fintype.card (BlockWord r n) = 2^(r*n) := by
  simp only [BlockWord, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul]

theorem port_cuts :
    allCuts (P := BlockWord b n) L w (settings x z a)
      (fun s => BasisCut (Mask.portWidths (widths b) n)
        (Mask.flatEquiv (widths b) (physical L w) n) v (rotated (portInput x z v) a) s) := by
  let basis := settings x z a
  refine ⟨?_,?_,?_,?_⟩
  · apply frame_basis L w x z a v _ (controlsSites n {0})
    · rw [controlsSites_width, card_singleton, mul_one, card_word]
    intro l inside
    refine ⟨(fun j k => l (j,.inl (.inl k))),0,
      controlsSites_shear L w _ l inside, ?_⟩
    exact first_move basis _ (controlsSites_zero _ l inside)
  · apply frame_basis L w x z a v _ (controlsSites n {0,2})
    · rw [controlsSites_width, show ({0,2} : Finset (Fin 3)).card = 2 by decide,
        Fintype.card_prod, card_word, mul_two, pow_add]
    intro l inside
    refine ⟨(fun j k => l (j,.inl (.inl k))),0,
      controlsSites_shear L w _ l inside, ?_⟩
    exact pair_move basis _ (controlsSites_zero _ l inside)
  · apply frame_basis L w x z a v _ (controlsSites n univ)
    · rw [controlsSites_width, card_univ, Fintype.card_fin]
      have card := Fintype.card_congr (xyzSplit (b+b) n)
      rw [Fintype.card_prod, Fintype.card_prod, card_word, ← pow_add, ← pow_add,
        show (b+b)*n + ((b+b)*n + (b+b)*n) = (b+b)*n*3 by omega] at card
      exact card
    intro l inside
    refine ⟨(fun j k => l (j,.inl (.inl k))),0,
      controlsSites_shear L w _ l inside, ?_⟩
    exact all_move basis _
  · intro r
    let i := selected basis r
    apply frame_basis L w x z a v _ (helperSites i)
    · rw [helperSites_width, card_word]
    intro l inside
    let p (j) := (l (j,.inl (.inr (i j)))).1
    let q (j) := (l (j,.inl (.inr (i j)))).2
    let A (j) := graphWord L w (i j) (p j,q j)
    refine ⟨fun j => (A j).1.1, fun j => (A j).2, ?_, graph_move L w basis r p q⟩
    intro j
    rw [helperSites_shear L w i l inside j]
    change A j = (((A j).1.1,0),(A j).2)
    unfold A
    simp only [graphWord_eq]

end Noncomputability.Control
end


