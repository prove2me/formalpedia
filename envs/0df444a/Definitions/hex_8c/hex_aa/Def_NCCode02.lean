-- Prove2me | Definitions.hex_8c.hex_aa.Def_NCCode02
-- name    : NCCode02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:15:09.809343+00:00
-- url     : https://prove2.me/theorems/8caa511e-3f95-50f1-b207-15784e3b9e2b
-- title:
--   Registers and sampling data of the channel construction
-- statement:
--   The register layout records the port choices, Pauli labels, graphs and random samples used to compare outputs. The same classical parameters are used for the reference and comparison experiments.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.PortModel, Noncomputability.PortFlagsModel, Noncomputability.RetainModel, Noncomputability.ProfileModel.

import Definitions.hex_42.hex_de.Def_NCCode01
import Mathlib.Data.Finset.Preimage
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Option

/- Noncomputability.PortModel -/
section
/-! # Repeating a block decomposition on independent ports -/
noncomputable section
namespace Noncomputability.Mask

variable {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)

/-- Each port has its own copy of the same family of block widths. -/
def portWidths (n : ℕ) (t : Fin n × Ω) : ℕ := d t.2

/-- The change of binary coordinates is applied separately on each port. -/
def portEquiv (n : ℕ) : Label (portWidths d n) ≃+ Survival.Label b n where
  toFun x := (fun i => (e (fun j => x (i,j))).1 0, fun i => (e (fun j => x (i,j))).2 0)
  invFun y t := e.symm (fun _ => y.1 t.1, fun _ => y.2 t.1) t.2
  left_inv := by
    have one (z : Survival.Label b 1) : (fun _ => z.1 0, fun _ => z.2 0) = z := by
      ext i <;> rw [Fin.eq_zero i]
    intro x
    funext t
    dsimp only
    rw [one]
    exact congrFun (e.symm_apply_apply (fun j => x (t.1,j))) t.2
  right_inv := by
    intro y
    apply Prod.ext <;> funext i <;> simp only [e.apply_symm_apply]
  map_add' := by
    intro x y
    have add (i : Fin n) :
        e (fun j => (x+y) (i,j)) = e (fun j => x (i,j)) + e (fun j => y (i,j)) :=
      map_add e _ _
    exact Prod.ext (funext fun i => congrArg (fun z : Survival.Label b 1 => z.1 0) (add i))
      (funext fun i => congrArg (fun z : Survival.Label b 1 => z.2 0) (add i))

/-- The blocks of a union that lie on one specified port. -/
def portSet {n : ℕ} (S : Finset (Fin n × Ω)) (i : Fin n) : Finset Ω :=
  S.preimage (Prod.mk i) (fun _ _ _ _ h => (Prod.mk.inj h).2)

end Noncomputability.Mask
end
end

/- Noncomputability.PortFlagsModel -/
section
/-! # One-port Pauli observables and arrays of mask flags -/
noncomputable section
namespace Noncomputability.Mask

variable {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)

/-- The single-port observable with row and column indices given by words. -/
def singleW (x : Label d) : Matrix (Sharing.Word b) (Sharing.Word b) ℂ :=
  fun u v => RealPauli.W (e x) (fun _ => u) (fun _ => v)

/-- Uncurry a family of independent single-port flags. -/
def flagEquiv (n : ℕ) : (Fin n → Flag d) ≃ Flag (portWidths d n) where
  toFun g t := g t.1 t.2
  invFun g j i := g (j,i)
  left_inv _ := rfl
  right_inv _ := rfl

end Noncomputability.Mask
end
end

/- Noncomputability.RetainModel -/
section
/-! # Characters used to erase all blocks outside a retained set -/

noncomputable section
namespace Noncomputability.Mask

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

/-- A displacement preserves the retained labels if its character vanishes
on every label supported in the retained set. -/
def forget (S : Finset Ω) : AddSubgroup (Dual d) where
  carrier := {φ | ∀ x, support d x ⊆ S → φ x = 0}
  add_mem' := by
    intro φ ψ hφ hψ x hx
    rw [AddMonoidHom.add_apply, hφ x hx, hψ x hx, zero_add]
  zero_mem' := fun _ _ => rfl
  neg_mem' := by
    intro φ hφ x hx
    rw [AddMonoidHom.neg_apply, hφ x hx, neg_zero]

end Noncomputability.Mask
end
end

/- Noncomputability.ProfileModel -/
section
/-! # Entropy profile of a mask with a fair choice of retained blocks -/

noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Entropy EntropyTwirl Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {A : Type} [Fintype A] [DecidableEq A]
    (U : Dual d → unitary (Matrix A A ℂ)) (ρ : Flag d → DensityMatrix A)

/-- Entropy in bits at a fixed retained set, averaged over the public flag. -/
def meanRetained (S : Finset Ω) : ℝ :=
  ∑ g, weight d g * ((twirl (fun i : forget d S => U i) (ρ g)).vonNeumann / Real.log 2)

/-- Subtract the width of the whole system and the width of the erased blocks. -/
def profile (S : Finset Ω) : ℝ :=
  meanRetained d U ρ S - 2 * (width d univ : ℝ) + (width d S : ℝ)

/-- The mean over a uniform subset retains half the total width in expectation. -/
def excess : ℝ :=
  ((∑ S, meanRetained d U ρ S) / Fintype.card (Finset Ω)) - 3 * (width d univ : ℝ) / 2

end Noncomputability.Mask
end
end

/- Noncomputability.TwirlModel -/
section
/-! # Uniform subgroup averages with an untouched reference -/

noncomputable section
namespace Noncomputability.ReferencePurity
open Nonadditivity BellTensor EntropyTwirl Purity
open scoped Classical

variable {E B G : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  [AddGroup G] [Fintype G]

/-- Average the joint state over the displacements in H, acting only on B. -/
def twirlState (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G)
    (ρ : QIT.State (E × B)) : QIT.State (E × B) :=
  FlagEntropy.toState (twirl (fun g : H => tensorUnitary 1 (U g.val)) (density ρ))

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.PairedModel -/
section
/-! # The two ordinary masks with independent public flags -/
noncomputable section
namespace Noncomputability.Mask
open Nonadditivity BellTensor Purity ReferencePurity RealPauli Survival
open scoped Matrix

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}

def ActsBySigns (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (Register b m)) : Prop :=
  ∀ φ x, (U φ).valᴴ * W (e x) * (U φ).val = sign (φ x) • W (e x)

abbrev PairRows (b m : ℕ) := Rows b m × Rows b m

/-- In output order B,A the first mask acts on the second tensor factor. -/
def onFirst (U : Dual d → unitary (Register b m)) (φ : Dual d) :
    unitary (Matrix (PairRows b m) (PairRows b m) ℂ) :=
  tensorUnitary 1 (U φ)

/-- Apply the second mask and put the untouched register last. -/
def afterSecond (V : Dual d → unitary (Register b m)) (ρ : QIT.State (PairRows b m))
    (g : Flag d) : QIT.State (PairRows b m) :=
  (twirlState V (erase d g) ρ).reindex (Equiv.prodComm _ _)

def pairedProfile (U V : Dual d → unitary (Register b m)) (ρ : QIT.State (PairRows b m))
    (S : Finset Ω) : ℝ :=
  profile d (onFirst d U) (fun g => density (afterSecond d V ρ g)) S

def pairedExcess (U V : Dual d → unitary (Register b m)) (ρ : QIT.State (PairRows b m)) : ℝ :=
  excess d (onFirst d U) (fun g => density (afterSecond d V ρ g))

end Noncomputability.Mask
end
end

/- Noncomputability.FlattenPortsModel -/
section
/-! # Concatenating the bit strings of independent ports -/

noncomputable section
namespace Noncomputability.Mask

/-- Bit j of port i has index j + b·i. -/
def portBit (b n : ℕ) : Fin n × Fin b ≃ Fin (b*n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n b))

/-- The computational basis permutation from n words to one word. -/
def flatWords (b n : ℕ) : Survival.Rows b n ≃+ Sharing.Word (b*n) where
  toFun x j := x ((portBit b n).symm j).1 ((portBit b n).symm j).2
  invFun y i j := y (portBit b n (i,j))
  left_inv x := by funext i j; simp
  right_inv y := by funext j; simp
  map_add' _ _ := rfl

/-- The same permutation with the output word regarded as one row. -/
def flatRows (b n : ℕ) : Survival.Rows b n ≃+ Survival.Rows (b*n) 1 where
  toFun x _ := flatWords b n x
  invFun y := (flatWords b n).symm (y 0)
  left_inv _ := (flatWords b n).symm_apply_apply _
  right_inv y := by
    funext i
    rw [Fin.eq_zero i]
    exact (flatWords b n).apply_symm_apply _
  map_add' _ _ := rfl

/-- The shift and the phase use exactly the same permutation. -/
def flatLabels (b n : ℕ) : Survival.Label b n ≃+ Survival.Label (b*n) 1 :=
  (flatRows b n).prodCongr (flatRows b n)

/-- Independent block coordinates on n ports, in one Pauli label. -/
def flatEquiv {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    (n : ℕ) : Label (portWidths d n) ≃+ Survival.Label (b*n) 1 :=
  (portEquiv d e n).trans (flatLabels b n)

end Noncomputability.Mask
end
end

/- Noncomputability.PortCharacterModel -/
section
/-! # Independent one-port displacements on an array -/
noncomputable section
namespace Noncomputability.Mask
open RealPauli

variable {Ω : Type} (d : Ω → ℕ) (n : ℕ)

def portSum : (Fin n → Dual d) →+ Dual (portWidths d n) where
  toFun f :=
    { toFun := fun x => ∑ j, f j (fun i => x (j,i))
      map_zero' := by
        change (∑ j, f j 0) = 0
        simp
      map_add' x y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => map_add (f j)
          (fun i => x (j,i)) (fun i => y (j,i)) }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change (∑ _ : Fin n, (0 : ZMod 2)) = 0
    exact Finset.sum_const_zero
  map_add' f g := by
    apply AddMonoidHom.ext
    intro x
    change (∑ j, (f j (fun i => x (j,i)) + g j (fun i => x (j,i)))) =
      (∑ j, f j (fun i => x (j,i))) + ∑ j, g j (fun i => x (j,i))
    exact Finset.sum_add_distrib

/-- Matrix entries in the flattened basis. Each port uses the same U. -/
def portMatrix {b : ℕ} (U : Dual d → unitary (Register b 1)) (f : Fin n → Dual d) :
    Register (b*n) 1 :=
  fun x y => ∏ j, (U (f j)).val (fun _ => (flatRows b n).symm x j)
    (fun _ => (flatRows b n).symm y j)

end Noncomputability.Mask
end
end

/- Noncomputability.PortNoiseModel -/
section
/-! # Independent displacement subgroups on a block of ports -/
namespace Noncomputability.Mask
variable {Ω : Type} (d : Ω → ℕ) {n : ℕ}

/-- A port may have its own noise group, including the trivial group
and the full group. The characters add under concatenation. -/
def bundle (H : Fin n → AddSubgroup (Dual d)) : AddSubgroup (Dual (portWidths d n)) where
  carrier := {φ | ∃ f, (∀ j, f j ∈ H j) ∧ portSum d n f = φ}
  zero_mem' := ⟨0,fun j => (H j).zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,fun j => (H j).add_mem (hf j) (hg j), map_add _ f g⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,fun j => (H j).neg_mem (hf j), map_neg _ f⟩

end Noncomputability.Mask
end

/- Noncomputability.SmallRadicalModel -/
section
/-! # Random diagonal maps and fixed offsets in Section IV -/

namespace Noncomputability.SmallRadical
noncomputable section
open Finset

variable {I A B M : Type} [Fintype M] [DecidableEq B]

/-- Point mass at y when the map index is drawn uniformly. -/
def pointProb (f : M → A → B) (x : A) (y : B) : ℝ :=
  (#{m : M | f m x = y} : ℝ) / Fintype.card M

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Zero A]
  (F : I → M → A → B) (active : Finset I) (target : I → (I → A) → B)

/-- Inactive coordinates are fixed to zero. The target at each active
coordinate can depend on the entire input, independently of the draw. -/
def solutions (w : I → M) : Finset (I → A) :=
  univ.filter fun x => ∀ i,
    (i ∈ active → F i (w i) (x i) = target i x) ∧ (i ∉ active → x i = 0)

/-- Average size of the solution set over a common product of choices. -/
def expected : ℝ :=
  (∑ w, ((solutions F active target w).card : ℝ)) / Fintype.card (I → M)

end
end Noncomputability.SmallRadical
end

/- Noncomputability.RandomPairModel -/
section
/-! # The coupled vector and covector in one random block -/

namespace Noncomputability.RandomPair

abbrev Form (S : Type) [AddCommGroup S] [Module (ZMod 2) S] := Module.Dual (ZMod 2) S
abbrev Change (S : Type) [AddCommGroup S] [Module (ZMod 2) S] := S ≃ₗ[ZMod 2] S

/-- In coordinates the same random matrix M sends t to Mt and s to Mᵀs. -/
def act {S : Type} [AddCommGroup S] [Module (ZMod 2) S] (M : Change S) (x : S × Form S) :
    S × Form S := (M x.1, x.2.comp M.toLinearMap)

end Noncomputability.RandomPair
end

/- Noncomputability.CoreModel -/
section
/-!
# Coupled control, payload and helper equations

The two components of a block choice select active helpers and active
core blocks. Core positions 0, 1, 2 are controls and position 3 is the
payload. Each inactive coordinate is fixed to zero.
-/
namespace Noncomputability.RandomPair
noncomputable section
open SmallRadical Finset

abbrev BlockChoice := Finset (Fin 56) × Finset (Fin 4)
abbrev Core (S : Type) := (Fin 3 → S × S) × S
abbrev Helpers (S : Type) [AddCommGroup S] [Module (ZMod 2) S] := Fin 56 → S × Form S

variable {S : Type} [AddCommGroup S] [Module (ZMod 2) S]

/-- The selected controls couple to the payload only through control zero.
The payload map J may be any invertible linear map, including the swap of
the shift and phase coordinates. -/
def CoreEquations (J : Change S) (active : Finset (Fin 4)) (target c : Core S) : Prop :=
  (∀ i : Fin 3,
    (i.castSucc ∈ active →
      ((c.1 i).2, (c.1 i).1 + if i = 0 then c.2 else 0) = target.1 i) ∧
    (i.castSucc ∉ active → c.1 i = 0)) ∧
  (3 ∈ active → J c.2 + (c.1 0).2 = target.2) ∧
  (3 ∉ active → c.2 = 0)

variable [Fintype S] [DecidableEq S] [Fintype (Form S)] [DecidableEq (Form S)]

open scoped Classical in
/-- Both targets are fixed before the common draw w. The helper target
may depend on the entire core as well as the vector of helper inputs. -/
def jointSolutions (J : Change S) (T : BlockChoice → Helpers S → Core S)
    (B : BlockChoice → Core S → Fin 56 → Helpers S → S × Form S)
    (u : BlockChoice) (w : Fin 56 → Change S) : Finset (Core S × Helpers S) :=
  univ.filter fun z => CoreEquations J u.2 (T u z.2) z.1 ∧
    z.2 ∈ solutions (fun _ => act) u.1 (B u z.1) w

end
end Noncomputability.RandomPair
end

/- Noncomputability.GraphModel -/
section
/-! # The registers in the graph construction of Section IV

The shift is the first component of a Pauli label. The payload has b
qubits, and each other register has twice that many. Concatenating the
payload's two labels gives a word of the same width as a control word.
-/
noncomputable section
namespace Noncomputability.Graph

open Sharing Survival RandomPair

abbrev Site := (Fin 3 ⊕ Fin 56) ⊕ Unit
def widths (b : ℕ) : Site → ℕ
  | .inl _ => b+b
  | .inr _ => b

def total (b : ℕ) := (3*(b+b) + 56*(b+b)) + b

abbrev V (b : ℕ) := Word (b+b)
abbrev Ctrl (b : ℕ) := Fin 3 → V b × V b
abbrev Help (b : ℕ) := Fin 56 → V b × V b
abbrev Data (b : ℕ) := (Ctrl b × V b) × Help b

def pair {r : ℕ} (x y : Word r × Word r) : ZMod 2 := dot x.2 y.1 + dot y.2 x.1

variable {b : ℕ}

def ctrlForm (x y : Ctrl b) : ZMod 2 := ∑ i, pair (x i) (y i)
def helpForm (x y : Help b) : ZMod 2 := ∑ i, pair (x i) (y i)

def genForm (J : Change (V b)) (x y : Data b) : ZMod 2 :=
  ctrlForm x.1.1 y.1.1 + dot (J x.1.2) y.1.2 + helpForm x.2 y.2

/-- The first control is read in its Hadamard basis, or in the first
or the second output of the linear map in its computational basis. -/
def XRule (G : Help b →+ Ctrl b) (kind : Fin 56 → Option Bool) : Prop :=
  ∀ x, (G x 0).2 = ∑ i, match kind i with
    | none => 0
    | some true => (x i).2
    | some false => (x i).1

end Noncomputability.Graph
end
end

/- Noncomputability.GraphPackModel -/
section
/-! # Binary coordinates of the physical graph blocks

Each control and helper carries two words of length 2b. The two b-bit
payload coordinates share one word of length 2b. The physical basis
orders controls first, then helpers, then payload.
-/

noncomputable section
namespace Noncomputability.Graph
open Sharing

/-- Concatenate two bit strings. Its inverse is restriction to the two
intervals, which commutes with addition by definition. -/
def concat (r s : ℕ) : Word r × Word s ≃+ Word (r+s) :=
  let split : Word (r+s) ≃+ Word r × Word s :=
    { (Fin.appendEquiv r s).symm with map_add' := fun _ _ => rfl }
  split.symm

def join (b : ℕ) : Word b × Word b ≃+ V b := concat b b

/-- Exchange the shift and phase halves of the payload word. -/
def swap (b : ℕ) : RandomPair.Change (V b) :=
  let t := ((join b).symm.trans AddEquiv.prodComm).trans (join b)
  { t with
    map_smul' := by
      intro a x
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) a with rfl | rfl <;> simp }

/-- Group the site labels by role, joining the two payload coordinates. -/
def pack (b : ℕ) : Mask.Label (widths b) ≃+ Data b where
  toFun x := (((fun i => x (.inl (.inl i))), join b (x (.inr ()))),
    fun j => x (.inl (.inr j)))
  invFun y
    | .inl (.inl i) => y.1.1 i
    | .inl (.inr j) => y.2 j
    | .inr () => (join b).symm y.1.2
  left_inv x := by
    funext t
    rcases t with ((i|j)|⟨⟩)
    · rfl
    · rfl
    · exact (join b).symm_apply_apply _
  right_inv y := Prod.ext (Prod.ext rfl ((join b).apply_symm_apply y.1.2)) rfl
  map_add' x y := Prod.ext (Prod.ext rfl (map_add (join b) (x (.inr ())) (y (.inr ())))) rfl

/-- Order the bits of each word consecutively. -/
def flattenWords (m r : ℕ) : (Fin m → Word r) ≃+ Word (m*r) where
  toFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun y i j := y (finProdFinEquiv (i,j))
  left_inv x := by funext i j; simp
  right_inv y := funext fun k => congrArg y (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl

/-- One of the two Pauli coordinates, in register order. -/
abbrev Axis (b : ℕ) := ((Fin 3 → V b) × (Fin 56 → V b)) × Word b

def axes (b : ℕ) : Data b ≃+ Axis b × Axis b where
  toFun x :=
    ((((fun i => (x.1.1 i).1), fun i => (x.2 i).1), ((join b).symm x.1.2).1),
     (((fun i => (x.1.1 i).2), fun i => (x.2 i).2), ((join b).symm x.1.2).2))
  invFun y :=
    (((fun i => (y.1.1.1 i, y.2.1.1 i)), join b (y.1.2, y.2.2)),
      fun i => (y.1.1.2 i, y.2.1.2 i))
  left_inv x := Prod.ext (Prod.ext rfl ((join b).apply_symm_apply x.1.2)) rfl
  right_inv y := by
    have h := (join b).symm_apply_apply (y.1.2, y.2.2)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Prod.ext rfl h₁) (Prod.ext rfl h₂)
  map_add' x y := by
    have h := map_add (join b).symm x.1.2 y.1.2
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext (Prod.ext rfl h₁) (Prod.ext rfl h₂)

def flattenAxis (b : ℕ) : Axis b ≃+ Word (total b) :=
  let ch := ((flattenWords 3 (b+b)).prodCongr (flattenWords 56 (b+b))).trans (concat _ _)
  (ch.prodCongr (AddEquiv.refl (Word b))).trans (concat _ _)

def oneRow (r : ℕ) : Word r ≃+ Survival.Rows r 1 where
  toFun x _ := x
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := by funext i; rw [Fin.eq_zero i]
  map_add' _ _ := rfl

/-- The full physical label in the bit order of the three groups of registers. -/
def flat (b : ℕ) : Data b ≃+ Survival.Label (total b) 1 :=
  let a := (flattenAxis b).trans (oneRow _)
  (axes b).trans (a.prodCongr a)

end Noncomputability.Graph
end
end

/- Noncomputability.GraphDual -/
section
/-! # Control words as linear forms under the binary dot product -/
noncomputable section
namespace Noncomputability.Graph
open RandomPair Survival

def dual (b : ℕ) : V b ≃ₗ[ZMod 2] Form (V b) := dotProductEquiv _ _

theorem dual_apply (b : ℕ) (v u : V b) : dual b v u = dot v u := rfl

theorem dot_symm {r : ℕ} (x y : Sharing.Word r) : dot x y = dot y x :=
  dotProduct_comm x y

theorem dot_ext {b : ℕ} {u v : V b} (h : ∀ w, dot u w = dot v w) : u = v :=
  (dual b).injective (LinearMap.ext h)

end Noncomputability.Graph
end
end

/- Noncomputability.GraphSignsModel -/
section
/-! # The 56 control signs of the helper registers in Section IV

The helper label is ordered (t,s), with shift coordinate first. A basis
bit is true for the computational basis and false for the Hadamard basis.
The first two routes have no parameter. The other five use the supplied
invertible maps, allowing one identity map and four further choices.
-/
noncomputable section
namespace Noncomputability.Graph
open RandomPair

abbrev Route := Fin 2 ⊕ Fin 5

/-- The quotient by seven gives three basis bits, the remainder the route.
The least significant basis bit selects the first control. -/
def helperIndex : Fin 56 ≃ (Fin 3 → Bool) × Route :=
  (finProdFinEquiv (m := 8) (n := 7)).symm.trans (Equiv.prodCongr
    ((finFunctionFinEquiv (m := 2) (n := 3)).symm.trans
      (Equiv.piCongrRight fun _ => finTwoEquiv))
    (finSumFinEquiv (m := 2) (n := 5)).symm)

variable {b : ℕ} (L : Fin 5 → Change (V b))

/-- The pair (u,v) computed from the three basis outcomes. -/
def outputs (r : Route) (z : Fin 3 → V b) : V b × V b :=
  match r with
  | .inl a => if a = 0 then (z 0 + z 2, z 1) else (z 1 + z 2, z 0)
  | .inr i => (z 0 + L i (z 1), z 2)

/-- The pullback of binary linear functionals through a change of basis. -/
def transposeChange (A : Change (V b)) : Change (V b) :=
  (dual b).trans (A.dualMap.trans (dual b).symm)

/-- Coefficients on the three controls of the functional s·u + t·v. -/
def coefficients (r : Route) (a : V b × V b) : Fin 3 → V b :=
  match r with
  | .inl h => if h = 0 then ![a.2,a.1,a.2] else ![a.1,a.2,a.2]
  | .inr i => ![a.2,transposeChange (L i) a.2,a.1]

/-- A phase on computational controls and a shift on Hadamard controls. -/
def helperLabel (i : Fin 56) : V b × V b →+ Ctrl b where
  toFun a j := let c := coefficients L (helperIndex i).2 a j
               if (helperIndex i).1 j then (0,c) else (c,0)
  map_zero' := by
    have h (r : Route) (j : Fin 3) : coefficients L r 0 j = 0 := by
      rcases r with r|k
      · by_cases hr : r = 0 <;> fin_cases j <;> simp [coefficients,hr]
      · fin_cases j <;> simp [coefficients]
    funext j
    simp [h]
  map_add' a c := by
    have h (r : Route) (j : Fin 3) : coefficients L r (a+c) j =
        coefficients L r a j + coefficients L r c j := by
      rcases r with r|k
      · by_cases hr : r = 0 <;> fin_cases j <;> simp [coefficients,hr]
      · fin_cases j <;> simp [coefficients]
    funext j
    apply Prod.ext <;> cases u : (helperIndex i).1 j <;> simp [u,h]

/-- Sum the independent control contributions of the 56 helpers. -/
def signs : Help b →+ Ctrl b where
  toFun x := ∑ i, helperLabel L i (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- The first control is computational and enters u (true), enters v
(false), or is in the Hadamard basis (none). -/
def kind (i : Fin 56) : Option Bool :=
  if (helperIndex i).1 0 then
    some (match (helperIndex i).2 with | .inl a => decide (a = 0) | .inr _ => true)
  else none

/-- The Pauli displacement opposite to the selected basis in each control. -/
def probe (basis : Fin 3 → Bool) (z : Fin 3 → V b) : Ctrl b :=
  fun j => if basis j then (z j,0) else (0,z j)

end Noncomputability.Graph
end
end

/- Noncomputability.GraphShearModel -/
section
/-!
# Physical label map for the coupled graph blocks

The helper's shift is transformed by w and its phase is left unchanged.
In the payload label p the first control must be shifted by p. The
correction on each helper depends on the control coordinate it reads.
-/
noncomputable section
namespace Noncomputability.Graph
open RandomPair

variable {b : ℕ}

/-- The inverse transpose with respect to the binary dot product. -/
def inverseTranspose (M : Change (V b)) : Change (V b) :=
  (dual b).trans (M.symm.dualMap.trans (dual b).symm)

/-- A shift for the first output, a phase for the second output,
and no correction when the first control is in the Hadamard basis. -/
def correction (k : Option Bool) (M : Change (V b)) (p : V b) : V b × V b :=
  match k with
  | none => 0
  | some true => (p, 0)
  | some false => (0, inverseTranspose M p)

def controlShift : V b →+ Ctrl b where
  toFun p i := if i = 0 then (p,0) else 0
  map_zero' := by
    funext i
    split <;> rfl
  map_add' p q := by
    funext i
    by_cases h : i = 0 <;> simp [h]

def helperShift (kind : Fin 56 → Option Bool) (w : Fin 56 → Change (V b)) :
    V b →+ Help b where
  toFun p i := correction (kind i) (w i) p
  map_zero' := by
    funext i
    rcases kind i with _|(_|_) <;> simp [correction]
  map_add' p q := by
    funext i
    rw [Pi.add_apply]
    rcases kind i with _|(_|_) <;> simp [correction]

def helperChange (w : Fin 56 → Change (V b)) : Help b ≃+ Help b where
  toFun x i := (w i (x i).1, (x i).2)
  invFun y i := ((w i).symm (y i).1, (y i).2)
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp
  map_add' x y := by funext i; simp

/-- The full coordinate transformation is triangular in the order
payload, helpers, controls. Its inverse recovers the helper labels
before subtracting their contributions from the controls. -/
def shear (G : Help b →+ Ctrl b) (kind : Fin 56 → Option Bool)
    (w : Fin 56 → Change (V b)) : Data b ≃+ Data b where
  toFun x :=
    ((x.1.1 + G x.2 + controlShift x.1.2, x.1.2),
     helperChange w x.2 + helperShift kind w x.1.2)
  invFun y :=
    let x := (helperChange w).symm (y.2 - helperShift kind w y.1.2)
    ((y.1.1 - controlShift y.1.2 - G x, y.1.2), x)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, AddEquiv.map_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨⟨by ac_rfl, trivial⟩, by ac_rfl⟩

end Noncomputability.Graph
end
end

/- Noncomputability.GraphKernelModel -/
section
/-! # Commutation equations for a union of the physical graph blocks -/
noncomputable section
namespace Noncomputability.Graph
open RandomPair Survival

variable {b : ℕ}

/-- Set each unselected register to zero. -/
def Supported (u : BlockChoice) (x : Data b) : Prop :=
  (∀ i : Fin 3, i.castSucc ∉ u.2 → x.1.1 i = 0) ∧
  (3 ∉ u.2 → x.1.2 = 0) ∧ (∀ i, i ∉ u.1 → x.2 i = 0)

/-- The form on register labels after cancellation of the payload corrections. -/
def coupled (G : Help b →+ Ctrl b) (J : Change (V b))
    (w : Fin 56 → Change (V b)) (x y : Data b) : ZMod 2 :=
  ctrlForm (x.1.1 + G x.2) (y.1.1 + G y.2) +
    dot x.1.2 (y.1.1 0).2 + dot y.1.2 (x.1.1 0).2 + dot (J x.1.2) y.1.2 +
    ∑ i, pair (w i (x.2 i).1, (x.2 i).2) (w i (y.2 i).1, (y.2 i).2)

def Kernel (G : Help b →+ Ctrl b) (J : Change (V b))
    (w : Fin 56 → Change (V b)) (u : BlockChoice) (x : Data b) : Prop :=
  Supported u x ∧ ∀ y : Data b, Supported u y → coupled G J w x y = 0

end Noncomputability.Graph
end
end

/- Noncomputability.GraphPhysicalModel -/
section
/-! # Physical Pauli block coordinates of one port -/
noncomputable section
namespace Noncomputability.Graph
open RandomPair

variable {b : ℕ}

/-- First group the register labels, then apply the physical control
and helper corrections, and finally concatenate the physical words. -/
def physical (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)) :
    Mask.Label (widths b) ≃+ Survival.Label (total b) 1 :=
  (pack b).trans ((shear (signs L) kind w).trans (flat b))

def selection (S : Finset Site) : BlockChoice :=
  (Finset.univ.filter (fun i => Sum.inl (Sum.inr i) ∈ S),
   Finset.univ.filter (fun j => Fin.lastCases (Sum.inr ()) (fun i => Sum.inl (Sum.inl i)) j ∈ S))

def register (S : Finset Site) (x : Mask.Pieces (widths b) S) : Data b :=
  pack b (Mask.includeBlocks (widths b) S x)

end Noncomputability.Graph
end
end

/- Noncomputability.ExpanderModel -/
section
/-! # Binary dimension expansion in the control maps -/
noncomputable section
namespace Noncomputability.Expander
open RandomPair

/-- A possible pair of dimensions for a failure of expansion. -/
def Gap (r i j : ℕ) : Prop :=
  0 < i ∧ i < r ∧ j ≤ i ∧ 10*(i-j) < 3*min i (r-i)

variable {S : Type} [AddCommGroup S] [Module (ZMod 2) S]

/-- All four maps send the same j-space into an i-space containing it. -/
def Bad (i j : ℕ) (w : Fin 4 → Change S) : Prop :=
  ∃ U V : Submodule (ZMod 2) S, Module.finrank (ZMod 2) U = i ∧
    Module.finrank (ZMod 2) V = j ∧ V ≤ U ∧ ∀ k, ∀ x ∈ V, w k x ∈ U

def Expands (L : Fin 5 → Change S) : Prop :=
  ∀ U : Submodule (ZMod 2) S,
    let i := Module.finrank (ZMod 2) U
    let V := ⨅ k, U.comap (L k).toLinearMap
    3 * min i (Module.finrank (ZMod 2) S - i) ≤ 10 * (i - Module.finrank (ZMod 2) V)

end Noncomputability.Expander
end
end

/- Noncomputability.LayoutCodeModel -/
section
/-! # A binary code for one graph layout

The first five maps determine the control observations. The remaining
56 are the helper shift maps. Each map has one row per binary input,
ordered by the integer the input represents. The rows contain exactly
2b bits each. All indices start at zero.
-/
namespace Noncomputability.Layout
open Graph RandomPair

def tableBits (b : ℕ) : ℕ := (b+b) * 2^(b+b)

def bound (b : ℕ) : ℕ := 2^(tableBits b * 61)

/-- The output word of map i on input word u, as an integer. -/
def value (b t i u : ℕ) : ℕ :=
  Binary.row (b+b) (Binary.row (tableBits b) t i) u

def Encodes (b t : ℕ) (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)) : Prop :=
  t < bound b ∧
  (∀ (i : Fin 5) x, value b t i.val (Binary.wordEquiv (b+b) x) =
    (Binary.wordEquiv (b+b) (L i x)).val) ∧
  (∀ (j : Fin 56) x, value b t (5 + j.val) (Binary.wordEquiv (b+b) x) =
    (Binary.wordEquiv (b+b) (w j x)).val)

end Noncomputability.Layout
end

/- Noncomputability.SwitchLawModel -/
section
/-! # Coupling ordinary and switched noise on the same array -/
noncomputable section
namespace Noncomputability.Switching

/-- Replace the coordinates in S, leaving the other ones unchanged. -/
def patch {I X : Type} [DecidableEq I] (f g : I → X) (S : Finset I) (i : I) :=
  if i ∈ S then g i else f i

/-- Each port is switched at rate p. The indicators need not be independent. -/
structure Law (n : ℕ) (p : ℝ) where
  mass : Finset (Fin n) → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  one : ∑ S, mass S = 1
  marginal : ∀ i, (∑ S, if i ∈ S then mass S else 0) = p

end Noncomputability.Switching
end
end

/- Noncomputability.HashModel -/
section
/-! # Surjective binary linear hashes of half the input width -/

noncomputable section
namespace Noncomputability.Switching
open Sharing

def Hash (b : ℕ) :=
  {f : Word b →ₗ[ZMod 2] Word (b/2) // Function.Surjective f}

instance hashFintype (b : ℕ) : Fintype (Hash b) :=
  Fintype.ofInjective (fun h : Hash b => (h.val : Word b → Word (b/2)))
    (fun _ _ eq => Subtype.ext (LinearMap.ext (congrFun eq)))

def Hash.map {b : ℕ} (h : Hash b) : Word b →+ Word (b/2) :=
  h.val.toAddMonoidHom

end Noncomputability.Switching
end
end

/- Noncomputability.ReportModel -/
section
/-! # Preassigned raw and hashed observations on empty ports -/
noncomputable section
namespace Noncomputability.Switching
open Graph Sharing Finset
open scoped Classical

/-- Sample the fair mask, upgraded ports, report types and hashes
before activating any of the eligible ports. -/
abbrev Assignment (b n : ℕ) :=
  Finset (Fin n × Site) × Finset (Fin n) × (Fin n → Bool) × (Fin n → Hash b)

variable {b n : ℕ}

def assignmentMass (up : Law n (3/5)) (t : Assignment b n) : ℝ :=
  up.mass t.2.1 / Fintype.card (Finset (Fin n × Site)) /
    Fintype.card (Fin n → Bool) / Fintype.card (Fin n → Hash b)

/-- True denotes raw, false denotes hashed. Only empty ports are eligible. -/
def assigned (a : Bool) (t : Assignment b n) : Finset (Fin n) :=
  univ.filter fun i => i ∉ t.2.1 ∧ (∀ j, (i,j) ∉ t.1) ∧ t.2.2.1 i = a

def reportWidth (t : Assignment b n) (i : Fin n) : ℕ :=
  if i ∈ assigned true t then b else if i ∈ assigned false t then b/2 else 0

def withWidth {a d : ℕ} (f : Word b →+ Word a) (h : a = d) : Word b →+ Word d :=
  h ▸ f

def reportMap (t : Assignment b n) (i : Fin n) :
    Word b →+ Word (reportWidth t i) :=
  if h : i ∈ assigned true t then
    withWidth (AddMonoidHom.id _) (by simp [reportWidth, h])
  else if g : i ∈ assigned false t then
    withWidth (t.2.2.2 i).map (by simp [reportWidth, h, g])
  else 0

def meanFraction (p : ℝ) : ℝ :=
  p*(2:ℝ)^(-60 : ℤ)/5 + p*(2:ℝ)^(-60 : ℤ)/5/2

end Noncomputability.Switching
end
end

/- Noncomputability.ControlModel -/
section
/-! # Control bases and quotient observations on one binary word -/
noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair

/-- The same basis change acts on all bits of a control register. -/
def walsh (r : ℕ) : Matrix (Word r) (Word r) ℂ := fun x y =>
  (Real.sqrt ((Fintype.card (Word r) : ℝ)⁻¹) : ℂ) * RealPauli.sign (Survival.dot x y)

variable {r : ℕ}

def common (L : Fin 5 → Change (Word r)) (U : Submodule (ZMod 2) (Word r)) :=
  ⨅ k, U.comap (L k).toLinearMap

open scoped Classical in
/-- The quotient measurement groups every coset into a single outcome. -/
def quotientH (U : Submodule (ZMod 2) (Word r)) (p : Word r → ℝ) : ℝ :=
  -(∑ y : Word r ⧸ U, QIT.xlog2 (∑ x, if U.mkQ x = y then p x else 0))

end Noncomputability.Control
end
end

/- Noncomputability.DoublingModel -/
section
/-! # Entropic doubling on a finite binary vector space -/
noncomputable section
namespace Noncomputability.Control
open Sharing

def bits {A : Type} [Fintype A] (p : A → ℝ) : ℝ :=
  -(∑ x, QIT.xlog2 (p x))

/-- Sum of two independent words of the same law. -/
def selfSum {r : ℕ} (p : Word r → ℝ) (s : Word r) : ℝ :=
  ∑ x, p x * p (s - x)

def growth {r : ℕ} (p : Word r → ℝ) : ℝ :=
  bits (selfSum p) - bits p

end Noncomputability.Control
end
end

/- Noncomputability.CopiesModel -/
section
/-! # Two conditionally independent copies with the same sum -/
noncomputable section
namespace Noncomputability.Control
open Sharing

/-- Law of an observable, with zero mass permitted on any fiber. -/
def law {A B : Type} [Fintype A] [DecidableEq B] (p : A → ℝ) (f : A → B) (b : B) : ℝ :=
  ∑ a, if f a = b then p a else 0

variable {r : ℕ}

abbrev Trial (r : ℕ) := Word r × Word r × Word r

/-- Draw W, then draw X₁ and X₂ independently given W. Set Zᵢ = W − Xᵢ. -/
def copies (q : Word r → ℝ) (p : Word r → Word r → ℝ) (t : Trial r) : ℝ :=
  q t.1 * (p t.1 t.2.1 * p t.1 t.2.2)

def crossA (t : Trial r) : Word r × Word r := (t.2.1, t.1 - t.2.2)
def crossB (t : Trial r) : Word r × Word r := (t.2.2, t.1 - t.2.1)
def sharedSum (t : Trial r) : Word r := t.2.1 + (t.1 - t.2.2)

def xLaw (q : Word r → ℝ) (p : Word r → Word r → ℝ) (x : Word r) : ℝ :=
  ∑ w, q w * p w x

def zLaw (q : Word r → ℝ) (p : Word r → Word r → ℝ) (z : Word r) : ℝ :=
  ∑ w, q w * p w (w - z)

end Noncomputability.Control
end
end

/- Noncomputability.SampleModel -/
section
/-! # The classical sampling experiment of Appendix A -/
noncomputable section
namespace Noncomputability.Sampling
open Control Switching Survival Finset
open scoped Classical

variable {b n : ℕ}

/-- Preassign a hash even at a port that reports nothing or reports a raw word. -/
abbrev Draw (b : ℕ) := Option Bool × Hash b

def drawMass (a u : ℝ) (z : Draw b) : ℝ :=
  (match z.1 with
    | none => 1-a-u
    | some true => a
    | some false => u) / (Fintype.card (Hash b) : ℝ)

def draw (t : Assignment b n) (S : Finset (Fin n)) (i : Fin n) : Draw b :=
  (if i ∈ S ∧ i ∈ assigned (t.2.2.1 i) t then some (t.2.2.1 i) else none, t.2.2.2 i)

/-- Each observed value is stored in the corresponding component, with
the unused component fixed. All sampling choices are public. -/
def message (z : Fin n → Draw b) (x : Rows b n) (i : Fin n) :
    Sharing.Word b × Sharing.Word (b/2) :=
  (if (z i).1 = some true then x i else 0,
   if (z i).1 = some false then (z i).2.map (x i) else 0)

def tuple (S : Finset (Fin n)) (y : Rows b n) : Rows b S.card :=
  fun j => y (S.equivFin.symm j).val

/-- Conditional Shannon entropy in bits. -/
def given {Ω I J : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (q : Ω → ℝ) (f : Ω → I) (g : Ω → J) : ℝ :=
  bits (law q (fun ω => (g ω,f ω))) - bits (law q g)

def score (q : Rows b n × Rows b n → ℝ) (p : ℝ) (z : Fin n → Draw b) : ℝ :=
  ∑ S : Finset (Fin n), (∏ j, if j ∈ S then p else 1-p) *
    ((b : ℝ) * S.card - given q (tuple S ∘ Prod.snd) (message z ∘ Prod.fst))

/-- The three entropy hypotheses of the sampling lemma on the same pair
of arrays, with a common error bound. -/
def Tests (q : Rows b n × Rows b n → ℝ) (a u p err : ℝ) : Prop :=
  (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω) = 1 ∧
  (n : ℝ)*b - bits (law q Prod.fst) ≤ err ∧
  (n : ℝ)*b - bits (law q Prod.snd) ≤ err ∧
  p*(a+u/2)*n*b - (∑ z : Fin n → Draw b, (∏ i, drawMass a u (z i)) * score q p z) ≤ err

end Noncomputability.Sampling
end
end

/- Noncomputability.AdaptiveModel -/
section
/-! # A single matching for all data-dependent sets -/
noncomputable section
namespace Noncomputability.Sampling
open Control Survival Finset

variable {b n : ℕ}

/-- Padding at omitted positions is harmless since the sets themselves
are conditioned upon in both entropies. -/
def retain (x : Rows b n) (T : Finset (Fin n)) : Rows b n :=
  fun i => if i ∈ T then x i else 0

/-- The permutation depends on the two arrays alone. The extension can
use extra randomness to choose a set after seeing both arrays. No
description of the permutation is supplied in the conditioning data. -/
def Matched (q : Rows b n × Rows b n → ℝ) (cost : ℝ) : Prop :=
  ∃ π : Rows b n × Rows b n → Equiv.Perm (Fin n),
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (z : Ω → Rows b n × Rows b n)
    (_ : ∀ ω, 0 ≤ w ω) (_ : ∑ ω, w ω = 1) (_ : law w z = q)
    (S : Ω → Finset (Fin n)),
    let T := fun ω => (S ω).image (π (z ω)).symm
    let X := fun ω => retain (z ω).1 (T ω)
    let Y := fun ω => retain (z ω).2 (S ω)
    given w X (fun ω => (Y ω,T ω,S ω)) + given w Y (fun ω => (X ω,T ω,S ω)) ≤ cost

/-- Appendix A with one absolute constant across all sampling rates,
array lengths and even symbol widths. -/
def Adaptive (K : ℝ) : Prop :=
  ∀ {b n : ℕ} (q : Rows b n × Rows b n → ℝ) (a u p err : ℝ), 2 ∣ b →
    0 ≤ a → 0 < u → a + u ≤ 1 → 0 < p → p < 1 → (n : ℝ) ≤ err →
    Tests q a u p err → Matched q (K * err / (u * min p (1-p)))

end Noncomputability.Sampling
end
end

/- Noncomputability.PredictionModel -/
section
/-! # Prediction before collision repair in Appendix A -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Finset

abbrev Arrays (b n : ℕ) := Rows b n × Rows b n
abbrev Routing (b n : ℕ) := Arrays b n → Fin n → Fin n

variable {b n : ℕ}

def sources (j : Fin n → Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => j i ∈ S

/-- Add one fresh independent fair subset. -/
def fresh {Ω : Type} (w : Ω → ℝ) (n : ℕ) (t : Ω × Finset (Fin n)) :=
  w t.1 / Fintype.card (Finset (Fin n))

/-- Equation (A5). The predictor knows the second sample and its index
set. It receives neither the routing map nor its preimage set. -/
def Predicts (q : Arrays b n → ℝ) (j : Routing b n) (cost : ℝ) : Prop :=
  given (fresh q n)
    (fun t => retain t.1.1 (sources (j t.1) t.2))
    (fun t => (retain t.1.2 t.2,t.2)) ≤ cost

/-- The same map and a sample that may depend on both arrays and any
additional finite randomness. -/
def Flexible (q : Arrays b n → ℝ) (j : Routing b n) (cost : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (z : Ω → Arrays b n)
    (_ : ∀ ω, 0 ≤ w ω) (_ : ∑ ω, w ω = 1) (_ : law w z = q)
    (S : Ω → Finset (Fin n)),
    given w (fun ω => retain (z ω).1 (sources (j (z ω)) (S ω)))
      (fun ω => (retain (z ω).2 (S ω),S ω)) ≤ cost

/-- The part of the sampling lemma up to (A5). -/
def UniformPrediction (K : ℝ) : Prop :=
  ∀ {b n : ℕ} (q : Arrays b n → ℝ) (a u p err : ℝ), 2 ∣ b →
    0 ≤ a → 0 < u → a + u ≤ 1 → 0 < p → p < 1 → (n : ℝ) ≤ err →
    Tests q a u p err → ∃ j : Routing b n, Predicts q j (K * err / (u * min p (1-p)))

end Noncomputability.Sampling
end
end

/- Noncomputability.MembershipModel -/
section
/-! # The three tests for a single membership bit in Appendix A -/

noncomputable section
namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

variable {n : ℕ}

/-- The real-valued indicator of disagreement. -/
def miss (x y : Bool) : ℝ := if x = y then 0 else 1

/-- Count a pair only once if multiple identities fail. -/
def bad (f : Finset (Fin n) → Bool) (S T : Finset (Fin n)) : ℝ :=
  if f (S ∆ T) = (f S ^^ f T) ∧ f (S ∩ T) = (f S && f T) ∧ f Sᶜ = !(f S)
  then 0 else 1

def errors (f : Finset (Fin n) → Bool) : ℝ := ∑ S, ∑ T, bad f S T

def shifts (f : Finset (Fin n) → Bool) (X : Finset (Fin n)) : ℝ :=
  ∑ S, miss (f S) (f (S ∆ X))

def misses (f : Finset (Fin n) → Bool) (i : Fin n) : ℝ :=
  ∑ S, miss (f S) (decide (i ∈ S))

end Noncomputability.Sampling
end
end

/- Noncomputability.HitModel -/
section
/-! # Hit functions before removing the revealed part of the first array -/
noncomputable section
namespace Noncomputability.Sampling
open Survival Finset

abbrev Hit (b n : ℕ) := Arrays b n → Fin n → Finset (Fin n) → Bool

variable {b n : ℕ}

/-- Only hits at unrevealed positions contribute. -/
def hits (A : Finset (Fin n)) (f : Hit b n) (z : Arrays b n) (S : Finset (Fin n)) :=
  Aᶜ.filter fun i => f z i S

/-- Expected number of failed tests, measured in symbol bits. -/
def testCost (q : Arrays b n → ℝ) (A : Finset (Fin n)) (f : Hit b n) : ℝ :=
  ∑ z, q z * ∑ i ∈ Aᶜ, (b : ℝ) * (errors (f z i) / (Fintype.card (Finset (Fin n)) : ℝ)^2)

/-- The score at a fixed revealed set A. The three terms are residual
dependence, entropy of the hit tuple and the cost of coordinate selection.
The fresh set is independent of the input. -/
def hitCost (q : Arrays b n → ℝ) (A : Finset (Fin n)) (f : Hit b n) : ℝ :=
  let w := fresh q n
  let Z := fun t : Arrays b n × Finset (Fin n) => (retain t.1.2 t.2,t.2)
  let left := fun t : Arrays b n × Finset (Fin n) => retain t.1.1 A
  let right := fun t : Arrays b n × Finset (Fin n) => retain t.1.1 Aᶜ
  let part := fun t : Arrays b n × Finset (Fin n) => retain t.1.1 (hits A f t.1 t.2)
  given w left Z + given w right Z - given w (fun t => (left t,right t)) Z +
    given w part (fun t => (Z t,left t)) + 7 * testCost q A f

/-- Target for the sampling and hashing estimates before choosing the
revealed set and assigning each symbol a single position. -/
def HitEstimate (K : ℝ) : Prop :=
  ∀ {b n : ℕ} (q : Arrays b n → ℝ) (a u p err : ℝ), 2 ∣ b →
    0 ≤ a → 0 < u → a + u ≤ 1 → 0 < p → p < 1 → (n : ℝ) ≤ err →
    Tests q a u p err → ∃ f : Finset (Fin n) → Hit b n,
      (∑ A, hitCost q A (f A)) ≤ (Fintype.card (Finset (Fin n)) : ℝ) *
        (K * err / (u * min p (1-p)))

end Noncomputability.Sampling
end
end

/- Noncomputability.CellModel -/
section
/-! # Unions of the four cells of two independent samples -/
noncomputable section
namespace Noncomputability.Sampling
open Finset

abbrev Pattern := Bool → Bool → Bool

def cell {n : ℕ} (c : Pattern) (S T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => c (decide (i ∈ S)) (decide (i ∈ T))

def apart (c d : Pattern) : Prop :=
  ∀ x y, c x y = true → d x y ≠ true

def bit (x : Bool) : ℝ := if x then 1 else 0

def parts (C : Fin 4 → Pattern) : Prop :=
  (∀ x y, (∑ i, bit (C i x y)) = 1) ∧ ∀ i j, i ≠ j → apart (C i) (C j)

def badPart (g : Pattern → Bool) (C : Fin 4 → Pattern) : ℝ :=
  if (∑ i, bit (g (C i))) = 1 then 0 else 1

def badCells (g : Pattern → Bool) : ℝ :=
  if g (fun x y => x ^^ y) = (g (fun x _ => x) ^^ g (fun _ y => y)) ∧
      g (fun x y => x && y) = (g (fun x _ => x) && g (fun _ y => y)) ∧
      g (fun x _ => !x) = !(g (fun x _ => x))
  then 0 else 1

end Noncomputability.Sampling
end
end

/- Noncomputability.CellLawModel -/
section
/-! # Accounting for the revealed set and two independent uniform samples -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Finset

abbrev Masks (n : ℕ) := Finset (Fin n)
abbrev Frame (n : ℕ) := Masks n × Masks n × Masks n
abbrev CellTrial (b n : ℕ) := Frame n × Arrays b n × Fin n

variable {b n : ℕ}

def sample (c : Pattern) (t : Frame n) := cell c t.2.1 t.2.2

def budget (b : ℕ) (c : Pattern) (t : Frame n) : ℝ :=
  ((sample c t).card : ℝ) * b / 2

/-- Sum over the three masks without normalization. Each unrevealed
position receives b times the probability of the array pair. -/
def trialMass (q : Arrays b n → ℝ) (r : CellTrial b n) : ℝ :=
  if r.2.2 ∈ r.1.1 then 0 else q r.2.1 * b

def trialHit (f : Masks n → Hit b n) (r : CellTrial b n) (c : Pattern) : Bool :=
  f r.1.1 r.2.1 r.2.2 (sample c r.1)

def found (f : Masks n → Hit b n) (c : Pattern) (t : Frame n) (z : Arrays b n) :=
  hits t.1 (f t.1) z (sample c t)

def volume (q : Arrays b n → ℝ) (U : Arrays b n → Masks n) : ℝ :=
  ∑ z, q z * (((U z).card : ℝ) * b)

def observedCost (q : Arrays b n → ℝ) (c : Pattern) (t : Frame n) :=
  given q (fun z => retain z.2 (sample c t)) (fun z => retain z.1 t.1)

def foundCost (q : Arrays b n → ℝ) (f : Masks n → Hit b n) (c : Pattern) (t : Frame n) :=
  given q (fun z => retain z.1 (found f c t z))
    (fun z => (retain z.1 t.1, retain z.2 (sample c t)))

/-- The residual dependence between the two parts of the first array,
conditional on the independent uniform sample of the second. -/
def splitCost (q : Arrays b n → ℝ) (A : Masks n) : ℝ :=
  let w := fresh q n
  let Z := fun t : Arrays b n × Masks n => (retain t.1.2 t.2,t.2)
  let left := fun t : Arrays b n × Masks n => retain t.1.1 A
  let right := fun t : Arrays b n × Masks n => retain t.1.1 Aᶜ
  given w left Z + given w right Z - given w (fun t => (left t,right t)) Z

/-- Averaged entropy and hit-count estimates. Each pattern chooses a
union of the four membership cells, including the empty and full unions. -/
def CellBounds (q : Arrays b n → ℝ) (f : Masks n → Hit b n) (L : ℝ) : Prop :=
  (∑ A, splitCost q A) ≤ Fintype.card (Masks n) * L ∧
  ∀ c : Pattern,
    |(∑ t, observedCost q c t) - ∑ t : Frame n, budget b c t| ≤ Fintype.card (Frame n) * L ∧
    (∑ t : Frame n, budget b c t) - Fintype.card (Frame n) * L ≤
      ∑ t, volume q (found f c t) ∧
    (∑ t, foundCost q f c t) ≤ Fintype.card (Frame n) * L

end Noncomputability.Sampling
end
end

/- Noncomputability.PointLossModel -/
section
/-! # Pointwise conditional log loss for the hash test -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical

/-- Conditional probabilities on a finite alphabet. Null rows are
assigned zero throughout and never sampled with positive mass. -/
def conditionalMass {Ω I W : Type} [Fintype Ω] [DecidableEq I] [DecidableEq W]
    (w : Ω → ℝ) (X : Ω → I) (Z : Ω → W) (z : W) (x : I) : ℝ :=
  law w (fun u => (Z u,X u)) (z,x) / law w Z z

def pointLoss {Ω I W : Type} [Fintype Ω] [DecidableEq I] [DecidableEq W]
    (w : Ω → ℝ) (X : Ω → I) (Z : Ω → W) (u : Ω) : ℝ :=
  -QIT.log2 (conditionalMass w X Z (Z u) (X u))

variable {b n : ℕ}

def symbolLoss (q : Arrays b n → ℝ) (A S : Masks n) (i : Fin n) (z : Arrays b n) : ℝ :=
  pointLoss q (fun u => u.1 i) (fun u => (retain u.1 A,retain u.2 S)) z

def likely (q : Arrays b n → ℝ) (A : Masks n) : Hit b n :=
  fun z i S => decide (symbolLoss q A S i z ≤ (b : ℝ)/2)

def spread (q : Arrays b n → ℝ) (A S : Masks n) : ℝ :=
  ∑ z, q z * ∑ i ∈ Aᶜ, |symbolLoss q A S i z - (b : ℝ) * (1 - bit (likely q A z i S))|

end Noncomputability.Sampling
end
end

/- Noncomputability.RareModel -/
section
/-! # Conditional sparsity of selected positions -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical

/-- At each value of the record, the mass selecting a given position
is at most δ times the mass of the record. No division by the mass of
a possibly empty record is needed. -/
def Rare {Ω D : Type} [Fintype Ω] {n : ℕ} (w : Ω → ℝ) (R : Ω → D)
    (I : Ω → Masks n) (δ : ℝ) : Prop :=
  ∀ (i : Fin n) (d : D),
    (∑ t ∈ univ.filter (fun t => R t = d ∧ i ∈ I t), w t) ≤
      δ * (∑ t ∈ univ.filter (fun t => R t = d), w t)

end Noncomputability.Sampling
end

/- Noncomputability.NominationModel -/
section
/-! # Public choices and records for the two stages of symbol recovery -/

noncomputable section
namespace Noncomputability.Sampling.Nomination
open Finset
open scoped Classical

/-- A port either abstains, with a specified observation, or nominates
one physical counterpart. A nomination always carries a full symbol.
As in Draw, none means absent, false hashed, and true full. -/
abbrev Port (n : ℕ) := Option Bool ⊕ Fin n

/-- The base data include the arrays, matching and hash tables. -/
abbrev Trial (D : Type) (n : ℕ) := D × (Fin n → Port n) × (Fin n → Port n)

/-- Only pairs allowed by both lists may execute. -/
structure Graph (n Δ : ℕ) where
  first : Fin n → Masks n
  second : Fin n → Masks n
  first_degree : ∀ i, (first i).card ≤ Δ
  second_degree : ∀ j, (second j).card ≤ Δ

variable {D : Type} {n Δ : ℕ}

def width : Port n → Option Bool := Sum.elim id (fun _ => some true)

/-- Local weights need not be the same from one port to the next. -/
structure Bounds (p : Fin n → Port n → ℝ) (q κ : ℝ) : Prop where
  nonneg : ∀ i x, 0 ≤ p i x
  nominate : ∀ i j, p i (.inr j) ≤ q
  full : ∀ i, κ/2 ≤ p i (.inl (some true))
  absent : ∀ i, κ ≤ p i (.inl none)

def mass (base : D → ℝ) (p r : Fin n → Port n → ℝ) (t : Trial D n) : ℝ :=
  base t.1 * ((∏ i, p i (t.2.1 i)) * ∏ j, r j (t.2.2 j))

def executes (G : Graph n Δ) (t : Trial D n) (i j : Fin n) : Prop :=
  j ∈ G.first i ∧ i ∈ G.second j ∧ t.2.1 i = .inr j ∧ t.2.2 j = .inr i

def erasedX (G : Graph n Δ) (t : Trial D n) : Masks n :=
  univ.filter fun i => ∃ j, executes G t i j

def erasedY (G : Graph n Δ) (t : Trial D n) : Masks n :=
  univ.filter fun j => ∃ i, executes G t i j

/-- To recover first symbols, record the original first widths and
the second widths remaining after all executions. -/
def recordX (G : Graph n Δ) (t : Trial D n) :=
  (t.1, fun i => width (t.2.1 i), fun j => if j ∈ erasedY G t then none else width (t.2.2 j))

/-- To recover second symbols, record both original lists of widths. -/
def recordY (t : Trial D n) :=
  (t.1, fun i => width (t.2.1 i), fun j => width (t.2.2 j))

end Noncomputability.Sampling.Nomination
end
end

/- Noncomputability.RepairModel -/
section
/-!
# Matchings, widths and measured tests (Sections VI–VII)

A matching sends first ports to second ports. In a typed matching the
permutation used to evaluate a word goes from second ports to first ports.
As in `PermutationTest`, the block has `n + 1` sites.
-/

namespace Noncomputability.Repair
open PermutationTest
noncomputable section

abbrev Port (n : ℕ) (V : Type) := Site n × V
abbrev Matching (n : ℕ) (V : Type) := Equiv.Perm (Port n V)

variable {n : ℕ} {V : Type}

/-- The inverse of this matching acts by `σ` on each fiber. -/
def typed (σ : V → Perm n) : Matching n V where
  toFun i := ((σ i.2).symm i.1, i.2)
  invFun i := (σ i.2 i.1, i.2)
  left_inv i := Prod.ext ((σ i.2).apply_symm_apply i.1) rfl
  right_inv i := Prod.ext ((σ i.2).symm_apply_apply i.1) rfl

/-- Correctly typed edges are left untouched. -/
def Repairs (π : Matching n V) (σ : V → Perm n) : Prop :=
  ∀ i, (π i).2 = i.2 → typed σ i = π i

def mismatches [Fintype V] [DecidableEq V] (π : Matching n V) : ℕ :=
  (Finset.univ.filter fun i ↦ (π i).2 ≠ i.2).card

/-! ### Widths in units of one symbol -/

def jointWidth (x y : ℝ) : ℝ := x + y - x * y

def firstWidth (x a d : ℝ) : ℝ := x - a * d

def secondWidth (p d : ℝ) : ℝ := p * (1 - d)

/-- Cost of restoring the second readout, followed by the first.
Here `x` is the first width before deletion and `d,e` are the two rates. -/
def deletionCost (x a p d e : ℝ) : ℝ :=
  p * e * (1 - firstWidth x a d) + a * d * (1 - p)

def Tdel [Fintype V] (x a p : ℝ) (δ : V → ℝ) : ℝ :=
  ∑ s, (jointWidth x p - jointWidth (firstWidth x a (δ s)) (secondWidth p (δ s)))

def totalCost [Fintype V] (x a p : ℝ) (δ : V → ℝ) (π : Matching n V) : ℝ :=
  ∑ i, deletionCost x a p (δ i.2) (δ (π i).2)

/-- The manuscript numbers its types starting at one. -/
def rate {k : ℕ} (p : ℝ) (s : Fin k) : ℝ := p ^ 3 * (s.val + 1 : ℝ) / k

/-! ### The measured fixed-point test -/

def fixed (σ : V → Perm n) (i : Port n V) : Bool := decide (σ i.2 i.1 = i.1)

variable (T : PermutationTest) (reps : Fin T.queries → Option V)

/-- Repeated representatives are measured once. Empty words need no measurement. -/
def repSet [DecidableEq V] : Finset V :=
  Finset.univ.biUnion fun j ↦ (reps j).toFinset

def readBits (E : Port n V → Bool) (v : Site n) (j : Fin T.queries) : Bool :=
  (reps j).elim true fun s ↦ E (v,s)

def rejection (E : Port n V → Bool) : ℝ :=
  1 - (∑ v : Site n, (T.table (readBits T reps E v) : ℝ)) / (n + 1 : ℝ)

/-- Positions on which the first array reports a one and the second reports a zero. -/
def extra (U : Finset V) (E F : Port n V → Bool) : Finset (Port n V) :=
  (Finset.univ ×ˢ U).filter fun i ↦ E i = true ∧ F i = false

def meanExtra (U : Finset V) (E F : Port n V → Bool) : ℝ :=
  ((extra U E F).card : ℝ) / (n + 1 : ℝ)

end
end Noncomputability.Repair
end

/- Noncomputability.EqualityModel -/
section
/-! # Measured equality and fixed points of the same matching -/

noncomputable section
namespace Noncomputability.Sampling
open Control Finset

variable {b n : ℕ}

abbrev Rule (b n : ℕ) := Arrays b n → Equiv.Perm (Fin n)

/-- The full adaptive guarantee with its witness kept explicit. -/
def Routes (q : Arrays b n → ℝ) (π : Rule b n) (cost : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (z : Ω → Arrays b n)
    (_ : ∀ ω, 0 ≤ w ω) (_ : ∑ ω, w ω = 1) (_ : law w z = q)
    (S : Ω → Masks n),
    let T := fun ω => (S ω).image (π (z ω)).symm
    let X := fun ω => retain (z ω).1 (T ω)
    let Y := fun ω => retain (z ω).2 (S ω)
    given w X (fun ω => (Y ω,T ω,S ω)) + given w Y (fun ω => (X ω,T ω,S ω)) ≤ cost

/-- Every false positive after a type repair is in this set. -/
def movedEqual (π : Rule b n) (z : Arrays b n) : Masks n :=
  univ.filter fun i => z.1 i = z.2 i ∧ (π z).symm i ≠ i

/-- Match the arrays and control spurious equalities for that very rule. -/
def Reliable (q : Arrays b n → ℝ) (K L : ℝ) : Prop :=
  ∃ π : Rule b n, Routes q π K ∧ volume q (movedEqual π) ≤ L

end Noncomputability.Sampling
end
end

/- Noncomputability.PointEstimatesModel -/
section
/-! # Two averaged estimates before selecting any positions -/

noncomputable section
namespace Noncomputability.Sampling
open Finset

variable {b n : ℕ}

/-- Dependence between the two parts of the first array given a fixed
sample of the second. -/
def dependence (q : Arrays b n → ℝ) (A C : Masks n) : ℝ :=
  let X := fun z : Arrays b n => retain z.1 A
  let U := fun z : Arrays b n => retain z.1 Aᶜ
  let Y := fun z : Arrays b n => retain z.2 C
  given q X Y + given q U Y - given q (fun z => (X z,U z)) Y

/-- Only the upper bound in the first estimate of (A2) and the log-loss
bound of (A3) are required. Each mask samples independently at a rate
in {0, 1/4, 1/2, 3/4, 1}. -/
def LocalEstimates (q : Arrays b n → ℝ) (L : ℝ) : Prop :=
  ∀ c : Pattern,
    (∑ t, observedCost q c t) ≤ (∑ t : Frame n, budget b c t) + Fintype.card (Frame n) * L ∧
    (∑ t : Frame n, spread q t.1 (sample c t)) ≤ Fintype.card (Frame n) * L

/-- The remaining sampling estimates with a common absolute constant. -/
def Estimates (K : ℝ) : Prop :=
  ∀ {b n : ℕ} (q : Arrays b n → ℝ) (a u p err : ℝ), 2 ∣ b →
    0 ≤ a → 0 < u → a + u ≤ 1 → 0 < p → p < 1 → (n : ℝ) ≤ err →
    Tests q a u p err → LocalEstimates q (K * err / (u * min p (1-p)))

end Noncomputability.Sampling
end
end

/- Noncomputability.HashGapModel -/
section
/-! # Entropy excess of a uniform surjective linear hash -/

noncomputable section
namespace Noncomputability.Sampling
open Control Sharing Switching Finset

variable {b n : ℕ}

def hashMean {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    (w : Ω → ℝ) (X : Ω → Word b) (Z : Ω → W) : ℝ :=
  (∑ h : Hash b, given w (fun v => h.map (X v)) Z) / (Fintype.card (Hash b) : ℝ)

/-- Entropy beyond the fair choice between revealing a symbol and
revealing nothing, summed over the positions still hidden. -/
def hashExcess (q : Arrays b n → ℝ) (A C : Masks n) : ℝ :=
  let Z := fun z : Arrays b n => (retain z.1 A,retain z.2 C)
  ∑ i ∈ Aᶜ, (hashMean q (fun z => z.1 i) Z - given q (fun z => z.1 i) Z / 2)

def HashEstimates (q : Arrays b n → ℝ) (L : ℝ) : Prop :=
  ∀ c : Pattern,
    (∑ t, observedCost q c t) ≤ (∑ t : Frame n, budget b c t) + Fintype.card (Frame n) * L ∧
    (∑ t : Frame n, hashExcess q t.1 (sample c t)) ≤ Fintype.card (Frame n) * L

def HashBounds (K : ℝ) : Prop :=
  ∀ {b n : ℕ} (q : Arrays b n → ℝ) (a u p err : ℝ), 2 ∣ b →
    0 ≤ a → 0 < u → a + u ≤ 1 → 0 < p → p < 1 → (n : ℝ) ≤ err →
    Tests q a u p err → HashEstimates q (K * err / (u * min p (1-p)))

end Noncomputability.Sampling
end
end

/- Noncomputability.ArrayHashModel -/
section
/-! # Hashing an entire array with independent uniform maps -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Sharing Switching Finset

abbrev Hashes (b n : ℕ) := Fin n → Hash b

variable {b n : ℕ}

/-- Hash each coordinate separately. -/
def hashed (h : Hashes b n) (x : Rows b n) : Rows (b/2) n := fun i => (h i).map (x i)

def arrayMean {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    (w : Ω → ℝ) (X : Ω → Rows b n) (Z : Ω → W) : ℝ :=
  (∑ h : Hashes b n, given w (fun z => hashed h (X z)) Z) / (Fintype.card (Hashes b n) : ℝ)

def revealMean {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    (w : Ω → ℝ) (X : Ω → Rows b n) (Z : Ω → W) : ℝ :=
  (∑ A : Masks n, given w (fun z => retain (X z) A) Z) / (Fintype.card (Masks n) : ℝ)

end Noncomputability.Sampling
end
end

/- Noncomputability.WholeHashModel -/
section
/-! # A single entropy test on the entire hashed array -/

noncomputable section
namespace Noncomputability.Sampling
open Control Finset

variable {b n : ℕ}

/-- Excess joint entropy of the hashed first array and the sampled
second array over the linear interpolation in sample size. -/
def arrayCost (q : Arrays b n → ℝ) (C : Masks n) : ℝ :=
  let Z := fun z : Arrays b n => retain z.2 C
  bits (law q Z) + arrayMean q Prod.fst Z - ((n : ℝ)*b + (C.card : ℝ)*b)/2

def ArrayEstimate (q : Arrays b n → ℝ) (L : ℝ) : Prop :=
  ∀ c : Pattern, (∑ t : Frame n, arrayCost q (sample c t)) ≤ Fintype.card (Frame n) * L

def ArrayBounds (K : ℝ) : Prop :=
  ∀ {b n : ℕ} (q : Arrays b n → ℝ) (a u p err : ℝ), 2 ∣ b →
    0 ≤ a → 0 < u → a + u ≤ 1 → 0 < p → p < 1 → (n : ℝ) ≤ err →
    Tests q a u p err → ArrayEstimate q (K * err / (u * min p (1-p)))

end Noncomputability.Sampling
end
end

/- Noncomputability.RateModel -/
section
/-! # Product sampling of the second array and the public draws -/

noncomputable section
namespace Noncomputability.Sampling
open Finset

variable {b n : ℕ}

def maskMass (p : ℝ) (S : Masks n) : ℝ := ∏ i, if i ∈ S then p else 1-p

def modeMass (a u : ℝ) (k : Option Bool) : ℝ :=
  match k with
  | none => 1-a-u
  | some true => a
  | some false => u

def modeLaw (a u : ℝ) (k : Fin n → Option Bool) : ℝ := ∏ i, modeMass a u (k i)

def withHash (k : Fin n → Option Bool) (h : Hashes b n) (i : Fin n) : Draw b :=
  (k i,h i)

def activeMask (k : Fin n → Option Bool) : Masks n := univ.filter fun i => (k i).isSome

def rawMask (k : Fin n → Option Bool) : Masks n := univ.filter fun i => k i = some true

def drawLaw (a u : ℝ) (d : Fin n → Draw b) : ℝ := ∏ i, drawMass a u (d i)

end Noncomputability.Sampling
end
end

/- Noncomputability.RestorationModel -/
section
/-! # Restoring marked readouts after independent deletions -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Switching Finset

variable {b n : ℕ}

/-- Number of missing bits in a word, given the public draw and its value. -/
def missing (b : ℕ) (d : Draw b) : ℕ :=
  match d.1 with
  | none => b
  | some true => 0
  | some false => b - b/2

/-- Readouts expose at least the specified full or hashed words.
The label can contain additional classical information. -/
def ReadsDraw {Ω W : Type} (X : Ω → Rows b n) (d : Ω → Fin n → Draw b)
    (Z : Ω → W) : Prop :=
  ∀ s t, Z s = Z t → d s = d t ∧ message (d s) (X s) = message (d t) (X t)

/-- The selected sample to be restored is padded by zero. The sampled
set of survivors is independent of the original data and all labels. -/
def restoreLoss {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    (w : Ω → ℝ) (r : ℝ) (Y : Ω → Rows b n) (Z : Ω → W) : ℝ :=
  ∑ I : Masks n, maskMass (1-r) I * given w Y (fun z => (retain (Y z) I,Z z))

def missingCost {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (d : Ω → Fin n → Draw b)
    (A : Ω → Masks n) : ℝ :=
  ∑ z, w z * ∑ i ∈ A z, (missing b (d z i) : ℝ)

end Noncomputability.Sampling
end
end

/- Noncomputability.SequentialModel -/
section
/-! # Sequential prediction of an array with side information -/

noncomputable section
namespace Noncomputability.Sampling
open Survival Finset

/-- Log loss for the next symbol given the side information and all
earlier symbols in index order. -/
def seqLoss {Ω W : Type} [Fintype Ω] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (Z : Ω → Rows b n) (U : Ω → W) (t : Ω) (i : Fin n) : ℝ :=
  pointLoss w (fun s => Z s i) (fun s => (U s, retain (Z s) (Iio i))) t

end Noncomputability.Sampling
end
end

/- Noncomputability.ClassReadModel -/
section
/-! # Matched symbol classes and the selection estimate in Appendix B -/

noncomputable section
namespace Noncomputability.Sampling
open Control Survival Finset
open scoped Classical
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {Ω H C W : Type} {b n : ℕ}

/-- The two directions of (B1) on this particular extension of the array law. -/
def Partners [Fintype Ω] (w : Ω → ℝ) (X Y : Ω → Rows b n)
    (σ : Ω → Equiv.Perm (Fin n)) (K : ℝ) : Prop :=
  ∀ A : Ω → Masks n,
    let B := fun t => (A t).image (σ t)
    let x := fun t => retain (X t) (A t)
    let y := fun t => retain (Y t) (B t)
    given w x (fun t => (y t,A t,B t)) ≤ K ∧ given w y (fun t => (x t,A t,B t)) ≤ K

/-- Tables h and labels c specify the two index sets and the draws on the
partner side. U reveals the labels, tables and partner observations. It can
also reveal information from outside the class, including both outside arrays.
A draw outside the class can always be set to the empty report. -/
structure ClassRead (X Y : Ω → Rows b n) (σ : Ω → Equiv.Perm (Fin n))
    (h : Ω → H) (c : Ω → C) (J : Ω → Masks n) (d : Ω → Fin n → Draw b)
    (U : Ω → W) : Prop where
  labels : ∀ s t, h s = h t → c s = c t →
    J s = J t ∧ (J s).image (σ s) = (J t).image (σ t) ∧ d s = d t
  read : ∀ s t, U s = U t →
    h s = h t ∧ c s = c t ∧ message (d s) (Y s) = message (d t) (Y t)
  outside : ∀ s t, h s = h t → c s = c t →
    retain (X s) (J s)ᶜ = retain (X t) (J t)ᶜ →
    retain (Y s) ((J s).image (σ s))ᶜ = retain (Y t) ((J t).image (σ t))ᶜ →
    message (d s) (Y s) = message (d t) (Y t) → U s = U t

/-- The symbols and target lengths are padded with zeros off the class. -/
def classRow (X : Ω → Rows b n) (J : Ω → Masks n) (t : Ω) := retain (X t) (J t)

def budgetAt (σ : Ω → Equiv.Perm (Fin n)) (J : Ω → Masks n)
    (d : Ω → Fin n → Draw b) (t : Ω) (i : Fin n) : ℝ :=
  if i ∈ J t then (missing b (d t (σ t i)) : ℝ) else 0

def selectedMean [Fintype Ω] (w : Ω → ℝ) (I : Ω → Masks n) (f : Ω → Fin n → ℝ) :=
  ∑ t, w t * ∑ i ∈ I t, f t i

/-- Only the deficit of the predicted side given the tables is needed.
The cost of recording the two index sets is at most 2n bits. -/
def deviationCost [Fintype Ω] [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
    (w : Ω → ℝ) (X : Ω → Rows b n) (K : ℝ) (h : Ω → H) (c : Ω → C) :=
  K + 2 * ((n : ℝ)*b - given w X h + bits (law w c) + 2*n + K)

end Noncomputability.Sampling
end
end

/- Noncomputability.RecoveryModel -/
section
/-! # The two arrays and their public observations before and after erasure -/

noncomputable section
namespace Noncomputability.Sampling.Nomination
open Control Survival Switching Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

abbrev Widths (n : ℕ) := Fin n → Option Bool
abbrev Tables (b n : ℕ) := (Fin n → Hash b) × (Fin n → Hash b)
abbrev Flags (n : ℕ) := (Fin n → Port n) × (Fin n → Port n)
variable {D : Type} {b n Δ : ℕ}

def whole (a : Widths n) : Masks n := univ.filter fun i => a i = some true

def draws (a : Widths n) (h : Fin n → Hash b) (i : Fin n) : Draw b := (a i,h i)

def post (a : Widths n) (I : Masks n) : Widths n := fun i => if i ∈ I then none else a i

def firstW (t : Trial D n) : Widths n := fun i => width (t.2.1 i)
def secondW (t : Trial D n) : Widths n := fun j => width (t.2.2 j)

def erasedPair (G : Graph n Δ) (X Y : D → Rows b n) (t : Trial D n) :=
  (retain (X t.1) (erasedX G t),retain (Y t.1) (erasedY G t))

/-- O, F and the public tables in (B3). F lists physical ports, with no pairing. -/
def ordinary (G : Graph n Δ) (X Y : D → Rows b n) (h : D → Tables b n) (t : Trial D n) :=
  (t.2,h t.1,
    message (draws (post (firstW t) (erasedX G t)) (h t.1).1) (X t.1),
    message (draws (post (secondW t) (erasedY G t)) (h t.1).2) (Y t.1))

/-- Width in units of the full symbol. -/
def fraction : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => 1/2

/-- Each executed comparison has one erased port on each side.
Subtract the overlap once at each touched vertex, also on a double hit. -/
def touchedLoss (a c : Widths n) (I J : Masks n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  2*(I.card : ℝ) -
    ∑ i ∈ I ∪ J.image σ.symm, fraction (a i) * fraction (c (σ i))

def erasedWidth (G : Graph n Δ) (σ : D → Equiv.Perm (Fin n)) (t : Trial D n) : ℝ :=
  touchedLoss (firstW t) (secondW t) (erasedX G t) (erasedY G t) (σ t.1)

/-- Bits missing on the partners of the selected positions, in source order. -/
def stageBits (b : ℕ) (σ : Equiv.Perm (Fin n)) (a c : Widths n) (I : Masks n)
    (h : Fin n → Hash b) : ℝ :=
  ∑ i ∈ I, if i ∈ whole a then (missing b (draws c h (σ i)) : ℝ) else 0

end Noncomputability.Sampling.Nomination
end
end


