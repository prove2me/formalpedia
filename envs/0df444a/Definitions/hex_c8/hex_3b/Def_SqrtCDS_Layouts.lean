-- Prove2me | Definitions.hex_c8.hex_3b.Def_SqrtCDS_Layouts
-- name    : SqrtCDS_Layouts
-- status  : Definition
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:13:21.503219+00:00
-- url     : https://prove2.me/theorems/c83b62dc-b46e-5fbd-97fd-575f3bbca250
-- title:
--   Tensor layouts, wire prices and the block obstruction
-- statement:
--   A layout places registers at sites and specifies how wires connect them. A price assigns costs to tensors on the layout. The block obstruction is the lower bound on prices used to control Walsh approximations.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L35-L39 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

-- vendor/OAI/NumberTheory/Transcendence/Tensor/Layout.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)

variable {S S' X Y Z I K : Type}

namespace Layout

@[simp, refl]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x

theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h

theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k

/-- Everything at a single site. -/
def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩

/-- Canonical layout on trivial formats. -/
def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩

def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩

def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩

/-- Rename or merge sites. -/
def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩

abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)

abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)

variable (L : Layout S X) (M : Layout S Y)

/-- A function depending only on the site `s`. -/
def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y

/-- A reindexing function that acts independently at each site. -/
def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)

/-- A pure (simple) tensor: a finite product of site-local functions
times a scalar. Includes the zero tensor. -/
def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x

/-- Restriction in the direction `T` → `U`: apply a product of site-local
linear maps to `T`. For finite formats (as intended) `∑ᶠ` is just `∑`.
Using `∑ᶠ` keeps this definition independent of choices of `Fintype`s. -/
def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)

end Layout

def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2

def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)

abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

open Classical

def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Price.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {S X : Type}

/-- Format size in bits. For empty (or infinite) types this defaults to 0. -/
def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)

structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]

attribute [instance] Wires.finE Wires.finA Wires.nonempty

namespace Wires

variable (W : Wires S)

abbrev Index := ∀ i, W.alphabet i × W.alphabet i

def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)

end Wires

variable [Dist S]

/-- Exact restriction of wires costing at most `p`. -/
def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

/-- Short sum of exact supplies; `r` is the log-cardinality budget (bits). -/
def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i

/-- Tensor price upper bound, via asymptotic supply. -/
def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/BlockSpec.lean

section

section

namespace OAI.NumberTheory.Transcendence.Tensor

/-- A saving of `δ` per copy, at precision `p` bits and entropy
budget `η` bits, for modular approximation of wires `W`.

A block consists of `H` copies of the wires. `z` is the alphabet
of tensors on this block format, with prices `price`. For each
number `k` of blocks, the approximation is a sum over some words
of length `k`. Each such word must *individually* achieve the
prescribed saving in total explicit price.

Both precision and entropy are per copy (not per block).
-/
structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹

attribute [instance] BlockDiscount.finH BlockDiscount.nonemptyH
  BlockDiscount.finI BlockDiscount.nonemptyI

/-- For fixed wires and positive saving, block discounts cannot exist
at all precisions and arbitrarily small entropies. -/
class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)

end Tensor
end Transcendence
end NumberTheory
end OAI
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifierSpec.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- A zero-one scalar. -/
def ind (P : Prop) : ℂ := if P then 1 else 0

/-- A routing kernel (zero-one relation) with controlled price.

The target supports are `P` (input) and `Q` (output); `r` means
confusability. The kernel sends ideal supports exactly and, at each
output, does not accept two distinct confusable inputs.
-/
structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

/-- Existence of a routing kernel. -/
def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

/-- Geometric amplifier with ratio `R`.

`U` is the set of input tiles and `H` the set of output copies.
We have `R` times as many tiles as output copies, each at spatial
scale `1 / R`. Thus in the price bound for the route we subtract
`w` per output copy; `ε` is our tolerance for losses. -/
structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

attribute [instance] Amplifier.finU Amplifier.finH Amplifier.nonemptyH

end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Layout/Basic.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}

variable {A : I → Type}

variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

theorem local_id : L.Local L id := fun _ _ _ => id

section

variable {L M N D}

theorem Local.comp {g : Y → Z} {f : X → Y} (hg : M.Local N g) (hf : L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)

/-- An injective local function also reflects agreement at each site. -/
theorem Local.rel_iff {f : X → Y} (h : L.Local M f) (hf : Function.Injective f)
    (s : S) (x y : X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_, fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs : L.rel s z x := by simpa using hz s
  have he : f z = f y := by
    apply M.separate
    intro t
    by_cases et : t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs

theorem Local.symm {e : X ≃ Y} (h : L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]

end

def setoid (s : S) : Setoid X := ⟨_, L.equivalence s⟩

/-- The actual index at one site: quotient by agreement there. -/
abbrev Leg (s : S) := Quotient (L.setoid s)

def coord (s : S) (x : X) : L.Leg s := Quotient.mk _ x

instance [Nonempty X] (s : S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

end Layout
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

open scoped Classical BigOperators ComplexConjugate

namespace Robust

section Energy

variable {X : Type} [Fintype X]

/-- Squared Frobenius norm. -/
def energy (T : X → ℂ) : ℝ := ∑ x, ‖T x‖ ^ 2

end Energy
end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Labels.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

attribute [instance] Label.fin Label.add

namespace Label

variable (t : Label)

end Label

/-- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

attribute [instance] Book.fin

end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

variable {R : ℕ}

/-- Four families of paths. -/
inductive Tag
  | h | v | upper | lower
  deriving DecidableEq

instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide

end Grid
end Robust
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


