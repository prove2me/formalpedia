-- Prove2me | Definitions.hex_d0.hex_d5.Def_P07BResult
-- name    : P07BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:08:03.699934+00:00
-- url     : https://prove2.me/theorems/d0d5a6ab-b46e-598a-ae26-a6a89e4723fa
-- title:
--   Adaptive parity paths for eliminating affine exceptions in fixed-width Frege transfers — model
-- statement:
--   Finite Frege patterns, guarded equivalence lines, affine restrictions over the two-element field, acyclic exceptional gates and fixed-width Boolean matrix products.
-- source:
--   P07, 20261206T132030Z.

module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace AffinePaths
open Finset
abbrev K := ZMod 2
abbrev V (n : ℕ) := K × (Fin n → K)
abbrev Dual (n : ℕ) := V n →ₗ[K] K
abbrev u (n : ℕ) : V n := (1,0)
variable {w n d e : ℕ} {X Y Z : Type}

/-- A dot is one fixed-arity connective: OR of the w pairwise ANDs. -/
inductive F (w : ℕ) (X : Type) where
  | bit (c : K)
  | var (x : X)
  | add (l r : F w X)
  | mul (l r : F w X)
  | dot (l r : Fin w → F w X)

abbrev Row (w : ℕ) (X : Type) := Fin w → F w X
abbrev Mat (w : ℕ) (X : Type) := Fin w → Row w X
abbrev Book (w : ℕ) (X : Type) := Set (F w X × F w X)
open F

def F.sz : F w X → ℕ
 | bit _ | var _ => 1
 | add a b | mul a b => 1 + a.sz + b.sz
 | dot a b => 1 + ∑ i, ((a i).sz + (b i).sz)

def F.bind (s : X → F w Y) : F w X → F w Y
 | bit b => bit b
 | var i => s i
 | add a b => add (a.bind s) (b.bind s)
 | mul a b => mul (a.bind s) (b.bind s)
 | dot a b => dot (fun i => (a i).bind s) (fun i => (b i).bind s)

def F.val (ρ : X → K) : F w X → K
 | bit b => b
 | var i => ρ i
 | add a b => a.val ρ + b.val ρ
 | mul a b => a.val ρ * b.val ρ
 | dot a b => 1 - ∏ i, (1 - (a i).val ρ * (b i).val ρ)

/-- Bounded two-premise Frege schemata, including theorems by taking
    two trivial premises. For fixed w,d this is a finite basis. -/
structure Rule (w d : ℕ) where
  l : Fin 3 → F w (Fin d)
  r : Fin 3 → F w (Fin d)
  small : ∀ i, (l i).sz ≤ d ∧ (r i).sz ≤ d
  truth : ∀ ρ, (l 0).val ρ = (r 0).val ρ → (l 1).val ρ = (r 1).val ρ →
    (l 2).val ρ = (r 2).val ρ

/-- Encoded proof length bounds both the number N of written lines and the
    formula size B per side. `save` permits reuse of a line, not an extension. -/
inductive Raw (d B : ℕ) : Book w X → ℕ → F w X → F w X → Prop where
 | given {G a b} : (a,b) ∈ G → Raw d B G 1 a b
 | refl {G} : Raw d B G 1 (bit 1) (bit 1)
 | step {G k m} (t : Rule w d) (s : Fin d → F w X) :
    ((t.l 2).bind s).sz ≤ B → ((t.r 2).bind s).sz ≤ B →
    Raw d B G k ((t.l 0).bind s) ((t.r 0).bind s) →
    Raw d B G m ((t.l 1).bind s) ((t.r 1).bind s) →
    Raw d B G (k+m+1) ((t.l 2).bind s) ((t.r 2).bind s)
 | save {G k m a b c f} : Raw d B G k a b → Raw d B (insert (a,b) G) m c f →
    Raw d B G (k+m) c f

def mm (A B : Mat w X) : Mat w X := fun i j => dot (A i) (fun k => B k j)
def mv (A : Mat w X) (v : Row w X) : Row w X := fun i => dot (A i) v

def pin (h a : F w X) := mul h (add a (bit 1))
def chooseBit (b : K) (a : F w X) := if b = 0 then bit 0 else a

def mark (x : X) (b : K) : F w X := if b = 0 then bit 0 else var x

def parity (a : V n) : List (Fin n) → F w (Fin n)
 | [] => bit a.1
 | j::js => add (mark j (a.2 j)) (parity a js)

def rep (w : ℕ) (a : V n) := parity (w:=w) a (List.finRange n)
def guard (w : ℕ) : List (V n) → F w (Fin n)
 | [] => bit 1
 | a::l => pin (guard w l) (rep w a)

/-- Guarded lines h → (a ↔ b). Beyond the input schemata these rules
    are fixed truth-functional templates (in particular `assoc` is one
    fixed-width Boolean matrix/vector template). The book contains only
    earlier lines under the SAME guard. `split` has empty books. -/
inductive Pr (d B : ℕ) : F w X → Book w X → ℕ → F w X → F w X → Prop where
 | useLine {h G a b} : (a,b) ∈ G → Pr d B h G 1 a b
 | refl {h G a} : a.sz ≤ B → Pr d B h G 1 a a
 | step {h G k m} (t : Rule w d) (s : Fin d → F w X) :
    ((t.l 2).bind s).sz ≤ B → ((t.r 2).bind s).sz ≤ B →
    Pr d B h G k ((t.l 0).bind s) ((t.r 0).bind s) →
    Pr d B h G m ((t.l 1).bind s) ((t.r 1).bind s) →
    Pr d B h G (k+m+1) ((t.l 2).bind s) ((t.r 2).bind s)
 | save {h G k m a b c f} : Pr d B h G k a b → Pr d B h (insert (a,b) G) m c f →
    Pr d B h G (k+m) c f
 | grow {h G G' k a b} : G ⊆ G' → Pr d B h G k a b → Pr d B h G' k a b
 | pad {h G k m a b} : k ≤ m → Pr d B h G k a b → Pr d B h G m a b
 | split {h a b x y k m t} : (pin h x).sz ≤ B → (pin h y).sz ≤ B →
    Pr d B h ∅ t (add x (bit 1)) y →
    Pr d B (pin h x) ∅ k a b → Pr d B (pin h y) ∅ m a b →
    Pr d B h ∅ (t+k+m+1) a b
 | sym {h G k a b} : Pr d B h G k a b → Pr d B h G (k+1) b a
 | trans {h G k m a b c} : Pr d B h G k a b → Pr d B h G m b c → Pr d B h G (k+m+1) a c
 | guardTrue {h G} : h.sz ≤ B → Pr d B h G 1 h (bit 1)
 | left {h G k p a} : Pr d B h G k (pin p a) (bit 1) → Pr d B h G (k+1) p (bit 1)
 | right {h G k p a} : Pr d B h G k (pin p a) (bit 1) → Pr d B h G (k+1) a (bit 0)
 | plusBit {h G} (x y : K) : 3 ≤ B → Pr d B h G 1 (add (bit x) (bit y)) (bit (x+y))
 | plusMark {h G} (i : X) (x y : K) : 3 ≤ B →
    Pr d B h G 1 (add (mark i x) (mark i y)) (mark i (x+y))
 | shuffle {h G k m a b c f g j} : (add (add a b) (add c f)).sz ≤ B → (add g j).sz ≤ B →
    Pr d B h G k (add a c) g → Pr d B h G m (add b f) j →
    Pr d B h G (k+m+1) (add (add a b) (add c f)) (add g j)
 | strip {h G k x y} : (add (bit 0) x).sz ≤ B → Pr d B h G k x y →
    Pr d B h G (k+1) (add (bit 0) x) y
 | sum0 {h G k m t a b c} : Pr d B h G k a (bit 0) → Pr d B h G m b (bit 0) →
    Pr d B h G t (add a b) c → Pr d B h G (k+m+t+1) c (bit 0)
 | cancel {h G k m a b c} : Pr d B h G k (add a b) c → Pr d B h G m c (bit 0) →
    Pr d B h G (k+m+1) a b
 | toggle {h G k m a b c} : (add a (bit 1)).sz ≤ B →
    Pr d B h G k (add a b) c → Pr d B h G m b (bit 1) →
    Pr d B h G (k+m+1) (add a (bit 1)) c
 | absurd {h G k a b} : a.sz ≤ B → b.sz ≤ B → Pr d B h G k (bit 1) (bit 0) →
    Pr d B h G (k+1) a b
 | mulL {h G k m a b c z} : (mul a b).sz ≤ B → Pr d B h G k a (bit z) →
    Pr d B h G m c (chooseBit z b) → Pr d B h G (k+m+1) c (mul a b)
 | mulR {h G k m a b c z} : (mul a b).sz ≤ B → Pr d B h G k b (bit z) →
    Pr d B h G m c (chooseBit z a) → Pr d B h G (k+m+1) c (mul a b)
 | mulSame {h G k m t a b c p z} : (mul a b).sz ≤ B → Pr d B h G k (add a b) p →
    Pr d B h G m p (bit z) → Pr d B h G t c (chooseBit (1+z) a) →
    Pr d B h G (k+m+t+1) c (mul a b)
 | assoc {h G} (A C : Mat w X) (z : Row w X) (i : Fin w) :
    (mv (mm A C) z i).sz ≤ B → (mv A (mv C z) i).sz ≤ B →
    Pr d B h G 1 (mv (mm A C) z i) (mv A (mv C z) i)

/-- Topologically earlier operands are checked separately. NOT is XOR with one. -/
inductive Gate (n e : ℕ)
 | source (a : V n)
 | plus (i j : Fin e)
 | times (i j : Fin e)

def Earlier (i : Fin e) : Gate n e → Prop
 | .source _ => True
 | .plus j k | .times j k => j < i ∧ k < i

def AtZero (l : List (V n)) (φ : Dual n) := φ (u n) = 1 ∧ ∀ a ∈ l, φ a = 0
def Fixed (l : List (V n)) (a : V n) (z : K) := ∀ φ, AtZero l φ → φ a = z

def pick (z : K) (b : V n) := if z = 0 then (0 : V n) else b

/-- Gaussian leaf check. On a compatible path two linear parts are
    dependent exactly when one input or their XOR has fixed value.
    Store the affine representative selected by that test. -/
def Local (l : List (V n)) (s : Fin e → V n) (r : V n) : Gate n e → Prop
 | .source a => r = a
 | .plus i j => r = s i + s j
 | .times i j => ∃ z : K,
    (Fixed l (s i) z ∧ r = pick z (s j)) ∨
    (Fixed l (s j) z ∧ r = pick z (s i)) ∨
    (Fixed l (s i + s j) z ∧ r = pick (1+z) (s i))

inductive Tests (n : ℕ)
 | leaf
 | node (a : V n) (left right : Tests n)

def Tests.leaves : Tests n → ℕ
 | .leaf => 1
 | .node _ s t => s.leaves + t.leaves

def Tests.depth : Tests n → ℕ
 | .leaf => 0
 | .node _ s t => 1 + max s.depth t.depth

def Good (g : Fin e → Gate n e) (l : List (V n)) : Tests n → Prop
 | .leaf => (∃ φ, AtZero l φ) → ∃ s, ∀ i, Local l s (s i) (g i)
 | .node a s t => Good g (a::l) s ∧ Good g ((a+u n)::l) t

abbrev Base (n e : ℕ) := Fin n ⊕ Fin e
abbrev Name (n e w : ℕ) := Base n e ⊕ (ℕ × Fin w)

def gateRhs (w : ℕ) : Gate n e → F w (Base n e)
 | .source a => (rep w a).bind (var ∘ Sum.inl)
 | .plus i j => add (var (.inr i)) (var (.inr j))
 | .times i j => mul (var (.inr i)) (var (.inr j))

def bring (a : F w (Base n e)) : F w (Name n e w) := a.bind (var ∘ Sum.inl)
def orig (e : ℕ) (a : F w (Fin n)) : F w (Name n e w) := a.bind (var ∘ Sum.inl ∘ Sum.inl)

/-- The terminal vector is an explicit formula vector. Padding to the next
    power of two uses identity transitions; no width growth is needed. -/
structure Network (n e w : ℕ) where
  g : Fin e → Gate n e
  topo : ∀ i, Earlier i (g i)
  height : ℕ
  a : ℕ → Mat w (Base n e)
  z : Row w (Base n e)

def BookOf (p : Network n e w) : Book w (Name n e w) := {r |
   (∃ j, r = (var (.inl (.inr j)), bring (gateRhs w (p.g j)))) ∨
   (∃ i j, i < 2^p.height ∧ r = (var (.inr (i,j)),
      dot (fun k => bring (p.a i j k)) (fun k => var (.inr (i+1,k))))) ∨
   ∃ j, r = (var (.inr (2^p.height,j)), bring (p.z j))}

def Small (p : Network n e w) (t : Tests n) (S : ℕ) :=
  1 ≤ S ∧ n ≤ S ∧ e ≤ S ∧ t.depth ≤ S ∧ 2^p.height ≤ S ∧
  (∀ i, i < 2^p.height → ∀ j k, (p.a i j k).sz ≤ S) ∧ (∀ j, (p.z j).sz ≤ S)

/-- Uniform polynomial bounds for fixed w. The symbol length of each
    guarded line is at most a constant times the side bound (plus variable
    indices); the number of lines is linear in the number of leaves. -/
def fan (w : ℕ) := 1 + 2*w
def useSize (S : ℕ) := S * (2*S+1)
def chunk (w S : ℕ) := S^(fan w) * useSize S
def room (w S : ℕ) := (S+1)^(fan w) * chunk w S
def box (w S : ℕ) := fan w * (fan w * room w S) + S * room w S + 10 * (S+1)^2
def fuel (S : ℕ) := 100 * (S+1)^2
def bill (S : ℕ) := (S+2) * fuel S + 8*S+10

def Simulation : Prop := ∀ (n e w d S : ℕ) (p : Network n e w) (t : Tests n)
    (f : F w (Fin n)) (N : ℕ), Small p t S → f.sz ≤ S → N ≤ S → Good p.g [] t →
    Raw d S (BookOf p) N (orig e f) (bit 1) →
    Pr d (box w S) (bit 1) ∅ (t.leaves * bill S) f (bit 1)

/-- Two independently checkable invariants of every output inference,
    not just of the particular proof constructed below. -/
def Legitimate : Prop := ∀ (w d B n : ℕ) (h a b : F w (Fin n))
    (G : Book w (Fin n)) (N : ℕ), Pr d B h G N a b →
    (∀ ρ, h.val ρ = 1 → (∀ x y, (x,y) ∈ G → x.val ρ = y.val ρ) → a.val ρ = b.val ρ) ∧
    (1 ≤ B → h.sz ≤ B → (∀ x y, (x,y) ∈ G → x.sz ≤ B ∧ y.sz ≤ B) →
     a.sz ≤ B ∧ b.sz ≤ B)
end AffinePaths


