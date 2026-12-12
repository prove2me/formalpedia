-- Prove2me | Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
-- name    : FuzzyExtractors_ImprovedJSFull_Uniform
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-12T04:45:57.207696+00:00
-- url     : https://prove2.me/theorems/041b4bb2-009e-5a59-8162-6be6334c8301
-- title:
--   Uniform polynomial-time algorithms on presented finite fields
-- statement:
--   A world consists of a finite field and its polynomial-basis presentation. A format specifies, for each world, an abstract value type and a representation in a single fixed binary-encodable type. Formats include field elements, dense polynomials (leading coefficient first, zero encoded by an empty list), bit strings, binary or unary integers, and products and lists of other formats.
--
--   The predicate $\mathrm{Eff}(A,B,f)$ requires a single deterministic polynomial-time multitape machine to realize $f$ for all worlds. Its input is a descriptor together with the $A$-representation of the argument. Its output must be the $B$-representation of the result. The descriptor contains the binary prime, unary extension degree and digit width, and the coefficient string of the modulus. Polynomial time is required even for malformed arguments, while correctness is imposed only on valid encodings.
--
--   The proposition Arithmetic collects the elementary scalar and polynomial operations needed by the decoder. It asserts the existence of the algorithms and is a separate proof obligation.
-- source:
--   Auxiliary uniform algorithms for recovery, https://prove2.me/theorems/45431025-06c5-55a0-9abb-238b6ee44f62, Construction 5, Theorem 6.1, Dodis et al., https://arxiv.org/pdf/cs/0602007, pp. 21–22. The bit-level complexity statement uses the specific presentation and Complexitylib model on prove2me.

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
set_option autoImplicit false

namespace FuzzyExtractors.ImprovedJSFull.Uniform

open Turing.MultiTapeTM Polynomial

structure W where
  F : Type
  field : Field F
  ft : Fintype F
  dec : DecidableEq F
  P : Presentation F

attribute [instance] W.field W.ft W.dec

abbrev D := ℕ × ℕ × ℕ × Bits
abbrev encD := encPair encNat (encPair encUnary (encPair encUnary encBits))

def descr (w : W) : D :=
  (w.P.p,w.P.k,w.P.digitWidth,
    (List.ofFn w.P.coefficients).flatMap fun i => fixedBits w.P.digitWidth i.val)

structure Format where
  val : W → Type
  rep : Type
  enc : rep ↪ Bits
  code : ∀ w, val w → rep

abbrev raw {α : Type} (e : α ↪ Bits) : Format := ⟨fun _ => α, α,e,fun _ => id⟩
abbrev uN := raw encUnary
abbrev bN := raw encNat
abbrev bit := raw encBool
abbrev str := raw encBits
abbrev elt : Format := ⟨W.F,Bits,encBits,fun w => w.P.encodeElement⟩
abbrev lst (A : Format) : Format :=
  ⟨fun w => List (A.val w),List A.rep,encList A.enc,fun w => List.map (A.code w)⟩
abbrev prodF (A B : Format) : Format :=
  ⟨fun w => A.val w × B.val w,A.rep × B.rep,encPair A.enc B.enc,
    fun w => Prod.map (A.code w) (B.code w)⟩

infixr:35 " ⊗ₑ " => prodF

noncomputable abbrev poly : Format :=
  ⟨fun w => Polynomial w.F, List Bits,encList encBits,
    fun w p => (lst elt).code w p.coeffList⟩

def size (A : Format) (w : W) (x : A.val w) := (A.enc (A.code w x)).length

def Eff (A B : Format) (f : ∀ w, A.val w → B.val w) : Prop :=
  ∃ g : D × A.rep → B.rep, ComputableTidilyInPolyTime g (encPair encD A.enc) B.enc ∧
    ∀ w x, g (descr w,A.code w x) = B.code w (f w x)

/-- Unary lengths, including zero for the zero polynomial. -/
def deg {F : Type} [Field F] (p : Polynomial F) := p.degree.succ

/-- Computational operations used by the recovery algorithm. Each clause requires a
single polynomial-time machine for all presentations, total even on malformed inputs. -/
class Arithmetic : Prop where
  zero : Eff bit elt (fun _ _ => 0)
  one : Eff bit elt (fun _ _ => 1)
  sub : Eff (elt ⊗ₑ elt) elt (fun _ z => z.1 - z.2)
  mul : Eff (elt ⊗ₑ elt) elt (fun _ z => z.1 * z.2)
  eq : Eff (elt ⊗ₑ elt) bit (fun _ z => decide (z.1 = z.2))
  inv : Eff elt elt (fun _ z => z⁻¹)
  mono : Eff (uN ⊗ₑ elt) poly (fun _ z => C z.2 * X ^ z.1)
  subP : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 - z.2)
  mulP : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 * z.2)
  divP : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 / z.2)
  modP : Eff (poly ⊗ₑ poly) poly (fun _ z => z.1 % z.2)

end FuzzyExtractors.ImprovedJSFull.Uniform


