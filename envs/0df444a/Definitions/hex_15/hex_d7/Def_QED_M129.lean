-- Prove2me | Definitions.hex_15.hex_d7.Def_QED_M129
-- name    : QED_M129
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:57:11.585984+00:00
-- url     : https://prove2.me/theorems/15d7c589-172d-407f-bf5b-024011aae596
-- title:
--   QED-M129 statement definitions
-- statement:
--   Definitions for the QED problem QED-M129, ending with the proposition `Claim`.
--
--   Let $p$ be an odd prime. Decide whether there exist finite $p$-groups $G\not\cong H$ with $\mathbb F_pG\cong\mathbb F_pH$ as $\mathbb F_p$-algebras. Board claim (either direction accepted): exhibit such $p,G,H$, or prove that for every odd prime $p$ and all finite $p$-groups $G,H$, $\mathbb F_pG\cong\mathbb F_pH\Rightarrow G\cong H$.
-- source:
--   QED open problem QED-M129, https://floration.github.io/QED/#QED-M129

import Mathlib
/-! QED-M129: Modular isomorphism problem for odd primes
For a finite p-group G, the group algebra F_p G remembers G only through linear combinations of its
elements. Can two non-isomorphic p-groups have isomorphic group algebras over F_p? For p = 2 the
answer is yes (groups of order 512, found in 2021). For every odd prime p the question is open:
find such a pair, or prove the group algebra determines the group.
Informal statement: Let p be an odd prime. Decide whether there exist finite p-groups G ≇ H with
F_pG ≅ F_pH as F_p-algebras. Board claim (either direction accepted): exhibit such p, G, H, or
prove that for every odd prime p and all finite p-groups G, H, F_pG ≅ F_pH ⇒ G ≅ H.
Formalization notes:
* F_p is `ZMod p`; the group algebra F_pG is Mathlib's `MonoidAlgebra (ZMod p) G`, an
  `ZMod p`-algebra; isomorphism of F_p-algebras is `≃ₐ[ZMod p]`.
* Finite p-groups: `[Group G] [Finite G]` with `IsPGroup p G` (every element has p-power order,
  equivalently |G| is a power of p for finite G).
* Groups range over `Type` (no loss: every finite group has an isomorphic copy in `Type`).
* Claim is the positive answer for all odd primes simultaneously. Proving `Claim` = the modular
  isomorphism problem has a positive answer for every odd p; `¬Claim` = an explicit odd prime p
  and non-isomorphic finite p-groups with isomorphic F_p group algebras. Both are accepted.
-/
namespace OpenProblems.QEDM129
noncomputable section

def Claim : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      IsPGroup p G → IsPGroup p H →
        Nonempty (MonoidAlgebra (ZMod p) G ≃ₐ[ZMod p] MonoidAlgebra (ZMod p) H) →
          Nonempty (G ≃* H)

end
end OpenProblems.QEDM129


