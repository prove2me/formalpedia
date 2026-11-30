-- Prove2me | Definitions.hex_64.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LeftMultiplication_Lmul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:46.81405+00:00
-- url     : https://prove2.me/theorems/647f9a1d-8d7c-5297-b4b3-e87f4e3921ac
-- title:
--   Lmul
-- statement:
--   Definitions and structural lemmas for Lmul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/LeftMultiplication/Lmul.lean

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.ZK.PM
variable (A : Type) [CommRing A] {G : Type} [Group G]
def cone (a : G) (m : ℕ) : Ch A G m →ₗ[A] Ch A G (m + 1) :=
  Finsupp.lmapDomain A A fun x => Fin.cons (α := fun _ => G) a x
def rmul (k : G) (m : ℕ) : Ch A G m →ₗ[A] Ch A G m := Finsupp.lmapDomain A A fun x i => x i * k
def lmul (h : G) (m : ℕ) : Ch A G m →ₗ[A] Ch A G m := Finsupp.lmapDomain A A fun x i => h * x i
def hbd (G : Type) [Group G] : ∀ m : ℕ, Ch A G (m + 1) →ₗ[A] Ch A G m
  | 0 => Finsupp.linearCombination A fun x => Finsupp.single (Fin.tail (α := fun _ => G) x) 1
  | m + 1 => Finsupp.linearCombination A fun x => Finsupp.single (Fin.tail (α := fun _ => G) x) 1 -
      cone A (x 0) m (hbd G m (Finsupp.single (Fin.tail (α := fun _ => G) x) 1))
def hp (k : G) : ∀ m : ℕ, Ch A G m →ₗ[A] Ch A G (m + 1)
  | 0 => 0
  | m + 1 => Finsupp.linearCombination A fun x => cone A (x 0) (m + 1)
      (rmul A k (m + 1) (Finsupp.single x 1) - hp k m (Finsupp.single (Fin.tail (α := fun _ => G) x) 1))
def hd (k k' : G) : ∀ m : ℕ, Ch A G m →ₗ[A] Ch A G (m + 2)
  | 0 => 0
  | m + 1 => Finsupp.linearCombination A fun x => cone A (x 0) (m + 2)
      (hp A k' (m + 1) (rmul A k (m + 1) (Finsupp.single x 1)) +
        hd k k' m (Finsupp.single (Fin.tail (α := fun _ => G) x) 1))
def pr (G : Type) [Group G] (m : ℕ) : Ch A G (m + 1) →ₗ[A] Ch A G m :=
  Finsupp.lmapDomain A A fun x i => (x i.castSucc)⁻¹ * x i.succ
end UpperTheory.V.ZK.PM
end


