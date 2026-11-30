-- Prove2me | Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:22:33.202185+00:00
-- url     : https://prove2.me/theorems/8ef98b4a-dd55-5247-a021-cf46667ccd8a
-- title:
--   To Inh Partial Prod
-- statement:
--   Definitions and structural lemmas for To Inh Partial Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean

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
namespace UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
def hbd (G : Type) (n : ℕ) : Ch A G (n + 1) →ₗ[A] Ch A G n :=
  Finsupp.linearCombination A fun x =>
    ∑ j : Fin (n + 1), ((-1 : A) ^ (j : ℕ)) • Finsupp.single (fun i => x (j.succAbove i)) 1
def cone (a : G) (n : ℕ) : Ch A G n →ₗ[A] Ch A G (n + 1) :=
  Finsupp.lmapDomain A A fun x => (Fin.cons a x : Fin (n + 1) → G)
def hmap {H : Type} (f : G → H) (n : ℕ) : Ch A G n →ₗ[A] Ch A H n :=
  Finsupp.lmapDomain A A fun x i => f (x i)
def pv (f : G → G) {n : ℕ} (i : Fin n) (x : Fin n → G) : Fin (n + 1) → G :=
  fun j => if (j : ℕ) ≤ i then x (i.predAbove j) else f (x (i.predAbove j))
def hprism (f : G → G) (n : ℕ) : Ch A G n →ₗ[A] Ch A G (n + 1) :=
  Finsupp.linearCombination A fun x => ∑ i : Fin n, ((-1 : A) ^ (i : ℕ)) • Finsupp.single (pv f i x) 1
variable [Group G]
def toInh (G : Type) [Group G] (n : ℕ) : Ch A G (n + 1) →ₗ[A] Ch A G n :=
  Finsupp.lmapDomain A A fun x i => (x i.castSucc)⁻¹ * x i.succ
end UpperTheory.V.ZK
end


