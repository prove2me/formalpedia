-- Prove2me | Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:11.133269+00:00
-- url     : https://prove2.me/theorems/a77667d9-81d6-4a7b-8563-710679e1b17d
-- title:
--   Cross Product Twisted Leibniz Rule
-- statement:
--   Definitions and structural lemmas for Cross Product Twisted Leibniz Rule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossProductTwistedLeibnizRule.lean

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
namespace GlobalTheory.PBFc
variable {R : Type} [CommRing R]
section Faces
variable {X : SimplicialObject Spc}
def BSx.hface {a b : ℕ} {U : Scheme.{0}} (y : BSx X (a + 1) b U) (i : Fin (a + 2)) : BSx X a b U :=
  ((X.δ i).app (op (SimplexCategory.mk b))).app (op U) y
def BSx.vface {a b : ℕ} {U : Scheme.{0}} (y : BSx X a (b + 1) U) (j : Fin (b + 2)) : BSx X a b U :=
  ((X.obj (op (SimplexCategory.mk a))).δ j).app (op U) y
variable {K : Cx R} {k : ℤ}
def evD (γ : Cochain (totChains R X) K k) (t : ℤ) (a b : ℕ) (U : Scheme.{0}) (y : BSx X a b U) : Sec (K.X t) U :=
  if h : -((a + b : ℕ) : ℤ) + k = t then evT γ a b t h U y else 0
def hB (γ : Cochain (totChains R X) K k) (t : ℤ) : ∀ (a b : ℕ) (U : Scheme.{0}), BSx X a b U → Sec (K.X t) U
  | 0, _, _, _ => 0
  | a + 1, b, U, y => ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • evD γ t a b U (y.hface i)
def vB (γ : Cochain (totChains R X) K k) (t : ℤ) : ∀ (a b : ℕ) (U : Scheme.{0}), BSx X a b U → Sec (K.X t) U
  | _, 0, _, _ => 0
  | a, b + 1, U, y => ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) • evD γ t a b U (y.vface j)
end Faces
section Cross2
variable {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc} (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B)
end Cross2
section Two
variable {E B : Spc} {U : Scheme.{0}} {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
def bisimplexFunctionBoundaryFirst {A : Type*} [AddCommGroup A] (φ : ∀ p r : ℕ, Sx E p U → Sx B r U → A) : ∀ p r : ℕ, Sx E p U → Sx B r U → A
  | 0, _, _, _ => 0
  | p + 1, r, x, v => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ p r (x.face i) v
def bisimplexFunctionBoundarySecond {A : Type*} [AddCommGroup A] (φ : ∀ p r : ℕ, Sx E p U → Sx B r U → A) : ∀ p r : ℕ, Sx E p U → Sx B r U → A
  | _, 0, _, _ => 0
  | p, r + 1, x, v => ∑ j : Fin (r + 2), (-1 : ℤ) ^ (j : ℕ) • φ p r x (v.face j)
def xv (α : Cochain ((chains R).obj E) I n) (z : Cochain ((chains R).obj B) J m) (w : ℤ) (p r : ℕ) (x : Sx E p U)
    (v : Sx B r U) : Sec (K.X w) U :=
  if h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = w then μ.mul U _ _ w h (ev α p _ rfl U x) (ev z r _ rfl U v) else 0
end Two
section Cross3
variable {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc} (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B)
  {I J K : Cx R} (μ : Pair I J K) {n m k : ℤ} (hk : n + m = k) (α : Cochain ((chains R).obj E) I n)
  (z : Cochain ((chains R).obj B) J m)
end Cross3
end GlobalTheory.PBFc
end


