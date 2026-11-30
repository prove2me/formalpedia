-- Prove2me | Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:30:01.169275+00:00
-- url     : https://prove2.me/theorems/4069033b-792b-5494-9ef1-5b75c85f5e9d
-- title:
--   Face Sub Mid
-- statement:
--   Definitions and structural lemmas for Face Sub Mid, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FaceSubMid.lean

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
namespace GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
section Faces
variable {E : Spc} {U : Scheme.{0}}
section
variable {N : ℕ} (x : Sx E (N + 1) U) (i : Fin (N + 2)) (j l : ℕ) (h : j + l ≤ N)
end
end Faces
def sg (j : ℤ) : ℤ := (j.negOnePow : ℤˣ)
section Leibniz
variable {E : Spc} {U : Scheme.{0}}
def cl {N : ℕ} (x : Sx E N U) (j l : ℕ) : Sx E l U :=
  if h : j + l ≤ N then x.sub j l h else x.along (SimplexCategory.const _ _ 0)
def bdL {A : Type*} [AddCommGroup A] (φ : ∀ p r : ℕ, Sx E p U → Sx E r U → A) : ∀ p r : ℕ, Sx E p U → Sx E r U → A
  | 0, _, _, _ => 0
  | p + 1, r, y, z => ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • φ p r (y.face i) z
def bdR {A : Type*} [AddCommGroup A] (φ : ∀ p r : ℕ, Sx E p U → Sx E r U → A) : ∀ p r : ℕ, Sx E p U → Sx E r U → A
  | _, 0, _, _ => 0
  | p, r + 1, y, z => ∑ i : Fin (r + 2), (-1 : ℤ) ^ (i : ℕ) • φ p r y (z.face i)
variable {I J K : Cx R} (μ : Pair I J K) {n m : ℤ}
def pv (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m) (w : ℤ) (p r : ℕ) (y : Sx E p U)
    (z : Sx E r U) : Sec (K.X w) U :=
  if h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = w then μ.mul U _ _ w h (ev a p _ rfl U y) (ev b r _ rfl U z) else 0
def rem (a : Cochain ((chains R).obj E) I n) (b : Cochain ((chains R).obj E) J m) (w : ℤ) {N : ℕ} (x : Sx E N U) :
    Sec (K.X w) U :=
  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N, sg (m * q.1 + m) • bdL (pv μ a b w) q.1 q.2 (cl x 0 q.1) (cl x q.1 q.2) +
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N, sg (m * q.1 + q.1) • bdR (pv μ a b w) q.1 q.2 (cl x 0 q.1) (cl x q.1 q.2)
end Leibniz
end GlobalTheory.EtC.CupSpec
end


