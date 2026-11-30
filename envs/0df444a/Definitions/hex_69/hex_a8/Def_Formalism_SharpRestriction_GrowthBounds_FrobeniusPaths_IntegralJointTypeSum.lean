-- Prove2me | Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:36:34.649087+00:00
-- url     : https://prove2.me/theorems/69a85be2-96ed-5d38-a73c-182ac7a40cee
-- title:
--   Integral Joint Type Sum
-- statement:
--   Definitions and structural lemmas for Integral Joint Type Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/IntegralJointTypeSum.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.LemmaBAlt
section Ops
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
end Ops
section Inter
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
end Inter
section Deg
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
open Classical in

def wtA (mm : Fin N × Fin k →₀ ℕ) (a : Fin m) : ℤ :=
  ∑ l : Fin N, if l ∈ S then (if LL.vec l then (mm (l, e a) : ℤ) else -(mm (l, e a) : ℤ)) else 0
def tot (mm : Fin N × Fin k →₀ ℕ) : ℤ := ∑ a, wtA LL S e mm a
def TotSub (F : Type*) [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k) (s : ℤ) :
    Submodule F (MvPolynomial (Fin N × Fin k) F) :=
  MvPolynomial.restrictSupport F {mm | tot LL S e mm = s}
end Deg
section Ev
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m))
def Tev (y : Fin N × Fin k → F) : MvPolynomial (Fin N × Fin k) F →ₐ[F] MvPolynomial (Fin N × Fin m) F :=
  aeval fun v => (dcd v.2).elim (C (y v)) (fun a => X (v.1, a))
end Ev
def dOf {N m : ℕ} (LL : Letters (Fin N)) (lam : Fin (N + 1) → Fin m → ℤ) : Fin N → ℕ := fun l =>
  (if LL.vec l then ∑ a, lam l.succ a - ∑ a, lam l.castSucc a else ∑ a, lam l.castSucc a - ∑ a, lam l.succ a).toNat
def dcdPl (r K : ℕ) : Fin (r + K) → Option (Fin r) := fun c => if h : c.val < r then some ⟨c.val, h⟩ else none
def dcdTan (r K : ℕ) : Fin (r + K) → Option (Fin K) := fun c =>
  if h : r ≤ c.val then some ⟨c.val - r, by have := c.isLt; omega⟩ else none
end Formalism.MainNotions.LemmaBAlt


