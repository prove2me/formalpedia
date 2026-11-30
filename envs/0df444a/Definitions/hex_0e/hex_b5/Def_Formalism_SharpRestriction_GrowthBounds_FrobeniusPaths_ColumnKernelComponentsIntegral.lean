-- Prove2me | Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- name    : Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:57:58.710511+00:00
-- url     : https://prove2.me/theorems/0eb550ae-3ef9-5136-8a58-57019d82548d
-- title:
--   Column Kernel Components Integral
-- statement:
--   Definitions and structural lemmas for Column Kernel Components Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ColumnKernelComponentsIntegral.lean

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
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
section Gen
variable {R : Type*} [CommRing R] {N k : ℕ}
def KKs (p : ℕ) (x : Fin N → Fin k → R) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) :
    ℕ → (Finset (Fin k) → R) × Option ℤ
  | 0 => (extOne, none)
  | j + 1 =>
    if h : j < N then
      let st := KKs p x pos mu c j
      let hP := colH (mu ⟨j, by omega⟩) c
      let hN := colH (mu ⟨j + 1, by omega⟩) c
      if hP = hN then st else
        let P := match st.2 with
          | none => 1
          | some sl => p ^ (pos ⟨j, h⟩ - sl).toNat
        (colStep c hP hN (x ⟨j, h⟩) (powC P st.1), some (pos ⟨j, h⟩))
    else KKs p x pos mu c j
def ZZ (p : ℕ) (x : Fin N → Fin k → R) (pos : Fin N → ℤ) (mu : Fin (N + 1) → Fin k → ℤ) (c : ℤ) (j : ℕ) (s : ℤ) :
    Finset (Fin k) → R :=
  match (KKs p x pos mu c j).2 with
  | none => (KKs p x pos mu c j).1
  | some sl => powC (p ^ (s - sl).toNat) (KKs p x pos mu c j).1
end Gen
section Link
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O] {N k : ℕ}
end Link
section Closure
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {N k : ℕ}
end Closure
section Clause1
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N k : ℕ}
end Clause1
section Clause5
variable {N r K : ℕ}
end Clause5
section Maps
variable {R R' : Type*} [CommRing R] [CommRing R'] {N k : ℕ}
end Maps
end Formalism.MainNotions.LemmaBAlt


