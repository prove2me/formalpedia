-- Prove2me | Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
-- name    : Formalism_LocalToGlobal_Columns_HeckeInertComm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:18:09.935799+00:00
-- url     : https://prove2.me/theorems/951c3516-2aa4-5cd3-abc0-707aec49e0c1
-- title:
--   Hecke Inert Comm
-- statement:
--   Definitions and structural lemmas for Hecke Inert Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
section Moves
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
def HiConj (I : Ideal (𝓞 E)) : Prop := ∀ a ∈ I, cO E a ∈ I
end Moves
section Exch
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def HiPar (R : Submodule (𝓞 E) (Sp E n) → Submodule (𝓞 E) (Sp E n) → Prop) : Prop :=
  ∀ (γ δ : 𝓞 E) (X X' Y Y' : Submodule (𝓞 E) (Sp E n)), γ + δ = 1 → HiRel γ X X' → HiRel γ Y Y' → HiRel δ X Y →
    HiRel δ X' Y' → R X Y → R X' Y'
def HiBd (I : Ideal (𝓞 E)) (R : Submodule (𝓞 E) (Sp E n) → Submodule (𝓞 E) (Sp E n) → Prop) : Prop :=
  ∀ N N', R N N' → I • N ≤ N' ∧ I • N' ≤ N
end Exch
section Count
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Count
section Ops
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
end Ops
section All
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}
def InertTypeOk (n : ℕ) (s : List ℕ) : Prop :=
  s.Pairwise (· ≥ ·) ∧ (∀ a ∈ s, 0 < a) ∧ 2 * s.length ≤ n
end All
end Formalism.L2.Col


