-- Prove2me | Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- name    : Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:51:08.762266+00:00
-- url     : https://prove2.me/theorems/4431a129-ac4b-5c34-820f-87d5d8360500
-- title:
--   Passage Base Symmetric Levels
-- statement:
--   Definitions and structural lemmas for Passage Base Symmetric Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
section Chars
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ]
end Chars
section TP
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
def tsumP (ρ : Γ →* Matrix (Fin n) (Fin n) K) (H : Subgroup Γ) (χ : H →* Kˣ) : Matrix (Fin n) (Fin n) K :=
  haveI : Fintype H := Fintype.ofFinite H
  ∑ h : H, (((χ h)⁻¹ : Kˣ) : K) • ρ (h : Γ)
variable [NumberField K]
end TP
section Norms
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
def tmat (v : InfinitePlace K) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) ℂ :=
  (X v)⁻¹ * M.map v.embedding * X v
def Contr (T : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ u, cnorm (T *ᵥ u) ≤ cnorm u
end Norms
section Adj
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
  (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
end Adj
section Lat
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
end Lat
section Gen
open Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
end Gen
section Triv
variable {K : Type} [Field K] [NumberField K] [StarRing K]
def trivRep (D : ℕ) (X : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ) (R : Submodule (𝓞 K) (Fin D → K)) :
    RepDat K Unit D D where
  Dg := D
  Xg := X
  Rg := R
  ρ := 1
  S := Unit
  fS := inferInstance
  es := fun _ => 1
  nS := fun _ => 1
  nbar := 1
  γ := fun _ _ => 1
  ι0 := 1
  ι1 := 1
end Triv
end Formalism.L2.GlobalTheoryTheory.DivPassage2


