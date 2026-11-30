-- Prove2me | Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:34:01.781488+00:00
-- url     : https://prove2.me/theorems/d40f4a43-7aae-555e-8704-a05e6ffa6d36
-- title:
--   Split Doubling NBlock
-- statement:
--   Definitions and structural lemmas for Split Doubling NBlock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/SplitDoublingNBlock.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FinGL
open Formalism.L2.DIV Module
def eig {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V) (S : Set G) (χ : G → ℂ) :
    Submodule ℂ V :=
  ⨅ g ∈ S, LinearMap.ker (τ g - χ g • LinearMap.id)
variable {F : Type} [Field F] {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
def whDim (ψ : AddChar F ℂ) (τ : Representation ℂ (GL (Fin r) F) V) : ℕ :=
  finrank ℂ (eig τ (unip F r : Set (GL (Fin r) F)) fun g => ψ (edgeSum supEdge g))
def cutEdge (j : ℕ) (a b : Fin r) : Prop := b.val = a.val + 1 ∧ a.val + 1 ≠ j
instance (j : ℕ) : DecidableRel (cutEdge (r := r) j) := fun a b =>
  inferInstanceAs (Decidable (b.val = a.val + 1 ∧ a.val + 1 ≠ j))
def whCut (ψ : AddChar F ℂ) (τ : Representation ℂ (GL (Fin r) F) V) (j : ℕ) : ℕ :=
  finrank ℂ (eig τ (unip F r : Set (GL (Fin r) F)) fun g => ψ (edgeSum (cutEdge j) g))
def nPos (ψ : AddChar F ℂ) (τ : Representation ℂ (GL (Fin r) F) V) (ρ k : ℕ) : ℕ :=
  finrank ℂ (eig τ (unipSym F r ρ k : Set (GL (Fin r) F)) fun g => ψ (edgeSum (symEdge ρ k) g))
def gam (q l : ℕ) : ℕ := if l = 0 then 1 else q ^ l - q ^ (l - 1)
def splitDoublingNBlock (b : Fin r → ℕ) (j : ℕ) : ℕ :=
  ((Finset.univ.image b).powerset.filter fun J => (Finset.univ.filter fun i => b i ∈ J).card = j).card
structure IsCuspDatum (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) : Prop where
  mono : Monotone b
  irr : σ.IsIrreducible
  infl : ∀ p : blockTri (κ := F) b, (∀ i j, b i = b j →
    ((p : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j = (1 : Matrix (Fin r) (Fin r) F) i j) → σ p = 1
  cusp : ∀ S : Finset (Fin r), (∃ i j, b i = b j ∧ i ∈ S ∧ j ∉ S) → ∀ y : V,
    (∀ u : blockTri (κ := F) b, (∀ i j, ((u : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i j ≠
      (1 : Matrix (Fin r) (Fin r) F) i j → b i = b j ∧ i ∈ S ∧ j ∉ S) → σ u y = y) → y = 0
abbrev parInd (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) :=
  Representation.coind (blockTri (κ := F) b).subtype σ
def blkEdge (b : Fin r → ℕ) (i j : Fin r) : Prop := j.val = i.val + 1 ∧ b i = b j
instance (b : Fin r → ℕ) : DecidableRel (blkEdge b) := fun i j =>
  inferInstanceAs (Decidable (j.val = i.val + 1 ∧ b i = b j))
def leviWh (ψ : AddChar F ℂ) (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) : ℕ :=
  finrank ℂ (eig σ {p | (p : GL (Fin r) F) ∈ unip F r} fun p => ψ (edgeSum (blkEdge b) (p : GL (Fin r) F)))
end GlobalTheory.FinGL


