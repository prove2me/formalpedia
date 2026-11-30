-- Prove2me | Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:34.355703+00:00
-- url     : https://prove2.me/theorems/9122312a-6117-51a3-9e3f-125676c1de09
-- title:
--   Finite Extension Coords Compare
-- statement:
--   Definitions and structural lemmas for Finite Extension Coords Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HtJoin
section Charts
variable {X Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
end Charts
section Segre
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω] {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}
end Segre
section Normal
variable {Ω : Type} [Field Ω]
variable {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}
end Normal
section Model
variable {Ω₁ Ω₂ Ω : Type} [Field Ω₁] [Field Ω₂] [Field Ω]
end Model
def pModelOfTie {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
    (ha : ∀ q : X, genPt ξ ⤳ q) (t : CoordTie ℤ ξ x) : PModel ℤ x where
  X := X
  ξ := ξ
  s := specZIsTerminal.from X
  hover := specZIsTerminal.hom_ext _ _
  all := ha
  tie := t
section Blocks
variable {K₁ K₂ : Type} {J₁ : K₁ → Type} {J₂ : K₂ → Type} {m : ℕ} {Ω : Type}
def joinVec (a : (Σ k, J₁ k) → Ω) (b : (Σ k, J₂ k) → Ω) (w : Fin m → Ω) :
    (Σ k : K₁ ⊕ K₂ ⊕ Unit, Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k) → Ω
  | ⟨.inl k, c⟩ => a ⟨k, c⟩
  | ⟨.inr (.inl k), c⟩ => b ⟨k, c⟩
  | ⟨.inr (.inr _), c⟩ => w c
def joinIdx (c₁ : (k : K₁) → J₁ k) (c₂ : (k : K₂) → J₂ k) (c₃ : Fin m) :
    (k : K₁ ⊕ K₂ ⊕ Unit) → Sum.elim J₁ (Sum.elim J₂ fun _ => Fin m) k
  | .inl k => c₁ k
  | .inr (.inl k) => c₂ k
  | .inr (.inr _) => c₃
end Blocks
end GlobalTheory.CompanionTheory.Ar.HtJoin


