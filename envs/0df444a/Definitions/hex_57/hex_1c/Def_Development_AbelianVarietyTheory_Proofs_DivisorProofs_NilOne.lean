-- Prove2me | Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:15.021949+00:00
-- url     : https://prove2.me/theorems/571c2322-89d9-538b-9ecc-0e5fd74156ca
-- title:
--   Nil One
-- statement:
--   Definitions and structural lemmas for Nil One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilOne.lean

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK
namespace GlobalTheory.ThK.StepK
def lowIx {R S : ℕ} : Ix (R + 1) (S + 1) → Option (Ix R S)
  | .inl i => Fin.cases (motive := fun _ => Option (Ix R S)) none (fun i => some (.inl i)) i
  | .inr j => Fin.cases (motive := fun _ => Option (Ix R S)) none (fun j => some (.inr j)) j
def embL {R S : ℕ} (X : Mat R S) : Mat (R + 1) (S + 1) :=
  Matrix.of fun a b => match lowIx a, lowIx b with
    | some a', some b' => X a' b'
    | _, _ => 0
def vZero (R S : ℕ) : Ix (R + 1) (S + 1) → ℂ := Pi.single (.inl 0) 1 + Pi.single (.inr 0) 1
def nilOne (R S : ℕ) : Set (Mat (R + 1) (S + 1)) :=
  {Z | Z *ᵥ vZero R S = 0 ∧ (∀ u, u ⬝ᵥ (Jm (R + 1) (S + 1) *ᵥ vZero R S) = 0 → ∃ c : ℂ, Z *ᵥ u = c • vZero R S) ∧
    ∀ u, (Z *ᵥ u) ⬝ᵥ (Jm (R + 1) (S + 1) *ᵥ vZero R S) = 0}
def dC (R S : ℕ) : Mat (R + 1) (S + 1) := Eab (.inl 0) (.inl 0) + Eab (.inr 0) (.inr 0)
def dS (R S : ℕ) : Mat (R + 1) (S + 1) := Eab (.inl 0) (.inr 0) + Eab (.inr 0) (.inl 0)
def twL (P Q R S : ℕ) (κ : ℤ) (m₀ : ℚ) : Ix R S → ℚ := fun c => lam P Q R S κ c + m₀
end GlobalTheory.ThK.StepK


