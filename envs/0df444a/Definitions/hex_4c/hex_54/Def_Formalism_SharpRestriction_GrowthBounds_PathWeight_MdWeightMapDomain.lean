-- Prove2me | Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- name    : Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:37:33.246657+00:00
-- url     : https://prove2.me/theorems/4c54b750-1747-47ef-9d88-1c6ca7c459db
-- title:
--   Md Weight Map Domain
-- statement:
--   Definitions and structural lemmas for Md Weight Map Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/MdWeightMapDomain.lean

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
section Transport
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}
end Transport
section Main
variable {O : Type} [CommRing O] [IsDomain O] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (F : Frames n' r) (j : ℤ)
def GenM (m : ℤ) (th : ℤ → ℝ) : Set (MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) :=
  {P | ∃ (A : MvPolynomial (Fin (Mj F j) × Fin r) O) (G : MvPolynomial (Fin (Mj F j) × Fin K) O)
      (Mx : Fin (Mj F j) → ℤ),
     (∀ v ∈ G.vars, ¬ F.IsW j (eL F j v.1)) ∧ CondM F j m A G Mx ∧
     (∀ i, ¬ F.IsW j (eL F j i) → geR (valS (LLs F j).toLetters {y | y < i} A) (th (eL F j i))) ∧
     P = rename (plVar (K := K)) A * rename (tanVar (r := r)) G}
def MGenM (m : ℤ) (th : ℤ → ℝ) (D : Fin (Mj F j) → ℕ) : Set (MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) :=
  {P | ∃ (d' d'' : Fin (Mj F j) → ℕ) (A : MvPolynomial (Fin (Mj F j) × Fin r) O)
      (G : MvPolynomial (Fin (Mj F j) × Fin K) O) (Mx : Fin (Mj F j) → ℤ),
      A ∈ Pol O r d' ∧ G ∈ Pol O K d'' ∧ (∀ i, d' i + d'' i = D i) ∧
      (∀ i, F.IsW j (eL F j i) → d'' i = 0) ∧ CondM F j m A G Mx ∧
      (∀ i, ¬ F.IsW j (eL F j i) → geR (valS (LLs F j).toLetters {y | y < i} A) (th (eL F j i))) ∧
      P = rename (plVar (K := K)) A * rename (tanVar (r := r)) G}
end Main
end Formalism.MainNotions.G.symbolGeneratorData


