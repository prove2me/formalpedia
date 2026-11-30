-- Prove2me | Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
-- name    : Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:45:29.454516+00:00
-- url     : https://prove2.me/theorems/b0fa35b5-253c-42b2-bd9f-b0edc2122786
-- title:
--   Letter Weight Pos
-- statement:
--   Definitions and structural lemmas for Letter Weight Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
section Low
variable {R σ : Type*} [CommRing R] (wt : σ → ℕ)
end Low
section Rho
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
def rho (k : ℕ) : Fin (Mj F j) × Fin k → TV n' k := fun v => (posOf n' (eL F j v.1), v.2)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
end Rho
section Ph
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
def omL (i : Fin (Mj F j)) : ℕ := p ^ (F.fr j (r - 1) - eL F j i).toNat
variable (K : ℕ)
variable (O : Type) [CommRing O]
variable {O} [IsDomain O] [Fact p.Prime]
end Ph
section Main
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)
def keyLeadingPart (mu : Fin (Mj Cx.Fr j + 1) → Fin (r + K) → ℤ) (c : ℤ) (J : Finset (Fin (r + K))) :
    MvPolynomial (TV n' (r + K)) (KK O) :=
  C (algebraMap O (KK O) (Cx.S.w ^ oc (omL Cx.Fr j p) mu c)) *
    MvPolynomial.map (algebraMap O (KK O)) (phSeg O K p Cx.Fr j (plnm Cx.Fr j O K (plTanCol O mu c J)))
end Main
end Formalism.MainNotions.G.symbolGeneratorData


