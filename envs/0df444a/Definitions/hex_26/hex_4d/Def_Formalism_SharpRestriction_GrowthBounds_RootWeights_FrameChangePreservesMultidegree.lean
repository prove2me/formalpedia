-- Prove2me | Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:45:40.608619+00:00
-- url     : https://prove2.me/theorems/264d56fa-adc9-5468-b205-308ebf8b4f4f
-- title:
--   Frame Change Preserves Multidegree
-- statement:
--   Definitions and structural lemmas for Frame Change Preserves Multidegree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
def embed_GL2_standard_swap {k : Type} [CommRing k] {r : ℕ} [NeZero r] (cc : Fin r → k) : Matrix (Fin r) (Fin r) k :=
  fun b a => (if b = a then 1 else 0) + (cc b - if b = lastIdx r then 1 else 0) * (if a = lastIdx r then 1 else 0)
def frameMatrixInverse {k : Type} [CommRing k] {r : ℕ} [NeZero r] (cc : Fin r → k) (u : k) : Matrix (Fin r) (Fin r) k :=
  fun b a => (if b = a then 1 else 0) -
    u * (cc b - if b = lastIdx r then 1 else 0) * (if a = lastIdx r then 1 else 0)
open Classical in

def frameCoordinateEvaluation {R : Type} [CommRing R] {ι : Type} {r : ℕ} (LL : Letters ι) (S : Set ι) {k1 : Type} [CommRing k1]
    (ph : MvPolynomial (ι × Fin r) R →+* k1) (g0 g0inv : Matrix (Fin r) (Fin r) k1) :
    MvPolynomial (ι × Fin r) k1 →+* k1 :=
  eval₂Hom (RingHom.id k1) fun v =>
    if v.1 ∈ S then
      (if LL.vec v.1 then ∑ a : Fin r, ph (X (v.1, a)) * g0 a v.2
       else ∑ a : Fin r, g0inv v.2 a * ph (X (v.1, a)))
    else ph (X v)
open Classical in

def letterDegreeWeight {ι : Type} {r : ℕ} (i : ι) : ι × Fin r → ℕ := fun v => if v.1 = i then 1 else 0
end Formalism.MainNotions.G.GLWeightTheory


