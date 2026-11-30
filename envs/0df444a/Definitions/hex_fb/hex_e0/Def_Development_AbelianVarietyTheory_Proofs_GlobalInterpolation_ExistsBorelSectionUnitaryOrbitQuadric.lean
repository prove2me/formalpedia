-- Prove2me | Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:39.247903+00:00
-- url     : https://prove2.me/theorems/fbe09b2b-70b5-4c87-ba88-bfd675d21dfc
-- title:
--   Exists Borel Section Unitary Orbit Quadric
-- statement:
--   Definitions and structural lemmas for Exists Borel Section Unitary Orbit Quadric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsBorelSectionUnitaryOrbitQuadric.lean

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
namespace GlobalTheory.QuadricSection
section general
variable {n : Type} [Fintype n] [DecidableEq n]
def coef (J : Matrix n n ℂ) (x y : n → ℂ) : ℂ := star (x - y) ⬝ᵥ (J *ᵥ x)
def qrefl (J : Matrix n n ℂ) (x y : n → ℂ) : Matrix n n ℂ :=
  1 - (coef J x y)⁻¹ • vecMulVec (x - y) (star (x - y) ᵥ* J)
end general
open GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open Classical in

def sectMat {P Q : ℕ} (β : ℝ) (x₀ y : Sp P Q) : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ :=
  if qf y = β then
    (if coef (Formalism.UG.Jpq P Q) x₀ y = 0 then -qrefl (Formalism.UG.Jpq P Q) x₀ (-y)
      else qrefl (Formalism.UG.Jpq P Q) x₀ y)
  else 1
end GlobalTheory.QuadricSection


