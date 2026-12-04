-- Prove2me | Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:21:19.378301+00:00
-- url     : https://prove2.me/theorems/525599bc-9e95-53ed-89a2-624285db92db
-- title:
--   Cut JASSn Geom At Gq
-- statement:
--   Definitions and structural lemmas for Cut JASSn Geom At Gq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
def dq (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    Fin (r + 1) → ℂ := fun a =>
  if h : a.val < r then c ⟨a.val, h⟩ else herm (Hpk k r) (bigCell k r c μ *ᵥ z') z
section gq
variable (z z' : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
def wq (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Fin (2 * r + k + 1) → ℂ :=
  Formalism.FourierDecayAlt.P.TwoByOneBlock.jV k r (μ⁻¹ *ᵥ Formalism.QuantumDeterminants.wbPart k r z)
end gq
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom


