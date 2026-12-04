-- Prove2me | Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:21:39.651601+00:00
-- url     : https://prove2.me/theorems/da4f675b-91ed-5267-bb5b-15143d3b37dd
-- title:
--   Adjoint Corner Scaled Single Comm
-- statement:
--   Definitions and structural lemmas for Adjoint Corner Scaled Single Comm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section blocks
variable {j : ℕ}
end blocks
section units
variable {k r j : ℕ}
end units
section linear
variable {k j ρ : ℕ}
end linear
section conjug
variable {k r j : ℕ}
def hM (k r j : ℕ) (hj : j + 1 ≤ r) (x y : Fin (j + 1)) (s : ℂ) : B.Mat k r :=
  s • Matrix.single (eI k r ⟨x.val, by omega⟩) (eI k r ⟨y.val, by omega⟩) (1 : ℂ) -
    star s • Matrix.single (esI k r ⟨y.val, by omega⟩) (esI k r ⟨x.val, by omega⟩) (1 : ℂ)
def nN (k r j : ℕ) (hj : j + 1 ≤ r) (a : Fin j → ℂ) : B.Mat k r :=
  ∑ b : Fin j, (a b • Matrix.single (esI k r ⟨j, by omega⟩) (esI k r ⟨b, by omega⟩) (1 : ℂ) -
    conj (a b) • Matrix.single (eI k r ⟨b, by omega⟩) (eI k r ⟨j, by omega⟩) (1 : ℂ))
end conjug
section blk2alg
variable {j : ℕ}
end blk2alg
section conjx0
variable {k r j : ℕ}
end conjx0
section conjfinal
variable {k r j : ℕ}
end conjfinal
end Formalism.FourierDecayAlt.P.LevelPointCoordinates


