-- Prove2me | Definitions.hex_1c.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegLiftOf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_DegLiftOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:46:38.653193+00:00
-- url     : https://prove2.me/theorems/1c33dcdd-ff67-5066-b1fe-a3c2b5b6589a
-- title:
--   Deg Lift Of
-- statement:
--   Definitions and structural lemmas for Deg Lift Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DegLiftOf.lean

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_c7.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLift
import Definitions.hex_17.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGFormJ
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section step
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j s : ℕ) (hj : j ≤ P.r)
  (w : List C.Letter) (h h' : C.LPt) (τ τ' : ℂ) (ha : D.ptSize (h ++ [(s, τ)]) = j)
  (ha' : D.ptSize (h' ++ [(s, τ')]) = j)
def Wl (ys : List ℝ) : ℂ :=
  KB.pairJ (p.form j hj w) ys (KB.slv p.T F j hj (KB.plusW ys w) (h ++ [(s, τ)]) ha)
    (KB.slv p.T F j hj (KB.minusW ys w) (h' ++ [(s, τ')]) ha')
end step
section final
end final
end Formalism.FourierDecayAlt.P.PBG


