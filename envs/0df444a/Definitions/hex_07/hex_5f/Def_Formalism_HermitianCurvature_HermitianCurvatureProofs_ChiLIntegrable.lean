-- Prove2me | Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:55:38.578997+00:00
-- url     : https://prove2.me/theorems/075f18de-d383-544c-9008-5c54788b7dfe
-- title:
--   Chi LIntegrable
-- statement:
--   Definitions and structural lemmas for Chi LIntegrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChiLIntegrable.lean

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBM
section inst
variable {k r : ℕ} (σ : Equiv.Perm (Fin r))
instance borelRC : BorelSpace (U.RC k r 0) := Prod.borelSpace
instance borelXiH : BorelSpace (U.XiH r 0 σ) := by
  have : BorelSpace ((U.LW σ → ℂ) × (G.UT r → ℂ)) := Prod.borelSpace
  have : BorelSpace ((Fin 0 → Fin r → ℂ) × (Fin r → Fin 0 → ℂ)) := Prod.borelSpace
  exact Prod.borelSpace
instance borelXi : BorelSpace (U.Xi k r 0 0 σ) := by
  have : BorelSpace (U.RC k r 0 × U.RC k r 0) := Prod.borelSpace
  have := borelXiH (r := r) σ
  exact Prod.borelSpace
end inst
section cont
variable {k r : ℕ}
def gaX (σ : Equiv.Perm (Fin r)) (d : Fin r → ℂ) (γ : B.Mat k 0) (ξ : U.Xi k r 0 0 σ) : B.Mat k (r + 0 + 0) :=
  U.gaXi k 0 σ d ξ (fun a => a.elim0) γ
instance muXi_sfinite (σ : Equiv.Perm (Fin r)) : SFinite (U.muXi k r 0 0 σ) := by
  unfold U.muXi; infer_instance
end cont
section inner
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
def conjL (S : B.RealPlaceData k r Wp Wq) (h h' : Mt k r) : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  (ContinuousLinearMap.compL ℂ Wq Wp Wp (S.π (Matrix.of h))).comp
    ((ContinuousLinearMap.compL ℂ Wq Wq Wp).flip (S.π' (Matrix.of h')⁻¹))
end inner
end Formalism.FourierDecayAlt.P.PBM


