-- Prove2me | solution 1 for PI.VolSemiDirect.W.Pi_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:41:34.874917+00:00
-- url     : https://prove2.me/submissions/83b3b7b6-d91f-4357-96b6-932d75a50646

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_e3.hex_41.Thm_P2M_PI_VolSemiDirect_W_ratV_add__4ac2373f6299
import Theorems.hex_7c.hex_31.Thm_PI_VolSemiDirect_W_ratV_pU
import Theorems.hex_44.hex_5b.Thm_PI_VolSemiDirect_W_ratV_pW
import Theorems.hex_65.hex_2c.Thm_PI_VolSemiDirect_W_lin_rat
import Theorems.hex_36.hex_4d.Thm_PI_VolSemiDirect_W_PG_Dat_Pi_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
variable (R : Type) [CommRing R] [Algebra F R]
namespace PI.VolSemiDirect.W
theorem _root_.solution (g : HA R σ J) (γ : GL (Fin M) E)
    (hγ : Formalism.UG.bc (inclR (F := F) R) γ = (g : HR R σ J).1) (v : Fin M → E) :
    (datR R σ J P T).Pi (lin R σ J g) (ratV (F := F) R v) =
      ratV (F := F) R ((datE σ J P T).Pi (Matrix.mulVecLin (γ : Matrix (Fin M) (Fin M) E)) v) := by
  rw [PG.Dat.Pi_apply, PG.Dat.Pi_apply, ratV_pW, lin_rat R g γ hγ, ratV_pW, ratV_pU, ratV_add']
  rfl
end PI.VolSemiDirect.W
