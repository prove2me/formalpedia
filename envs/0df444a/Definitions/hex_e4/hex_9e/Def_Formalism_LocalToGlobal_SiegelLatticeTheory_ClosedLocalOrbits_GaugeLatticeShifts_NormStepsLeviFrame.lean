-- Prove2me | Definitions.hex_e4.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviFrame
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:55:23.035697+00:00
-- url     : https://prove2.me/theorems/e49e38b9-29d4-5163-834a-57d333dd005e
-- title:
--   Norm Steps Levi Frame
-- statement:
--   Definitions and structural lemmas for Norm Steps Levi Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormStepsLeviFrame.lean

import Mathlib
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
namespace Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LeviFramePf
open Formalism.L2.SG.Pf.unitaryCongruence
section Gen
variable (I : AutInst) (g : ℕ)
end Gen
section Eps
variable {I : AutInst} {g : ℕ} {ε : I.E ⊗[I.F] Af I.F}
end Eps
section Proj
variable (I : AutInst) {ι : Type} [Fintype ι] [DecidableEq ι] (ε : I.E ⊗[I.F] Af I.F) (uR : ι → VA I)
  (Q : Matrix ι ι (I.E ⊗[I.F] Af I.F))
def lfCf (y : VA I) : ι → I.E ⊗[I.F] Af I.F := ε • (Q *ᵥ fun l => hA I (uR l) y)
def lfProj (y : VA I) : VA I := ε • y - ∑ k, lfCf I ε uR Q y k • uR k
def lfGram : Matrix ι ι (I.E ⊗[I.F] Af I.F) := Matrix.of fun k l => hA I (uR k) (uR l)
end Proj
def hyperbolicMinusOneMatrix (A : Type*) [Ring A] (r : ℕ) : Matrix ((Fin r ⊕ Fin r) ⊕ Unit) ((Fin r ⊕ Fin r) ⊕ Unit) A :=
  Matrix.of (Sum.elim
    (Sum.elim (fun a => Sum.elim (Sum.elim (fun _ => 0) (fun b => if a = b then 1 else 0)) (fun _ => 0))
      (fun a => Sum.elim (Sum.elim (fun b => if a = b then 1 else 0) (fun _ => 0)) (fun _ => 0)))
    (fun _ => Sum.elim (fun _ => 0) (fun _ => -1)))
section HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
def lfUR : (Fin D.R.rS ⊕ Fin D.R.rS) ⊕ Unit → VA X.B.I :=
  Sum.elim (Sum.elim (fun a => incl X.B.I (X.eR a)) (fun a => incl X.B.I (X.fR a)))
    (fun _ => X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (X.zR u))
def referenceFrameFamily : (Fin D.R.rS ⊕ Fin D.R.rS) ⊕ Unit → VA X.B.I :=
  Sum.elim (Sum.elim X.e0 X.f0) (fun _ => X.z0)
end HidaSetting
end LeviFramePf
namespace LeviOntoSPf
open LeviFramePf
end LeviOntoSPf
end Formalism.L2.SG.Pf.NormSteps


