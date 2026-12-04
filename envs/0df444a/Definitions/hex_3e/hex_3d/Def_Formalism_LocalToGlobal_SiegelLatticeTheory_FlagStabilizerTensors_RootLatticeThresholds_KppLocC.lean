-- Prove2me | Definitions.hex_3e.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocC
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:17:43.030481+00:00
-- url     : https://prove2.me/theorems/3e3dbe8f-55ea-5369-ac8e-e67479f43737
-- title:
--   Kpp Loc C
-- statement:
--   Definitions and structural lemmas for Kpp Loc C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppLocC.lean

import Mathlib
import Definitions.hex_83.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocS
import Theorems.hex_be.hex_07.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_bwd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Finset
open scoped TensorProduct
namespace Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
  Formalism.L2.SG.Pf.AllRowsKpp Formalism.MainNotions.ArithmeticCylinders
variable {D : D7} (X : HidaSetting D)
def argC (x : X.B.I.Gf) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F :=
  (∑ a, hA X.B.I (X.f0 a) (X.B.I.fmat x *ᵥ nxt X.e0 X.z0 a)) +
    ∑ i : Fin D.R.k, if h : i.1 + 1 < D.R.k then hA X.B.I (X.bwd i) (X.B.I.fmat x *ᵥ X.bw ⟨i.1 + 1, h⟩) else 0
variable {w : HeightOneSpectrum (𝓞 X.B.I.E)} {p : ℕ}
def tW (ob : Bool) (N : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod p)) : ZMod p :=
  (∑ a : Fin D.R.rS, if h : a.1 + 1 < D.R.rS then N (xI (hrD D) a) (xI (hrD D) ⟨a.1 + 1, h⟩)
      else N (xI (hrD D) a) (zI (hrD D))) +
    ∑ i : Fin D.R.k, if h : i.1 + 1 < D.R.k then (if ob then N (wI (hrD D) i) (wI (hrD D) ⟨i.1 + 1, h⟩) else 0) else 0
def tWc (ob : Bool) (N' : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod p)) : ZMod p :=
  (∑ a : Fin D.R.rS, if h : a.1 + 1 < D.R.rS then N' (yI (hrD D) (rv ⟨a.1 + 1, h⟩)) (yI (hrD D) (rv a))
      else -N' (zI (hrD D)) (yI (hrD D) (rv a))) +
    ∑ i : Fin D.R.k, if h : i.1 + 1 < D.R.k then
      (if ob then 0 else N' (wI (hrD D) (rv ⟨i.1 + 1, h⟩)) (wI (hrD D) (rv i))) else 0
end Formalism.L2.SG.Pf.KppLoc


