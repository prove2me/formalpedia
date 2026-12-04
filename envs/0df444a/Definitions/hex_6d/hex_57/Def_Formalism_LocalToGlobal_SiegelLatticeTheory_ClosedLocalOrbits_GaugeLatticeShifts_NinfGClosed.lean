-- Prove2me | Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:34:42.750188+00:00
-- url     : https://prove2.me/theorems/6d57ac6f-87f6-5aed-8c40-1ee015f3faf4
-- title:
--   Ninf GClosed
-- statement:
--   Definitions and structural lemmas for Ninf GClosed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NinfGClosed.lean

import Mathlib
import Definitions.hex_2e.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdFormula
import Definitions.hex_a9.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarSubIsHaarS
import Definitions.hex_df.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FrameLocX
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_c4.hex_77.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_HG_closed
import Theorems.hex_60.hex_5e.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_NG_closed
import Theorems.hex_93.hex_f5.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_haarSub_isHaarS
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section SetM
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
def eV (v : InfinitePlace X.B.I.F) : Fin D.R.rS → Fin X.B.I.n → ℂ := fun a => rv X.B.I v (X.eR a)
def pV (v : InfinitePlace X.B.I.F) : Fin D.R.rS → Fin X.B.I.n → ℂ := fun a => rv X.B.I v (X.fR a)
def zV (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : Fin X.B.I.n → ℂ := rv X.B.I v (X.zR u)
def NGv (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : Subgroup (Formalism.REAL.UJ (X.B.I.ε v)) :=
  NilradicalHermitianFrames.NH.NG (X.B.I.ε v) (eV X v) (zV X u v)
def HGv (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : Subgroup (Formalism.REAL.UJ (X.B.I.ε v)) :=
  NilradicalHermitianFrames.NH.HG (X.B.I.ε v) (eV X v) (pV X v) (zV X u v)
def muNv (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : Measure (Formalism.REAL.UJ (X.B.I.ε v)) :=
  haarSub (NGv X u v) (NilradicalHermitianFrames.NH.NG_closed _ _ _)
def muHv (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : Measure (Formalism.REAL.UJ (X.B.I.ε v)) :=
  haarSub (HGv X u v) (NilradicalHermitianFrames.NH.HG_closed _ _ _ _)
def muSv (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : Measure (Formalism.REAL.UJ (X.B.I.ε v)) :=
  ((muNv X u v).prod (muHv X u v)).map (fun q => q.1 * q.2)
theorem muNv_haar (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) :
    IsHaarS (NLoc (X.B.I.ε v) (eV X v) (zV X u v)) (muNv X u v) :=
  haarSub_isHaarS _ _
theorem muHv_haar (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) :
    IsHaarS (HLoc (X.B.I.ε v) (eV X v) (pV X v) (zV X u v)) (muHv X u v) :=
  haarSub_isHaarS _ _
instance (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : SigmaFinite (muNv X u v) := (muNv_haar X u v).1.1
instance (u : D.what₂.Word) (v : InfinitePlace X.B.I.F) : SigmaFinite (muHv X u v) := (muHv_haar X u v).1.1
def NinfG (u : D.what₂.Word) : Subgroup X.B.I.Ginf := Subgroup.pi Set.univ (fun v => NGv X u v)
def HinfG (u : D.what₂.Word) : Subgroup X.B.I.Ginf := Subgroup.pi Set.univ (fun v => HGv X u v)
end SetM
end Formalism.L2.SG.RealObj.InfCut.ProductExactness


