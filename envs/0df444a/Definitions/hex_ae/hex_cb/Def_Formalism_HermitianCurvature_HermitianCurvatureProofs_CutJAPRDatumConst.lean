-- Prove2me | Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:54:48.373387+00:00
-- url     : https://prove2.me/theorems/aecb33d9-1d0f-5a03-bc39-31abcd022e47
-- title:
--   Cut JAPRDatum Const
-- statement:
--   Definitions and structural lemmas for Cut JAPRDatum Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRDatumConst.lean

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
namespace DC
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
section block
variable {k : ℕ}
def sR (T T' : ℝ) (ζ : ℂ) : ℝ := Real.sqrt (Complex.normSq ζ / (T * T') - 1)
end block
section big
variable {k r : ℕ}
def EE (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  jV k r (gA k (wbPart k r z) (Tz k r z) *ᵥ Pi.single 0 1)
def EE' (k r : ℕ) (z' : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ :=
  jV k r ((gB k (wbPart k r z') (Tz k r z'))⁻¹ *ᵥ Pi.single 0 1)
variable {z z' : Fin (2 * r + k + 1) → ℂ}
def uu (k r : ℕ) (z' : Fin (2 * r + k + 1) → ℂ) (j : Fin (2 * r + k + 1)) : Fin (2 * r + k + 1) → ℂ :=
  SSn.prWv k r z' (Pi.single j 1) - herm (Hpk k r) (SSn.prWv k r z' (Pi.single j 1)) (-EE' k r z') • (-EE' k r z')
end big
end DC
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR


