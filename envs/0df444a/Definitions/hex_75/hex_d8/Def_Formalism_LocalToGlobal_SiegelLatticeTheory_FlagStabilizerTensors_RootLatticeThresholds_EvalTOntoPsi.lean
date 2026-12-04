-- Prove2me | Definitions.hex_75.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoPsi
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoPsi
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T14:40:59.439419+00:00
-- url     : https://prove2.me/theorems/75d802b4-4745-5c20-92b0-bf1c3d741c05
-- title:
--   Eval TOnto Psi
-- statement:
--   Definitions and structural lemmas for Eval TOnto Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTOntoPsi.lean

import Mathlib
import Definitions.hex_80.hex_42.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoExt
import Definitions.hex_44.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_AutoReg
import Definitions.hex_ee.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTEquiv
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
import Definitions.hex_c7.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsJoinPinned
import Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
import Theorems.hex_ff.hex_18.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_tens
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict Formalism.MainNotions.LeviCoordinates
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Formalism.L2.SG.EvalTOntoPsi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.EvalTOntoExt
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {ι : GA D (D.sp.Y 0) ≃* X.B.I.GA} {t : GA D (D.sp.Y 0)}
  {μ : Measure (GA D (D.sp.Y 0))} {c : ℝ}
section Pull
variable (hιs : Measurable ι.symm) (hι : Measurable ι) (hc : 0 < c)
  (hmap : Measure.map ι.symm (X.B.I.muA X.B.μf) = ENNReal.ofReal c • μ) (hH : μ.IsHaarMeasure)
include hιs hι hc hmap hH
end Pull
section P
open Classical
variable {S : D.what₂.Tau → SPar} {M : DSModel (D.sp.Y 0) S} (U : ∀ v, X.B.H v ≃ₗᵢ⋆[ℂ] M.H (X.pl v))
def P (v : M.Vec) : X.B.Hs := X.B.tens fun v' => (U v').symm (v (X.pl v'))
end P
section Psi
open Classical
def psi {S : D.what₂.Tau → SPar} {M : DSModel (D.sp.Y 0) S} (U : ∀ v, X.B.H v ≃ₗᵢ⋆[ℂ] M.H (X.pl v))
    (Φ : X.B.Hs →L[ℂ] L2X X) (ι : GA D (D.sp.Y 0) ≃* X.B.I.GA) (t : GA D (D.sp.Y 0)) (v : M.Vec)
    (h : GA D (D.sp.Y 0)) : ℂ :=
  star (ext0 X (Φ (P U v)) (ι (h * t⁻¹)))
variable {S : D.what₂.Tau → SPar} {M : DSModel (D.sp.Y 0) S} {U : ∀ v, X.B.H v ≃ₗᵢ⋆[ℂ] M.H (X.pl v)}
  {Φ : X.B.Hs →L[ℂ] L2X X}
variable (hιs : Measurable ι.symm) (hι : Measurable ι) (hc : 0 < c)
  (hmap : Measure.map ι.symm (X.B.I.muA X.B.μf) = ENNReal.ofReal c • μ) (hH : μ.IsHaarMeasure)
include hιs hι hc hmap hH
end Psi
end Formalism.L2.SG.EvalTOntoPsi
end


