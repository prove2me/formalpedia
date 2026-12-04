-- Prove2me | Definitions.hex_bd.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoEqv
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoEqv
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T14:57:15.95863+00:00
-- url     : https://prove2.me/theorems/bd961a4c-971f-51bb-8370-a5f8341d19b1
-- title:
--   Eval TOnto Eqv
-- statement:
--   Definitions and structural lemmas for Eval TOnto Eqv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/EvalTOntoEqv.lean

import Mathlib
import Definitions.hex_75.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTOntoPsi
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Theorems.hex_aa.hex_77.Thm_Formalism_IndefR_SchurOrthogonalityAlt_isUnit_of_mem_UJ
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.S
open Formalism.MainNotions.StandardLattice Matrix
open scoped InnerProductSpace ComplexConjugate ENNReal TensorProduct
namespace Formalism.L2.SG.EvalTOntoEqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.EvalTOntoExt Formalism.L2.SG.EvalTOntoPsi Classical
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {ι : GA D (D.sp.Y 0) ≃* X.B.I.GA} {t : GA D (D.sp.Y 0)}
  {μ : Measure (GA D (D.sp.Y 0))} {c : ℝ} {S : D.what₂.Tau → SPar} {M : DSModel (D.sp.Y 0) S}
  {U : ∀ v, X.B.H v ≃ₗᵢ⋆[ℂ] M.H (X.pl v)} {Φ : X.B.Hs →L[ℂ] L2X X}
def single (v' : NumberField.InfinitePlace X.B.I.F) (m : Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ)
    (hm : m ∈ UJset (X.B.I.ε v')) : X.B.I.Ginf :=
  Function.update 1 v' ⟨(Formalism.IndefR.SchurOrthogonalityAlt.isUnit_of_mem_UJ (X.B.I.ε v') hm).unit, hm⟩
end Formalism.L2.SG.EvalTOntoEqv
end


