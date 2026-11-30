-- Prove2me | solution 1 for Formalism.L2.SG.RowsDef.RowsAut.D_eq_finrank_HH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:35.116543+00:00
-- url     : https://prove2.me/submissions/d96266e5-1214-4101-b8ac-0adeb728a14d

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Theorems.hex_92.hex_45.Thm_Formalism_L2_SG_RowsDef_finrank_HH_eq_Dcount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsDef
open Formalism.MainNotions.S Formalism.L2.SG.ProjRows
open Formalism.MainNotions.S
namespace Formalism.L2.SG.RowsDef
namespace RowsAut
theorem _root_.solution (hB : RowsBij) (B : RowsAut) (dv : InfinitePlace B.I.F → ℝ)
    (hU : ∀ v, IsURepOn (UJset (B.I.ε v)) (B.σ v)) (hIrr : ∀ v, IsIrredOn (UJset (B.I.ε v)) (B.σ v))
    (hF : ∀ v, IsFdeg (Formalism.REAL.muG (B.I.ε v)) (B.σ v) (dv v)) (hw : ∀ v, ‖B.w v‖ = 1)
    (hint : ∀ v, Integrable (phLoc (ε := B.I.ε v) (B.σ v) (B.w v) (dv v)) (Formalism.REAL.muG (B.I.ε v)))
    (T : B.I.L2 B.μf B.fund →L[ℂ] B.I.L2 B.μf B.fund)
    (hT : IsOpInt (muInf B.I) (fun g => B.R (g, 1)) (phInf B.I B.σ B.w dv) T) :
    B.D = Module.finrank ℂ (HHB B T) ∧
      Nonempty (B.I.eHom B.σs B.μf B.fund B.R B.Re ≃ₗ[ℂ] HHB B T) := by
  obtain ⟨hinj, hran⟩ := hB B.I B.μf B.fund B.fund_spec B.R B.R_spec B.e B.Re B.Re_spec B.H B.σ dv B.w
    hU hIrr hF hw hint T hT B.Hs B.σs B.tens B.tens_spec
  exact ⟨(finrank_HH_eq_Dcount hinj hran).symm, ⟨eHomEquivHH hinj hran⟩⟩
end RowsAut
end Formalism.L2.SG.RowsDef
