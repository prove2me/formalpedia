-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.dfac_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:29:15.42391+00:00
-- url     : https://prove2.me/submissions/6458f613-89d2-427b-a43e-5887c7184e93

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (T T' : ℕ) (p : PlF D) {m s : ℕ} (hi : m + s = D.R.rS + 1) (hs2 : 2 ≤ s) (V : Point D.host.E (D.R.rS + 1))
    (v : List (D.host.E × ℕ)) (x : D.host.E) (hV : V.1 = v ++ [(sgn D (m + s) * x, s)]) :
    dfac M δ T T' p V = dph M δ T T' (m + s) s p x := by
  have hl : V.1.getLast? = some (sgn D (m + s) * x, s) := by
    rw [hV, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  unfold dfac dph
  rw [hl]
  rcases Nat.lt_or_ge s 3 with h3 | h3
  · obtain rfl : s = 2 := by omega
    rw [if_pos (show m + 2 = D.R.rS + 1 ∧ 2 = 2 from ⟨hi, rfl⟩)]
    rcases (D.s.atP p).split with _ | sg
    · rfl
    · rfl
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
    rw [if_neg (show ¬ (m + (k + 3) = D.R.rS + 1 ∧ k + 3 = 2) by omega)]
    rcases (D.s.atP p).split with _ | sg
    · rfl
    · rfl
end Formalism.L2.SG.Pf.LMK
