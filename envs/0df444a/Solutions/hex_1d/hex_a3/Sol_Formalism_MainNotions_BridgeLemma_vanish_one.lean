-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.vanish_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:38:06.595386+00:00
-- url     : https://prove2.me/submissions/e2a72140-32a6-4c81-a2f6-3a2c45fe26a3

import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_40.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfLocalModelsApprox
import Theorems.hex_44.hex_af.Thm_Formalism_MainNotions_BridgeLemma_kind_snoc
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (m : ℕ) (hs : 1 ≤ 1) (hms : m + 1 = D.R.rS + 1) (T T' : ℕ)
    (h h' : Point D.host.E m) (t t' : D.host.E) (ht : t ≠ 0) (ht' : t' ≠ 0)
    (hK : Kglob δ M T T' (m + 1) (ptApp h t ht 1 hs) (ptApp h' t' ht' 1 hs) ≠ 0) : t = t' := by
  have hm : m = D.R.rS := by omega
  subst hm
  unfold Kglob at hK
  rw [dif_pos hms] at hK
  unfold KtopG at hK
  split_ifs at hK with hk
  · change kind (ptApp h t ht 1 hs) = kind (ptApp h' t' ht' 1 hs) at hk
    rw [kind_snoc h t ht hs, kind_snoc h' t' ht' hs] at hk
    exact Option.some.inj hk
  · exact absurd rfl hK
end Formalism.MainNotions.BridgeLemma
