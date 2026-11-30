-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.family_packet_iff_local_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:05:51.708136+00:00
-- url     : https://prove2.me/submissions/81ebc928-7cbb-4e9e-ba44-6ec89a54e12e

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_91.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_family_statement_iff_local_models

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
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
open Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices Formalism.MainNotions Formalism.MainNotions.S
variable {D : Formalism.BasicNotions.D7}
variable {eps : ℝ} (Fm : FamP eps) {Y : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), TermLocs (Fm.D x i) (Y x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ) :
    KudlaFamilyStatement Fm X cN ↔ (AdmF Fm X cN →
      OwnEv Fm fun _ _ x i => ∀ hx : Fm.x1 < x, LocalGeneratorsModelsAgree (Fm.D x i) (X x hx i) (cN x i)) :=
  ⟨fun h hA => (family_statement_iff_local_models Fm X cN hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1).1 (h hA),
    fun h hA => (family_statement_iff_local_models Fm X cN hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1).2 (h hA)⟩
end Formalism.MainNotions.BridgeLemma
