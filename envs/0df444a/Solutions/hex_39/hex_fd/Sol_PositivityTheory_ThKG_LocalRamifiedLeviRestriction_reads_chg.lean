-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.reads_chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:10:05.870289+00:00
-- url     : https://prove2.me/submissions/ead7807c-7fd6-4613-860d-746dbcfccf35

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ChgApply
import Theorems.hex_9b.hex_95.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_chg_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W}
  {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {ι : ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin d) (Fv F v) → ℂ)} {T S S'}
    (hR : Reads v ι T S) {P : GL (Fin n) (Fv F v)} {Q : GL (Fin d) (Fv F v)} {s : ℂ}
    (hS : ∀ Φ Y, s * S Φ (P.1 * Y * Q.1) = S' (fun Y => s * Φ (P.1 * Y * Q.1)) Y) : Reads v (chg P Q s ι) T S' := fun φ hφ => by
  obtain ⟨φ₁, h1, h2, h3⟩ := hR φ hφ
  refine ⟨φ₁, h1, h2, funext fun Y => ?_⟩
  rw [chg_apply, h3, hS]
  rfl
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
