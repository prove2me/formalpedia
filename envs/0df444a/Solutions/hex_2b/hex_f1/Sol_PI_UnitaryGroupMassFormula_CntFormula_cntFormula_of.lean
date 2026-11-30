-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.cntFormula_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:37.085192+00:00
-- url     : https://prove2.me/submissions/9bbe40aa-dded-4dce-81b5-7775272cd9c2

import Mathlib
import Definitions.hex_72.hex_ff.Def_Formalism_PeriodIntegrals_CntLocalParts
import Definitions.hex_36.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Development

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (h1 : OrbitFinite) (h2 : DensIndep) (h3 : DensMult) (h4 : MassAtUnif) :
    PI.CntLocalParts.FormulaAll := by
  unfold PI.CntLocalParts.FormulaAll
  intro D δ M hA L u u' hc F0 what₂ hr
  by_cases hex : ∃ ϖ₀ : (∀ p : PlF D, 𝒪[(D.s.atP p).Fp]), ∀ p, Irreducible (ϖ₀ p)
  · obtain ⟨ϖ₀, hϖ₀⟩ := hex
    obtain ⟨c, hc0, hcf⟩ := h4 D δ M hA L u u' hc F0 what₂ hr ϖ₀ hϖ₀
    refine ⟨c, ?_⟩
    unfold Formula
    refine ⟨hc0, fun ϖ hϖ Z => ⟨fun Λ hΛ => h1 D δ M hA L u u' hc F0 what₂ hr Z Λ hΛ, fun hpos => ?_⟩⟩
    refine ⟨h3 D δ M hA L u u' hc F0 what₂ hr ϖ hϖ Z hpos, ?_⟩
    rw [h2 D δ M hA L u u' hc F0 what₂ hr ϖ ϖ₀ hϖ hϖ₀ Z]
    exact hcf Z hpos
  · refine ⟨1, ?_⟩
    unfold Formula
    exact ⟨one_pos, fun ϖ hϖ _ => (hex ⟨ϖ, hϖ⟩).elim⟩
end PI.UnitaryGroupMassFormula.CntFormula
