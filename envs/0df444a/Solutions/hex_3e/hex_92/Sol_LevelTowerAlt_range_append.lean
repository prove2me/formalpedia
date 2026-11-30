-- Prove2me | solution 1 for LevelTowerAlt.range_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:05:00.31802+00:00
-- url     : https://prove2.me/submissions/a202334c-ebeb-47c2-a0ed-6823e4e90afc

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
namespace LevelTowerAlt
theorem _root_.solution {α : Type} {r k : ℕ} (w : Fin r → α) (q : Fin k → α) :
    Set.range (Fin.append w q) = Set.range w ∪ Set.range q := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun a => ?_) (fun c => ?_) i
    · exact Or.inl ⟨a, (Fin.append_left _ _ _).symm⟩
    · exact Or.inr ⟨c, (Fin.append_right _ _ _).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨_, Fin.append_left _ _ a⟩
    · exact ⟨_, Fin.append_right _ _ c⟩
end LevelTowerAlt
