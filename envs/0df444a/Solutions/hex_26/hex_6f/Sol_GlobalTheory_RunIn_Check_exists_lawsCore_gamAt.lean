-- Prove2me | solution 1 for GlobalTheory.RunIn.Check.exists_lawsCore_gamAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:55.763218+00:00
-- url     : https://prove2.me/submissions/c17a26b5-a803-493b-965a-a8f7699a213a

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongrOfDvdModulus
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_c4.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonal
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsLawsCoreGamAt
import Theorems.hex_8d.hex_6d.Thm_GlobalTheory_RunIn_Check_mem_of_modelBase
import Theorems.hex_a6.hex_50.Thm_Formalism_L2_Pj_lawsCore_coreOfP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.Check
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.RunIn.Check
theorem _root_.solution {hN : N1c} {Q : Par D} {hpq : ∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q}
    (L : LawsRemainingRows hN Q hpq) (hQ : Q.Pins) : ∃ T : Core D, T.Q = Q ∧ LawsCore T ∧ GamAt T := by
  have hex : ∀ j (σ : Q.c.F →+* ℂ), ∃ p : PkgT Q j σ, InR D j → GoodEmb Q.c σ → PkgOK2 Q j σ p ∧
      ∀ k (γ : GL (Fin D.R.r) D.host.E), IsUStab (p.1.X k).Gm (p.1.X k).Λ γ →
        (∀ x ∈ (p.1.X k).Λ, ∃ y ∈ (p.1.X k).Λ,
          Matrix.mulVec (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E) x - x = (Q.l.M : D.host.E) • y) →
        γ ∈ (p.1.X k).Γ := by
    intro j σ
    by_cases hj : InR D j
    · by_cases hσ : GoodEmb Q.c σ
      · refine ⟨pkgJ (L.pkg j hj σ hσ), fun _ _ => ⟨pkgJ_ok _ (L.allTest j hj) (xiConst_holds D) (L.wtC j hj σ hσ)
          (muOK_one (L.pkg j hj σ hσ).unitFr), fun k γ hγ h => ?_⟩⟩
        exact mem_of_modelBase (L.pkg j hj σ hσ).modelEx.choose_spec.1 (hQ.2.1.2 ▸ one_dvd _) k γ hγ h
      · exact ⟨Classical.choice (L.dataAll j σ), fun _ h => absurd h hσ⟩
    · exact ⟨Classical.choice (L.dataAll j σ), fun h => absurd h hj⟩
  choose pk hpk using hex
  exact ⟨coreOfP Q pk L.half.choose, rfl,
    lawsCore_coreOfP L.toBaseRows pk (fun j hj σ hσ => (hpk j σ hj hσ).1) hQ,
    fun j hj σ hσ => (hpk j σ hj hσ).2⟩
end GlobalTheory.RunIn.Check
