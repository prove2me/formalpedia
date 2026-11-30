-- Prove2me | solution 1 for GlobalTheory.KeyPow.gs_pull_of_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:03:47.734863+00:00
-- url     : https://prove2.me/submissions/aaef069c-e785-4b8d-bdac-7eec0d9fdcbf

import Mathlib
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ad.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsGrpPullbackPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.KeyPow
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H] {j : ℕ}
namespace GlobalTheory.KeyPow
theorem _root_.solution {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {φ : X' ⟶ X} (w : LB.Iso L' (L.pull φ)) (s : L.Sec)
    (s' : L'.Sec) (H : ∀ (c : (L.pull φ).ι) (i : L'.ι) (h : (L.pull φ).U c ⊓ L'.U i ≤ φ ⁻¹ᵁ L.U (c PUnit.unit)),
      (φ.appLE _ _ h).hom (s.f (c PUnit.unit)) =
        (show Γ(X', (L.pull φ).U c ⊓ L'.U i) from (w.s (c, i)).val) * resG _ inf_le_right (s'.f i))
    {Z : Scheme.{0}} (r : Z ⟶ X') (z : Z) (c : L.ι) (i : L'.ι) (h₁ : φ (r z) ∈ L.U c) (h₂ : r z ∈ L'.U i) :
    gs (r ≫ φ) z _ (s.f c) = (gw w r z c i).val * gs r z _ (s'.f i) := by
  have hm : r z ∈ (L.pull φ).U (fun _ => c) ⊓ L'.U i := ⟨mem_pull.2 h₁, h₂⟩
  have e := congrArg (gs r z _) (H (fun _ => c) i fun y hy => mem_pull.1 hy.1)
  rw [gs_mul r z _ hm, gs_res r z _ hm] at e
  exact (gs_appLE _ _ _ _ r z hm _).symm.trans (e.trans (congrArg (· * _) (gs_unit r z _ hm _)))
end GlobalTheory.KeyPow
