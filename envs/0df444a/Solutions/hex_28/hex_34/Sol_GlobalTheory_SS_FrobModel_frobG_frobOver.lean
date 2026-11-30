-- Prove2me | solution 1 for GlobalTheory.SS.FrobModel.frobG_frobOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:39:18.116529+00:00
-- url     : https://prove2.me/submissions/cbb7692b-764b-40f7-97fd-33700f1c3f67

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Theorems.hex_31.hex_6c.Thm_GlobalTheory_SS_FrobModel_frobOver_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.FrobModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
namespace GlobalTheory.SS.FrobModel
theorem _root_.solution {k : Type} [Field k] [Fintype k] (G : Over (Sp k)) [GrpObj G] :
    FrobG G (frobOver G) (Fintype.card k) := by
  refine ⟨⟨?_, ?_⟩, fun U _ f => ⟨1, le_rfl, ?_⟩⟩
  · rw [← frobOver_comm, toUnit_unique (frobOver _) (𝟙 _), Category.id_comp]
  · rw [← frobOver_comm]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [frobOver_comm]
  · have key : ∀ φ : G.left ⟶ G.left, φ = absFrob G →
        ∃ h : U = φ ⁻¹ᵁ U, (φ.appLE U U h.le).hom f = f ^ (Fintype.card k ^ 1) := by
      rintro _ rfl
      refine ⟨rfl, ?_⟩
      rw [pow_one]
      exact rs_self (X := G.left) le_rfl (f ^ Fintype.card k)
    exact key _ (by rw [pow_one]; rfl)
end GlobalTheory.SS.FrobModel
