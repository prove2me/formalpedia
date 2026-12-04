-- Prove2me | solution 1 for CompanionTheory.KM.Cris.qFrob_eq_schMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:27.583562+00:00
-- url     : https://prove2.me/submissions/fa86d578-3f2d-4b99-900f-83892c071eb1

import Definitions.hex_08.hex_ae.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_KatzMessingT
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_3a.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_KatzMessingTheorem_QFrobEqSchMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison
open CompanionTheory CompanionTheory.KM CompanionTheory.KM.Cris
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p]
variable {p}
namespace CompanionTheory.KM.Cris
theorem _root_.solution {f : ℕ} (hq : Fintype.card k = p ^ f) {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k))
    (u : X ⟶ X) (hu : u ≫ q = q)
    (hF : ∀ (B₀ : CommRingCat.{0}) (y : Spec B₀ ⟶ X), y ≫ u = Spec.map (CommRingCat.ofHom (frbq p f (p_zero p q y))) ≫ y) :
    qFrob hq q = B.schMap u hu := by
  have e : (qFrob hq q).u = (B.schMap u hu).u := by
    ext B₀ y
    exact (hF B₀ y).symm
  cases h : qFrob hq q
  cases h' : B.schMap u hu
  rw [h, h'] at e
  cases e
  rfl
end CompanionTheory.KM.Cris
