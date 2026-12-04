-- Prove2me | solution 1 for GlobalTheory.TransitionUnique.isTransition_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:04.965706+00:00
-- url     : https://prove2.me/submissions/43c63434-b3c2-467e-b154-6a04636b62ea

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_28.hex_32.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CyclotomicRootsOfUnity
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DominatesLiftUnique
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_03.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsTransitionUnique
import Theorems.hex_d2.hex_3b.Thm_GlobalTheory_TransitionUnique_isDominant_j
import Theorems.hex_dd.hex_c5.Thm_GlobalTheory_TransitionUnique_isReduced_XF
import Theorems.hex_1e.hex_96.Thm_GlobalTheory_TransitionUnique_map_unique
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_cf.hex_01.Thm_GlobalTheory_ModelRelProbe_j_over
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ad.hex_95.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mono_spMap_subtype
import Theorems.hex_28.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_projProper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.TransitionUnique
open GlobalTheory.ModelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.TransitionUnique
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l l₂ : Level H) (Xo : Moduli D l) (Xo₂ : Moduli D l₂) (c : Coeff l) (c₂ : Coeff l₂) (W : ValuationSubring ℂ) (Y : Model Xo c (c.V W).subtype) (Y₂ : Model Xo₂ c₂ (c₂.V W).subtype) (b : c.V W →+* c₂.V W) (π π' : Y₂.X ⟶ Y.X), c.F ≤ c₂.F → IsIncl b → IsTransition Y Y₂ b π → IsTransition Y Y₂ b π' → π = π' := by
  intro E _ _ _ H D l l₂ Xo Xo₂ c c₂ W Y Y₂ b π π' _ _ h h'
  obtain ⟨p, mu, r, h₁, h₂, -, h₃, h₄, h₅⟩ := h
  obtain ⟨p', mu', r', h₁', h₂', -, h₃', h₄', h₅'⟩ := h'
  have e : π ≫ Y.s = Y₂.s ≫ spMap b := by
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition]
  have e' : π' ≫ Y.s = Y₂.s ≫ spMap b := by
    rw [← h₁', ← h₂', Category.assoc, Category.assoc, pullback.condition]
  have := mono_spMap_subtype (c.V W)
  have hr : r ≫ pullback.snd _ _ = r' ≫ pullback.snd _ _ := by
    rw [← cancel_mono (spMap (c.V W).subtype), Category.assoc, Category.assoc, ← ModelRelProbe.j_over Y,
      ← Category.assoc, ← Category.assoc, ← h₃, ← h₃', Category.assoc, Category.assoc, e, e']
  obtain ⟨n, hn⟩ := LevelCover.sab_comp Y₂.m mu h₃
  obtain ⟨n', hn'⟩ := LevelCover.sab_comp Y₂.m mu' h₃'
  obtain ⟨ν, hν⟩ := LevelCover.sab_cancel Y.m n r rfl
  obtain ⟨ν', hν'⟩ := LevelCover.sab_cancel Y.m n' r' rfl
  have := isReduced_XF Xo₂ c₂
  have hrr : r = r' := map_unique Y ν ν' hr
    (fun a => ⟨_, LevelCover.sec_cancel ν Y.m _ _ (by rw [hν, hn]; exact h₄ a),
      LevelCover.sec_cancel ν' Y.m _ _ (by rw [hν', hn']; exact h₄' a)⟩)
    (fun a => ⟨_, LevelCover.sec_cancel ν Y.m _ _ (by rw [hν, hn]; exact h₅ a),
      LevelCover.sec_cancel ν' Y.m _ _ (by rw [hν', hn']; exact h₅' a)⟩)
  have : ∀ x : Y₂.X, _root_.IsReduced (Y₂.X.presheaf.stalk x) := fun x ↦
    have := (Y₂.normal x).1
    inferInstance
  have := isReduced_of_isReduced_stalk Y₂.X
  have := projProper _ _ _ Y.proj
  have := isDominant_j Y₂
  exact ext_of_isDominant_of_isSeparated Y.s (e.trans e'.symm) Y₂.j (by rw [h₃, h₃', hrr])
end GlobalTheory.TransitionUnique
