-- Prove2me | solution 1 for GlobalTheory.FibrePull.exists_fpts_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:28:33.302299+00:00
-- url     : https://prove2.me/submissions/1762ab6b-b025-4197-9561-fa1dcac67224

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFptsPull
import Theorems.hex_cd.hex_1c.Thm_GlobalTheory_FibrePull_exists_fpts
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibrePull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
namespace GlobalTheory.FibrePull
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (V : Type) [AddCommGroup V] (act : 𝓞 E → V → V) (I : ℕ → Type) (φ : ∀ j, I j → V → F) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l bb s) (y : Sp F ⟶ S) (s' : Sp F ⟶ Sp B) (Θ : FPts act o.t y φ), y ≫ s = s' → ∃ (o' : Obj D l bb s') (m : ObjMap o' o y) (w : LB.Iso o'.t.PP.L (o.t.PP.L.pull m.toSABMap.φ)) (Θ' : FPts act o'.t (𝟙 _) φ), IsRigIso m.toSABMap.cm o'.t.PP o.t.PP w ∧ (∀ v, (Θ'.x v).left ≫ m.toSABMap.φ = (Θ.x v).left ∧ ∀ j j', ⊤ ≤ (Θ'.x v).left ⁻¹ᵁ (LB.div (o.t.PP.L.pull m.toSABMap.φ) o'.t.PP.L).U (fun _ => j, j') → Θ.τ v j = valR (Θ'.x v).left _ (w.s (fun _ => j, j')).val * Θ'.τ v j') ∧ ∀ k ψ (p : Over.mk y ⟶ o.t.G) (p' : Over.mk (𝟙 (Sp F)) ⟶ o'.t.G), 1 ≤ k → p'.left ≫ m.toSABMap.φ = p.left → Θ.Lev k p ψ → Θ'.Lev k p' ψ := by
  intro _ _ E _ _ _ H _ D l B _ bb F _ _ _ V _ act I φ S s o y s' Θ hy
  obtain ⟨o', ⟨m⟩⟩ := obj_pull E H D l B B bb bb (RingHom.id B) S (Sp F) s s' y rfl rfl (by
    rw [hy]; exact (Category.comp_id _).symm.trans (congrArg _ (Spec.map_id _).symm)) o
  obtain ⟨w, h₁, h₂, -⟩ := m.toSABMap.lin
  obtain ⟨Θ', r₁, r₂⟩ := exists_fpts m.toSABMap w ⟨h₁, h₂⟩ (𝟙 _) y (Category.id_comp _) Θ
  exact ⟨o', m, w, Θ', ⟨h₁, h₂⟩, r₁, fun k ψ p p' _ => r₂ k ψ p p'⟩
end GlobalTheory.FibrePull
