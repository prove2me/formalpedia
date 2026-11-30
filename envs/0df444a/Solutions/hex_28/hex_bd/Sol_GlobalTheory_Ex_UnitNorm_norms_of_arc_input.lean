-- Prove2me | solution 1 for GlobalTheory.Ex.UnitNorm.norms_of_arc_input
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:04:26.557384+00:00
-- url     : https://prove2.me/submissions/e8ee1a3a-6d6a-4587-8376-4a34c5ad6189

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_Ex_UnitNorm_exists_base
import Theorems.hex_97.hex_cf.Thm_GlobalTheory_Ex_UnitNorm_norm_th
import Theorems.hex_4b.hex_e4.Thm_GlobalTheory_Ex_UnitNorm_norm_txT
import Theorems.hex_71.hex_fa.Thm_GlobalTheory_Ex_UnitNorm_twist_int
import Theorems.hex_56.hex_9a.Thm_P2M_GlobalTheory_Ex_UnitNorm_norm___3d861e2f2b00
import Theorems.hex_8f.hex_37.Thm_P2M_GlobalTheory_Ex_UnitNorm_norm___bdd2aa2d37c2
import Theorems.hex_6d.hex_10.Thm_P2M_GlobalTheory_Ex_UnitNorm_norm___c51aa84f8306


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
namespace GlobalTheory.Ex.UnitNorm
theorem _root_.solution : AllA fun {_} _ _ _ {_} {_} {_} {_} {_} {_} _ {O'} _ _ {_} a => ∀ (C : Type) [NormedField C] [IsUltrametricDist C] [Algebra (FractionRing O') C], CExt O' ⊥ C → ∀ A : Lift a C, A.ν.IntN → (∀ χ, ‖(A.N.ψ χ : C)‖ = 1) ∧ (∀ m, Odd m → ∀ (p : A.N.QT (m ^ 2)) χ, ‖A.N.txT m p χ‖ ≤ 1) ∧ ∀ u : Cˣ, ‖(u : C)‖ < 1 → ∃ q : QuadraticMap ℤ A.N.X ℝ, (A.N.twist A.be u).Int q ∧ ∀ y, q y = -Real.log ‖(u : C)‖ * (A.be.be y y / 2) := by
  intro E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a _ C _ _ _ hC A ⟨S, hS, hν⟩
  obtain ⟨s, hs⟩ := exists_base hS hC.1
  have hθ := norm_θ hS hν hs
  have hσ := norm_σ hS hν hs
  have hth := norm_th hS hν hs
  have hψ := fun χ => norm_ψ hS hν hs χ (a.gen _)
  exact ⟨hψ, fun m hm p χ => norm_txT A.N hθ hσ hψ hth hm.pos.ne' p χ, twist_int A.N hθ hσ hψ hth A.be⟩
end GlobalTheory.Ex.UnitNorm
