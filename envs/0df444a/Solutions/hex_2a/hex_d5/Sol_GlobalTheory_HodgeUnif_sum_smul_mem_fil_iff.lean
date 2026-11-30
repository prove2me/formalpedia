-- Prove2me | solution 1 for GlobalTheory.HodgeUnif.sum_smul_mem_fil_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:31.983526+00:00
-- url     : https://prove2.me/submissions/646f05b3-1346-4292-8b07-31ebadd1d345

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCombinationInHodgeFiltration
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_HodgeUnif_exists_isLieImage_isDiff
import Theorems.hex_2a.hex_88.Thm_GlobalTheory_ArchMetricCompare_isDiff_ne_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeUnif
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.HodgeUnif
theorem _root_.solution :
    ∀ (A : Over (Sp ℂ)) [GrpObj A], IsAbelianScheme A → ∀ (L : LB A.left) (g : ℕ) (u : HolUnif A L g)
    (P : u.Λ →+ HdR A), LieExact A → (∀ x : u.Λ, ∃ v, IsLieImage (P x) v ∧ u.IsDiff x v) →
    ∀ c : u.Λ →₀ ℂ, (c.sum fun x r ↦ r • P x) ∈ Fil A ↔ (c.sum fun x r ↦ r • (x : Fin g → ℂ)) = 0 := by
  intro A _ hA L g u P hE hP c
  obtain ⟨v, hv, hd⟩ := exists_isLieImage_isDiff hA u P hP c
  rw [← isLieImage_one_iff, GlobalTheory.ArchMetricCompare.isDiff_ne_iff u hv.1 hd, ← Hom.one_def]
  exact ⟨fun h ↦ (hE.1 _).unique hv h, fun e ↦ e ▸ hv⟩
end GlobalTheory.HodgeUnif
