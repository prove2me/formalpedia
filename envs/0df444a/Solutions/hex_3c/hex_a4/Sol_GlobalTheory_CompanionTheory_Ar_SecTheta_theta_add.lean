-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.theta_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:29.377856+00:00
-- url     : https://prove2.me/submissions/c1009eae-1d53-4a75-8add-3c3c7aeb98c5

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_05.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_chart_iff
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_frame_ne
import Theorems.hex_23.hex_ad.Thm_GlobalTheory_SectionTheta_ex_add_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
variable {u}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (hL : L.IsLB) {N : ℕ} {s : LB.Sec (Out.powOver A L ⊤ N)}
    {Θ : (Fin g → ℂ) → ℂ}
    (hΘ : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θ z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (s.f j) / ∏ k, u.fr (j k) z)
    (l : u.Λ) (z : Fin g → ℂ) (a : ℂ)
    (hlaw : ∀ i, ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U i → u.fr i z = a * u.fr i (z + l)) :
    Θ (z + l) = a ^ N * Θ z := by
  obtain ⟨j, hj⟩ := exists_chart (L := L) hL N (u.ex z)
  have he : u.ex (z + l) = u.ex z := GlobalTheory.SectionTheta.ex_add_lattice u z l
  have hj' : ⊤ ≤ (lp (u.ex (z + l))) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j := by rw [he]; exact hj
  have h1 := hΘ z j hj
  have h2 := hΘ (z + l) j hj'
  rw [he] at h2
  have hF : ∏ k, u.fr (j k) z = a ^ N * ∏ k, u.fr (j k) (z + l) := by
    have : a ^ N = ∏ _k : Fin N, a := by simp
    rw [this, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hlaw _ ((chart_iff _ j).1 hj k)
  have hne := frame_ne u z j hj
  rw [hF] at hne
  have ha := left_ne_zero_of_mul hne
  have hb := right_ne_zero_of_mul hne
  rw [h1, h2, hF]
  field_simp
end GlobalTheory.CompanionTheory.Ar.SecTheta
