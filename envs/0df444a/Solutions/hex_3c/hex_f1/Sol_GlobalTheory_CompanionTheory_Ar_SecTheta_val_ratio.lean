-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.val_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:27.076903+00:00
-- url     : https://prove2.me/submissions/91236498-64d3-4615-8427-2a1fcc163ace

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_chart
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2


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
theorem _root_.solution (hL : L.IsLB) {N : ℕ} {si sj : LB.Sec (Out.powOver A L ⊤ N)}
    {Θi Θj : (Fin g → ℂ) → ℂ}
    (hi : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θi z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (si.f j) / ∏ k, u.fr (j k) z)
    (hj : ∀ z j, ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.powOver A L ⊤ N).U j →
      Θj z = valAt' (lp (u.ex z)) ((Out.powOver A L ⊤ N).U j) (sj.f j) / ∏ k, u.fr (j k) z)
    (r : Γ((A.hom ⁻¹ᵁ ⊤).toScheme, Out.nonzeroLocus si))
    (hr : ∀ k, ((A.hom ⁻¹ᵁ ⊤).toScheme.presheaf.map (homOfLE (inf_le_right :
              Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k ≤ (Out.powOver A L ⊤ N).U k)).op).hom
                (sj.f k) =
            ((A.hom ⁻¹ᵁ ⊤).toScheme.presheaf.map (homOfLE (inf_le_left :
              Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k ≤ Out.nonzeroLocus si)).op).hom r *
            ((A.hom ⁻¹ᵁ ⊤).toScheme.presheaf.map (homOfLE (inf_le_right :
              Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k ≤ (Out.powOver A L ⊤ N).U k)).op).hom
                (si.f k))
    (z : Fin g → ℂ) (hz : ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ Out.nonzeroLocus si) :
    valAt' (lp (u.ex z)) (Out.nonzeroLocus si) r * Θi z = Θj z := by
  obtain ⟨k, hk⟩ := exists_chart (L := L) hL N (u.ex z)
  have hW : ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ (Out.nonzeroLocus si ⊓ (Out.powOver A L ⊤ N).U k) :=
    (GlobalTheory.top_le_preimage_inf _ _ _).2 ⟨hz, hk⟩
  have hc := congrArg (valAt' (lp (u.ex z)) _) (hr k)
  rw [GlobalTheory.valAt'_mul, GlobalTheory.valAt'_map _ _ _ hW, GlobalTheory.valAt'_map _ _ _ hW, GlobalTheory.valAt'_map _ _ _ hW] at hc
  rw [hi z k hk, hj z k hk, hc, mul_div_assoc]
end GlobalTheory.CompanionTheory.Ar.SecTheta
