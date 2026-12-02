-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.vtOver_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:17.12448+00:00
-- url     : https://prove2.me/submissions/e1daba87-a940-4416-b2e8-37c1edd66257

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Theorems.hex_1c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen_pull
import Theorems.hex_98.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of_pull
import Theorems.hex_15.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_whisk_snd
import Theorems.hex_91.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_transl_whisk
import Theorems.hex_18.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mul_whisk
import Theorems.hex_78.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullRel_of
import Theorems.hex_bd.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_pullRel
import Theorems.hex_2e.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_pull
import Theorems.hex_ab.hex_18.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_e__1ce5422fea4e
import Theorems.hex_72.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_phi_pull
import Theorems.hex_87.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_symLift_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (L : RigLB A) (N : ℕ) {T T' : Over S} (σ : T' ⟶ T) {ok : (T ⟶ A) → Prop}
    {ok' : (T' ⟶ A) → Prop} (hok : ∀ x, ok x → ok' (σ ≫ x)) {s : LB.Sec (LPow A L.L 1 T)}
    {s' : LB.Sec (LPow A L.L 1 T')} {t : T ⟶ A} {F : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T)}
    {F' : LB.Sec (LPow A L.L ((N : ℤ) ^ 2) T')}
    (hs : IsPullSec A L.L 1 (σ ▷ A) (whiskerRight_snd σ A) s s')
    (hF : IsPullSec A L.L ((N : ℤ) ^ 2) (σ ▷ A) (whiskerRight_snd σ A) F F') (h : VtOver L N ok s t F) :
    VtOver L N ok' s' (σ ≫ t) F' := by
  obtain ⟨t', α₀, α, s₁, U, ht, o, g₀, n₀, cα, tw, sl, ac⟩ := h
  have e1 : (σ ▷ A).left ≫ (snd T A).left = (snd T' A).left := by rw [← Over.comp_left, whisk_snd]
  have e2 : (σ ▷ A).left ≫ (snd T A ^ N).left = (snd T' A ^ N).left := by
    rw [← Over.comp_left, MonObj.comp_pow, whisk_snd]
  have eα : ∀ kk, (![(snd T' A).left, (snd T' A ^ N).left] : Fin 2 → _) kk =
      (σ ▷ A).left ≫ (![(snd T A).left, (snd T A ^ N).left] : Fin 2 → _) kk := by
    intro kk; fin_cases kk
    · exact e1.symm
    · exact e2.symm
  obtain ⟨α', -, hα'⟩ := exists_gen_pull (L := L.L) _ _ α (σ ▷ A).left _ eα
  obtain ⟨s₁', hs₁'⟩ := exists_pullRel L.L ((N : ℤ) ^ 2) (σ ▷ A) (whiskerRight_snd σ A) s₁
  obtain ⟨φ', gφ', HU⟩ := exists_phi_pull σ U
  refine ⟨σ ≫ t', α₀, α', s₁', ⟨σ ≫ U.pt, φ', gφ'⟩, by rw [← MonObj.comp_pow, ht], hok _ o, g₀, n₀, ?_, ?_, ?_, ?_⟩
  · refine corr_of_val L.isLB fun y J hJ => ?_
    rw [val_of_pull eα hα' _ y hJ, val_corr hJ cα, val_pull hJ, val_pull hJ, Category.id_comp, Category.id_comp, e1]
  · exact twist_pull (σ ▷ A) (whiskerRight_snd σ A) (mul_whisk σ N) hα' (pullRel_of hs) hs₁' tw
  · exact symLift_pull L.isLB σ sl φ' gφ' fun r z J hJ => val_of_pull (eθ σ U.pt) HU r z hJ
  · exact twist_pull (σ ▷ A) (whiskerRight_snd σ A) (transl_whisk σ U.pt) HU hs₁' (pullRel_of hF) ac
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
