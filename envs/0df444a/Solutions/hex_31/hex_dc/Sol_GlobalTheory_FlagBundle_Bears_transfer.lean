-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Bears.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:50.865413+00:00
-- url     : https://prove2.me/submissions/5c8c6a5d-355c-478e-acfa-dd820739d672

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
import Theorems.hex_77.hex_fe.Thm_GlobalTheory_FlagBundle_Transfer_inv_mul_cancel_left
import Theorems.hex_c7.hex_0f.Thm_GlobalTheory_FlagBundle_Transfer_par_of_three
import Theorems.hex_c2.hex_5c.Thm_GlobalTheory_FlagBundle_Transfer_val_map_mul
import Theorems.hex_22.hex_8a.Thm_GlobalTheory_FlagBundle_Transfer_val_map_par
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_FlagBundle_Transfer_frame_change
import Theorems.hex_d3.hex_50.Thm_GlobalTheory_FlagBundle_Transfer_val_map_hom
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_FlagBundle_Transfer_par_map_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_90.hex_48.Thm_GlobalTheory_FlagBundle_Fr_mem_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open Transfer
namespace GlobalTheory.FlagBundle
namespace Bears
theorem _root_.solution : ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] (m : ι → ℕ) (X Y₁ Y₂ : Var F)
    (Eb : Fr (ratOf X) m 0) (S₁ : Fr (ratOf Y₁) m m) (φ₁ : X.Fn →ₐ[F] Y₁.Fn) (f₁ : Y₁.X ⟶ X.X)
    (S₂ : Fr (ratOf Y₂) m m) (φ₂ : X.Fn →ₐ[F] Y₂.Fn) (f₂ : Y₂.X ⟶ X.X), Reps Eb S₁ φ₁ f₁ → Reps Eb S₂ φ₂ f₂ →
    ∀ (K : Type) [Field K] (p : Sp K ⟶ Y₁.X) (q : Sp K ⟶ Y₂.X), p ≫ f₁ = q ≫ f₂ →
    ∀ A ∈ Eb.S ((p ≫ f₁) (IsLocalRing.closedPoint K)), ∀ B ∈ Eb.S ((p ≫ f₁) (IsLocalRing.closedPoint K)),
    ∀ h h' : Mat m K, Bears S₁ φ₁ A h p → Bears S₁ φ₁ B h' p → Bears S₂ φ₂ B h' q → Bears S₂ φ₂ A h q := by
  intro F _ ι _ m X Y₁ Y₂ Eb S₁ φ₁ f₁ S₂ φ₂ f₂ R₁ R₂ K _ p q hpq A hA B hB h h' b1 b2 b3
  obtain ⟨A₁, hA₁, G1⟩ := b1
  obtain ⟨A₁', hA₁', G2⟩ := b2
  obtain ⟨A₂, hA₂, G3⟩ := b3
  refine ⟨A₂, hA₂, ?_⟩
  have hx1 : f₁ (p (IsLocalRing.closedPoint K)) = (p ≫ f₁) (IsLocalRing.closedPoint K) := rfl
  have hx2 : f₂ (q (IsLocalRing.closedPoint K)) = (p ≫ f₁) (IsLocalRing.closedPoint K) := by rw [hpq]; rfl
  have hD : Par 0 ((ratOf X).O ((p ≫ f₁) (IsLocalRing.closedPoint K))).toSubring (A * B⁻¹) := (Fr.mem_iff hB).1 hA
  have hD1 : Par 0 ((ratOf X).O (f₁ (p (IsLocalRing.closedPoint K)))).toSubring (A * B⁻¹) := hx1 ▸ hD
  have hD2 : Par 0 ((ratOf X).O (f₂ (q (IsLocalRing.closedPoint K)))).toSubring (A * B⁻¹) := hx2 ▸ hD
  have C1 := R₁.2.1 _ A₁ hA₁ A (hx1 ▸ hA)
  have C1B := R₁.2.1 _ A₁ hA₁ B (hx1 ▸ hB)
  have C2 := R₂.2.1 _ A₂ hA₂ A (hx2 ▸ hA)
  have L1 := (Fr.mem_iff hA₁).1 hA₁'
  have e1 : A₁' * (B.map φ₁)⁻¹ = (A₁' * A₁⁻¹) * (A₁ * (B.map φ₁)⁻¹) := by
    rw [mul_assoc, inv_mul_cancel_left (Fr.det_ne hA₁)]
  have hAd : ∀ τ, (A τ).det ≠ 0 := Fr.det_ne hA
  rw [e1, val_map_mul p L1 C1B, frame_change φ₁ A B hAd, val_map_mul p C1 (par_map_hom R₁.1 hD1),
    val_map_hom R₁.1 p hD1] at G2
  rw [frame_change φ₂ A B hAd, val_map_mul q C2 (par_map_hom R₂.1 hD2), val_map_hom R₂.1 q hD2] at G3
  have ev : (A * B⁻¹).map ((ratOf X).val (q ≫ f₂)) = (A * B⁻¹).map ((ratOf X).val (p ≫ f₁)) :=
    congrArg (fun y => (A * B⁻¹).map ((ratOf X).val y)) hpq.symm
  rw [ev] at G3
  have hE : Par 0 ⊤ ((A * B⁻¹).map ((ratOf X).val (p ≫ f₁))) := by
    rw [← val_map_hom R₁.1 p hD1]; exact val_map_par p (par_map_hom R₁.1 hD1)
  exact par_of_three (val_map_par p C1).det_ne (val_map_par q C2).det_ne hE.det_ne (val_map_par p L1) G1 G2 G3
end Bears
end GlobalTheory.FlagBundle
