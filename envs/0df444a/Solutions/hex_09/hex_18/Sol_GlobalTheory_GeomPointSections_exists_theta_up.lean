-- Prove2me | solution 1 for GlobalTheory.GeomPointSections.exists_theta_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:53:57.244569+00:00
-- url     : https://prove2.me/submissions/ee880d7e-66bf-4dbf-ad31-24fe29d9affc

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_67.hex_8d.Thm_GlobalTheory_GeomPointSections_exists_gen_up
import Theorems.hex_cb.hex_ce.Thm_GlobalTheory_GeomPointSections_isActOf_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.GeomPointSections
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left}
  {g : A'.left ⟶ A.left} {w : LB.Iso L' (L.pull g)} {T : Over S} {T' : Over S'}
  {h : (T' ⊗ A').left ⟶ (T ⊗ A).left} {k : (T ⊗ A).left ⟶ (T' ⊗ A').left}
namespace GlobalTheory.GeomPointSections
theorem _root_.solution (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) (hk : k ≫ h = 𝟙 _)
    (hs : (snd T' A').left ≫ g = h ≫ (snd T A).left) {n : ℤ} (θ' : ThetaGrp A' L' n T') (x : T ⟶ A)
    (hx : (translPt A' θ'.pt).left ≫ g = h ≫ (translPt A x).left)
    (hx' : (translT A' θ'.pt).left ≫ h = h ≫ (translT A x).left) :
    ∃ θ : ThetaGrp A L n T, ∀ (s₁ s₂ : LB.Sec (LPow A L n T)) (s₁' s₂' : LB.Sec (LPow A' L' n T')),
      PullRel w (fun _ : Fin 1 => (snd T' A').left) (fun _ => (snd T A).left) (fun _ => n) h s₁.f s₁'.f →
      PullRel w (fun _ : Fin 1 => (snd T' A').left) (fun _ => (snd T A).left) (fun _ => n) h s₂.f s₂'.f →
      IsActOf A' L' n θ' s₁' s₂' → IsActOf A L n θ s₁ s₂ := by
  have a₀ : (snd T A).left = k ≫ (snd T' A').left ≫ g := by rw [hs, ← Category.assoc, hk, Category.id_comp]
  have a₁ : (translPt A x).left = k ≫ (translPt A' θ'.pt).left ≫ g := by
    rw [hx, ← Category.assoc, hk, Category.id_comp]
  obtain ⟨t, ht, hv⟩ := exists_gen_up hw hL hL' (K := Fin 2)
    (φ' := ![(snd T' A').left, (translPt A' θ'.pt).left]) (φ := ![(snd T A).left, (translPt A x).left])
    (ε := ![n, -n]) k (fun i => by fin_cases i; exacts [a₀, a₁]) θ'.φ θ'.isGen
  refine ⟨⟨x, t, ht⟩, fun s₁ s₂ s₁' s₂' R₁ R₂ H => (isActOf_iff _ s₁ s₂).2 fun y j hy => ?_⟩
  choose q hq using fun i : Fin 2 => exists_chart hL' (![(snd T' A').left, (translPt A' θ'.pt).left] i (k y))
  have mq : k y ∈ LB.wchart L' ![(snd T' A').left, (translPt A' θ'.pt).left] q := Set.mem_iInter.2 hq
  have b : (k ≫ (translT A' θ'.pt).left) ≫ h = (translT A x).left := by
    rw [Category.assoc, hx', ← Category.assoc, hk, Category.id_comp]
  have b' : (k ≫ (translT A' θ'.pt).left) ≫ (snd T' A').left = k ≫ (translPt A' θ'.pt).left := by
    rw [Category.assoc, ← Over.comp_left, translT, lift_snd]
  have e₀ := (isActOf_iff θ' s₁' s₂').1 H _ k y q mq
  have e₁ := R₁ _ (k ≫ (translT A' θ'.pt).left) y (fun _ => j 1) (fun _ => q 1)
    ((congrArg (fun u : (T ⊗ A).left ⟶ (T ⊗ A).left =>
      u y ∈ LB.wchart L (fun _ : Fin 1 => (snd T A).left) (fun _ => j 1)) b).mpr
      (chart_le_pull A L (translT A x) (translPt A x) (lift_snd _ _) j hy))
    (chart_le_pull A' L' (translT A' θ'.pt) (translPt A' θ'.pt) (lift_snd _ _) q mq)
  have e₂ := R₂ _ k y (fun _ => j 0) (fun _ => q 0)
    ((congrArg (fun u : (T ⊗ A).left ⟶ (T ⊗ A).left =>
      u y ∈ LB.wchart L (fun _ : Fin 1 => (snd T A).left) (fun _ => j 0)) hk).mpr
      (chart_le_zero A L _ j hy)) (chart_le_zero A' L' _ q mq)
  have e₃ := hv _ (𝟙 _) y j q hy mq
  rw [b] at e₁
  rw [hk] at e₂
  rw [Category.id_comp] at e₃
  have p₁ : pw w (fun _ : Fin 1 => (snd T' A').left) (fun _ => n) (k ≫ (translT A' θ'.pt).left) y (fun _ => j 1)
      (fun _ => q 1) = gw w (k ≫ (translPt A' θ'.pt).left) y (j 1) (q 1) ^ n := by
    rw [pw, Fin.prod_univ_one, b']
  have p₂ : pw w (fun _ : Fin 1 => (snd T' A').left) (fun _ => n) k y (fun _ => j 0)
      (fun _ => q 0) = gw w (k ≫ (snd T' A').left) y (j 0) (q 0) ^ n := by
    rw [pw, Fin.prod_univ_one]
  have p₃ : pw w ![(snd T' A').left, (translPt A' θ'.pt).left] ![n, -n] k y j q =
      gw w (k ≫ (snd T' A').left) y (j 0) (q 0) ^ n * (gw w (k ≫ (translPt A' θ'.pt).left) y (j 1) (q 1) ^ n)⁻¹ := by
    rw [pw, Fin.prod_univ_two, ← zpow_neg]; rfl
  rw [p₁] at e₁
  rw [p₂] at e₂
  rw [p₃] at e₃
  refine e₂.trans (Eq.trans (congrArg _ e₀) (Eq.symm ((congrArg₂ (· * ·) (congrArg Units.val e₃)
    ((congrArg (fun u => gs u y _ _) (Category.id_comp _)).trans e₁)).trans ?_)))
  rw [← _root_.mul_assoc, ← _root_.mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_right_comm _ _ (_ ^ n),
    inv_mul_cancel_right]
end GlobalTheory.GeomPointSections
