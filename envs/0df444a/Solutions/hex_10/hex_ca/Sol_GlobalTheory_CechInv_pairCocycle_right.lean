-- Prove2me | solution 1 for GlobalTheory.CechInv.pairCocycle_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:56.290222+00:00
-- url     : https://prove2.me/submissions/d9dc467a-331a-4e60-ab34-50bc850b2e7f

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_05.hex_92.Thm_GlobalTheory_CechInv_valR_sub
import Theorems.hex_3a.hex_6f.Thm_GlobalTheory_CechInv_ext_of_valR
import Theorems.hex_29.hex_ec.Thm_GlobalTheory_CechInv_valR_pairCocycle
import Theorems.hex_8e.hex_7f.Thm_GlobalTheory_CechInv_axis_coboundary
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_ae.hex_62.Thm_GlobalTheory_HolHom_valR_comp
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_17.hex_68.Thm_GlobalTheory_ZH_EvCrd_valR_comp
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} {J : Type}
variable [GrpObj A]
namespace GlobalTheory.CechInv
theorem _root_.solution (V : J → A.left.Opens) (φ : ∀ a b, Γ(A.left, V a ⊓ V b))
    (hφ : ∀ (a b c : J) (P : GPt A), P.In (V a) → P.In (V b) → P.In (V c) →
      valR P.x _ (φ a b) + valR P.x _ (φ b c) = valR P.x _ (φ a c))
    (e : A.left ⟶ A.left) (c₀ : J) (he : ⊤ ≤ e ⁻¹ᵁ V c₀) (i : A.left ⟶ (A ⊗ A).left)
    (i1 : i ≫ μ[A].left = 𝟙 _) (i2 : i ≫ (fst A A).left = e) (i3 : i ≫ (snd A A).left = 𝟙 _) :
    ∃ ψ : ∀ t : J × J × J, Γ(A.left, i ⁻¹ᵁ pairOpen V t), ∀ t t',
      (i.app (pairOpen V t ⊓ pairOpen V t')).hom (pairCocycle V φ t t') =
        (A.left.presheaf.map (homOfLE (show i ⁻¹ᵁ (pairOpen V t ⊓ pairOpen V t') ≤ i ⁻¹ᵁ pairOpen V t from
          fun _ h => h.1)).op).hom (ψ t) -
        (A.left.presheaf.map (homOfLE (show i ⁻¹ᵁ (pairOpen V t ⊓ pairOpen V t') ≤ i ⁻¹ᵁ pairOpen V t' from
          fun _ h => h.2)).op).hom (ψ t') := by
  have k1 : ∀ t, i ⁻¹ᵁ pairOpen V t ≤ V t.1 := fun t y h ↦ by
    have : y ∈ (i ≫ μ[A].left) ⁻¹ᵁ V t.1 := h.1.1
    rwa [i1] at this
  have k2 : ∀ t, i ⁻¹ᵁ pairOpen V t ≤ e ⁻¹ᵁ V t.2.1 := fun t y h ↦ by
    have : y ∈ (i ≫ (fst A A).left) ⁻¹ᵁ V t.2.1 := h.1.2
    rwa [i2] at this
  have k3 : ∀ t, i ⁻¹ᵁ pairOpen V t ≤ V t.2.2 := fun t y h ↦ by
    have : y ∈ (i ≫ (snd A A).left) ⁻¹ᵁ V t.2.2 := h.2
    rwa [i3] at this
  obtain ⟨ψ, hψ⟩ := axis_coboundary V φ hφ e c₀ he (fun t ↦ i ⁻¹ᵁ pairOpen V t) (fun t ↦ t.1)
    (fun t ↦ t.2.2) (fun t ↦ t.2.1) k1 k3 k2
  refine ⟨ψ, fun t t' ↦ ext_of_valR _ _ _ fun C _ x hx ↦ ?_⟩
  have hx' : ⊤ ≤ (x ≫ i) ⁻¹ᵁ (pairOpen V t ⊓ pairOpen V t') := GlobalTheory.Points.le_preimage_comp x i le_rfl hx
  rw [← GlobalTheory.Points.valR_comp x i, valR_pairCocycle V φ t t' (x ≫ i) hx', valR_sub _ _ hx, GlobalTheory.Points.valR_res _ _ hx,
    GlobalTheory.Points.valR_res _ _ hx, Category.assoc, Category.assoc, Category.assoc, i1, i2, i3, Category.comp_id,
    sub_right_comm]
  exact hψ t t' C x (fun _ h ↦ (hx h).1) (fun _ h ↦ (hx h).2)
end GlobalTheory.CechInv
