-- Prove2me | solution 1 for GlobalTheory.TranslMove.secRel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:54:47.75169+00:00
-- url     : https://prove2.me/submissions/54848db4-2ab5-4891-8d70-68045b2a9f29

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Theorems.hex_66.hex_35.Thm_GlobalTheory_TranslMove_gs_appLE
import Theorems.hex_c9.hex_68.Thm_GlobalTheory_TranslMove_gs_pow
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_MulFinite_gs_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
open GlobalTheory.VVRank
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] {A : Over S'} [GrpObj A] {φ : A.left ⟶ G.left}
  {T : Over S'} {T₀ : Over S} {L₀ : LB G.left} {L₁ : LB A.left}
variable {w : LB.Iso L₁ (L₀.pull φ)} {Ψ : (T ⊗ A).left ⟶ (T₀ ⊗ G).left}
namespace GlobalTheory.TranslMove
theorem _root_.solution (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) (h₂ : Ψ ≫ (snd T₀ G).left = (snd T A).left ≫ φ) {a : ℤ} (n : ℕ)
    (hn : a = n) (s₀ : LB.Sec (LPow G L₀ a T₀)) (s : LB.Sec (LPow A L₁ a T)) :
    SecRel w Ψ s₀ s ↔ ∀ (i : L₀.ι) (j : L₁.ι) (W : (T ⊗ A).left.Opens)
      (h₀ : W ≤ (snd T A).left ⁻¹ᵁ ((LB.div (L₀.pull φ) L₁).U ((fun _ => i), j)))
      (h₁ : W ≤ Ψ ⁻¹ᵁ (LPow G L₀ a T₀).U (fun _ => i)) (h₂ : W ≤ (LPow A L₁ a T).U (fun _ => j)),
      (Ψ.appLE ((LPow G L₀ a T₀).U (fun _ => i)) W h₁).hom (s₀.f (fun _ => i)) =
        ((snd T A).left.appLE ((LB.div (L₀.pull φ) L₁).U ((fun _ => i), j)) W h₀).hom
          (Units.val (w.s ((fun _ => i), j))) ^ n *
        ((T ⊗ A).left.presheaf.map (homOfLE h₂).op).hom (s.f (fun _ => j)) := by
  have key : ∀ (i : L₀.ι) (j : L₁.ι) (W : (T ⊗ A).left.Opens)
      (k₀ : W ≤ (snd T A).left ⁻¹ᵁ ((LB.div (L₀.pull φ) L₁).U ((fun _ => i), j)))
      (k₁ : W ≤ Ψ ⁻¹ᵁ (LPow G L₀ a T₀).U (fun _ => i)) (k₂ : W ≤ (LPow A L₁ a T).U (fun _ => j))
      (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z), r z ∈ W →
      gs r z W ((Ψ.appLE ((LPow G L₀ a T₀).U (fun _ => i)) W k₁).hom (s₀.f (fun _ => i))) =
        gs (r ≫ Ψ) z ((LPow G L₀ a T₀).U (fun _ => i)) (s₀.f (fun _ => i)) ∧
      gs r z W (((snd T A).left.appLE ((LB.div (L₀.pull φ) L₁).U ((fun _ => i), j)) W k₀).hom
          (Units.val (w.s ((fun _ => i), j))) ^ n *
        ((T ⊗ A).left.presheaf.map (homOfLE k₂).op).hom (s.f (fun _ => j))) =
        (gw w (r ≫ (snd T A).left) z i j ^ a).val * gs r z ((LPow A L₁ a T).U (fun _ => j)) (s.f (fun _ => j)) := by
    intro i j W k₀ k₁ k₂ Z r z hz
    refine ⟨gs_appLE r Ψ z _ W k₁ hz _, (gs_mul r z W hz _ _).trans
      (congrArg₂ (· * ·) ?_ (gs_res r z k₂ hz _))⟩
    rw [hn, zpow_natCast, Units.val_pow_eq_pow_val, gs_pow r z W hz, gs_appLE r _ z _ W k₀ hz]
    exact congrArg (· ^ n) (gs_unit (r ≫ (snd T A).left) z
      ((L₀.pull φ).U (fun _ => i) ⊓ L₁.U j) (k₀ hz) (w.s (fun _ => i, j)))
  have e : ∀ {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left), (r ≫ Ψ) ≫ (snd T₀ G).left = (r ≫ (snd T A).left) ≫ φ :=
    fun r => by rw [Category.assoc, h₂, Category.assoc]
  constructor
  · intro H i j W k₀ k₁ k₂
    refine fn_ext fun y hy => ?_
    obtain ⟨a₁, a₂⟩ := key i j W k₀ k₁ k₂ _ (𝟙 _) y hy
    obtain ⟨J₀, hJ₀, e₀⟩ := exists_good L₀ hL₀ y (fun _ : Unit => (𝟙 _ ≫ (snd T A).left) ≫ φ) (fun _ => i)
      (fun _ _ _ => rfl) (fun _ => mem_pull.1 (k₀ hy).1)
    obtain ⟨J, hJ, e₁⟩ := exists_good L₁ hL₁ y (fun _ : Unit => 𝟙 _ ≫ (snd T A).left) (fun _ => j)
      (fun _ _ _ => rfl) (fun _ => (k₀ hy).2)
    have := H _ (𝟙 _) y J₀ J hJ₀ hJ
    rw [sv, sv, sval_of s₀ _ y J₀ (fun _ => i) (fun _ => by rw [e]; exact e₀ ()),
      sval_of s _ y J (fun _ => j) (fun _ => e₁ ()), wv, e₀ (), e₁ ()] at this
    exact a₁.trans (this.trans a₂.symm)
  · intro H Z r z J₀ J hJ₀ hJ
    let i := J₀ ((r ≫ (snd T A).left) ≫ φ)
    let j := J (r ≫ (snd T A).left)
    let W : (T ⊗ A).left.Opens := (snd T A).left ⁻¹ᵁ ((LB.div (L₀.pull φ) L₁).U ((fun _ => i), j)) ⊓
      (Ψ ⁻¹ᵁ (LPow G L₀ a T₀).U (fun _ => i) ⊓ (LPow A L₁ a T).U (fun _ => j))
    have hz : r z ∈ W := ⟨⟨mem_pull.2 (hJ₀ ((r ≫ (snd T A).left) ≫ φ)), hJ (r ≫ (snd T A).left)⟩,
      Set.mem_iInter.2 fun _ => by
        have := hJ₀ ((r ≫ Ψ) ≫ (snd T₀ G).left)
        rw [show J₀ ((r ≫ Ψ) ≫ (snd T₀ G).left) = i from congrArg J₀ (e r)] at this
        exact this, Set.mem_iInter.2 fun _ => hJ (r ≫ (snd T A).left)⟩
    obtain ⟨a₁, a₂⟩ := key i j W inf_le_left (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) Z r z hz
    rw [sv, sval_of s₀ _ z J₀ (fun _ => i) (fun _ => congrArg J₀ (e r))]
    exact a₁.symm.trans ((congrArg (gs r z W) (H i j W _ _ _)).trans a₂)
end GlobalTheory.TranslMove
