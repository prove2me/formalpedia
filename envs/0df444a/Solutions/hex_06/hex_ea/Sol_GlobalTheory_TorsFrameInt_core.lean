-- Prove2me | solution 1 for GlobalTheory.TorsFrameInt.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:09:34.629952+00:00
-- url     : https://prove2.me/submissions/c951680e-21a3-4c4a-b0bb-6f32d2c2ab88

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator
import Theorems.hex_25.hex_fa.Thm_GlobalTheory_TorsFrameInt_exists_move
import Theorems.hex_17.hex_f8.Thm_GlobalTheory_TorsFrameInt_exists_gen_of_chart
import Theorems.hex_ab.hex_b1.Thm_GlobalTheory_TorsFrameInt_ratio_indep
import Theorems.hex_ad.hex_9a.Thm_GlobalTheory_TorsFrameInt_val_mem_intU
import Theorems.hex_9d.hex_9a.Thm_GlobalTheory_TorsFrameInt_exists_extend
import Theorems.hex_03.hex_46.Thm_GlobalTheory_TorsFrameInt_key_algebra
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
namespace GlobalTheory.TorsFrameInt
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {X H B : Scheme.{0}} {L : LB X} {M : LB H}
    (hL : L.IsLB) (hM : M.IsLB) (p : H ⟶ Sp V) (e : Sp V ⟶ H) (hs : Smooth p) (hg : GeometricallyIntegral p)
    [IsSeparated p] (he : e ≫ p = 𝟙 _) (eK : Sp (FractionRing V) ⟶ pullback p (jK V))
    (h₁ : eK ≫ pullback.fst p (jK V) = jK V ≫ e) (h₂ : eK ≫ pullback.snd p (jK V) = 𝟙 _)
    (eA : B ⟶ X) (t : Sp (FractionRing V) ⟶ B) (ψ : pullback p (jK V) ⟶ X) (h₃ : eK ≫ ψ = t ≫ eA)
    (nG : H ⟶ H) (nK : pullback p (jK V) ⟶ pullback p (jK V)) (nA : X ⟶ X) (hp : nG ≫ p = p)
    (c₁ : nK ≫ ψ = ψ ≫ nA) (c₂ : nK ≫ pullback.fst p (jK V) = pullback.fst p (jK V) ≫ nG) (c₃ : eK ≫ nK = eK)
    (c₄ : e ≫ nG = e)
    (w : LB.Iso (M.pull (pullback.fst p (jK V))) (L.pull ψ)) (hw : w.IsGen)
    (rig : LB.Gen (L.pull eA)) (hrig : rig.IsGen) (rigM : LB.Gen (M.pull e)) (hrigM : rigM.IsGen) (N : ℤ) :
    ∃ l : ((Sp (FractionRing V)).presheaf.stalk (cpt (FractionRing V)))ˣ,
      ∀ (α : LB.Gen (LB.LinComb L (K := Fin 2) ![𝟙 X, nA] ![N, -1])), α.IsGen →
      ∀ (h : Sp V ⟶ H) (x : Sp (FractionRing V) ⟶ pullback p (jK V)), h ≫ p = 𝟙 _ →
        x ≫ pullback.fst p (jK V) = jK V ≫ h → x ≫ pullback.snd p (jK V) = 𝟙 _ → x ≫ nK = eK →
        ∀ (i : M.ι), ⊤ ≤ h ⁻¹ᵁ M.U i → ∀ J, Good L (cpt (FractionRing V)) J → ∀ τ,
        val α (t ≫ eA) (cpt _) J = val rig t (cpt _) J ^ N * (val rig t (cpt _) J)⁻¹ →
        τ ^ N = val α (x ≫ ψ) (cpt _) J * val rig t (cpt _) J →
        ∃ v ∈ intU V, τ ^ N = (l * gw w x (cpt _) (J (x ≫ ψ)) (fun _ => i)) ^ N * v := by
  choose I hI using fun χ : Sp (FractionRing V) ⟶ X => exists_chart hL (χ (cpt _))
  choose I' hI' using fun χ : Sp (FractionRing V) ⟶ H => exists_chart hM (χ (cpt _))
  refine ⟨val rig t _ I * (wv w eK _ I I' * val rigM (jK V) _ I')⁻¹,
    fun α hα h x hh x₁ x₂ x₃ i hi J hJ τ a₁ a₂ => ?_⟩
  have : IsDominant (jK V) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective V (FractionRing V))).le.trans bot_le)⟩
  have ext : ∀ a b : Sp V ⟶ H, a ≫ p = 𝟙 _ → b ≫ p = 𝟙 _ → jK V ≫ a = jK V ≫ b → a = b := fun a b ha hb hab =>
    ext_of_isDominant_of_isSeparated p (ha.trans hb.symm) (jK V) hab
  have hn : h ≫ nG = e := ext _ _ (by rw [Category.assoc, hp, hh]) he (by
    rw [← Category.assoc, ← x₁, Category.assoc, ← c₂, ← Category.assoc, x₃, h₁])
  obtain ⟨j₀, hj₀, hji⟩ : ∃ j₀, ⊤ ≤ e ⁻¹ᵁ M.U j₀ ∧ (h = e → i = j₀) := by
    by_cases hhe : h = e
    · exact ⟨i, hhe ▸ hi, fun _ => rfl⟩
    · obtain ⟨j, hj⟩ := exists_chart hM (e (cpt V))
      exact ⟨j, (top_le_iff_cpt e _).2 hj, fun q => absurd q hhe⟩
  obtain ⟨J', hJ', hv⟩ := exists_good M hM (cpt (FractionRing V)) (K := Bool)
    (fun b => cond b (jK V ≫ h) (jK V ≫ e)) (fun b => cond b i j₀) (by
      rintro (_ | _) (_ | _) q
      exacts [rfl, (hji (ext _ _ hh he q.symm)).symm, hji (ext _ _ hh he q), rfl]) (by
      rintro (_ | _)
      exacts [hj₀ (show jK V _ ∈ (⊤ : (Sp V).Opens) from trivial), hi (show jK V _ ∈ (⊤ : (Sp V).Opens) from trivial)])
  have v₁ : J' (jK V ≫ h) = i := hv true
  have v₂ : J' (jK V ≫ e) = j₀ := hv false
  obtain ⟨a, ha, hav⟩ := exists_move hL hM w hw ![𝟙 X, nA] ![𝟙 _, nK] ![𝟙 H, nG] ![N, -1]
    (fun k => by fin_cases k; exacts [(Category.id_comp _).trans (Category.comp_id _).symm, c₁])
    (fun k => by fin_cases k; exacts [(Category.id_comp _).trans (Category.comp_id _).symm, c₂]) α hα
  have ee : ∀ k : Fin 2, e ≫ ![𝟙 H, nG] k = e := fun k => by fin_cases k; exacts [Category.comp_id _, c₄]
  obtain ⟨ρ, hρ⟩ := exists_gen_of_chart hM (fun k : Fin 2 => e ≫ ![𝟙 H, nG] k) ![N, -1] (fun _ => j₀)
    (fun y => Set.mem_iInter.2 fun k => by
      show (e ≫ ![𝟙 H, nG] k) y ∈ M.U j₀
      rw [ee]; exact hj₀ trivial)
  obtain ⟨c, hc⟩ := exists_extend hM p e hs hg he eK h₁ h₂ _ _ a ha ρ hρ hJ'
  have b₁ := ratio_indep w hw hrig hrigM eK t (jK V) h₃ h₁ _ hJ hJ' hI hI'
  have b₄ := hav _ x _ J J' hJ hJ'
  have b₅ := hav _ eK _ J J' hJ hJ'
  rw [Fin.prod_univ_two] at b₄ b₅
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, x₃, c₃] at b₄ b₅
  rw [h₃] at b₅
  have b := key_algebra N τ _ _ _ _ _ _ _ _ _ _ _ b₁ a₁ a₂ b₄ b₅ (hc x x₂)
  rw [show wv w x _ J J' = gw w x _ (J (x ≫ ψ)) (fun _ => i) by rw [wv, x₁, v₁], x₁] at b
  refine ⟨_, mul_mem (mul_mem (zpow_mem ?_ _) ?_) (inv_mem ?_), b⟩
  · exact val_mem_intU rigM (𝟙 _) _ (Category.comp_id _).symm J' fun _ => by rw [Category.id_comp, v₂]; exact hj₀
  · refine val_mem_intU c h _ rfl J' fun k => ?_
    fin_cases k
    · show ⊤ ≤ (h ≫ 𝟙 _) ⁻¹ᵁ M.U (J' ((jK V ≫ h) ≫ 𝟙 _))
      rw [Category.comp_id, Category.comp_id, v₁]; exact hi
    · show ⊤ ≤ (h ≫ nG) ⁻¹ᵁ M.U (J' ((jK V ≫ h) ≫ nG))
      rw [Category.assoc, hn, v₂]; exact hj₀
  · exact val_mem_intU ρ (𝟙 _) _ (Category.comp_id _).symm J' fun k => by
      rw [Category.id_comp, ee, v₂]; exact hj₀
end GlobalTheory.TorsFrameInt
