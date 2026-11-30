-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.theta_pt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:39:05.635841+00:00
-- url     : https://prove2.me/submissions/e4fd7d32-ba70-40f6-bcd1-943c87bfe67a

import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_75.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_local_gen
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (c : CubicalStr A L) (hK : KTriv A L.L) {R : Type} [CommRing R] (t : Sp R ⟶ S) {k : ℕ} {kz : ℤ}
    (hk : kz = k) (W : ThetaGrp A L.L kz (Over.mk t)) : W.pt ^ k = 1 := by
  subst hk
  refine hK R t _ fun p => ?_
  obtain ⟨V, hV, v, hv⟩ := exists_local_gen L.isLB (K := Fin 3) ![(W.pt ^ k).left, (1 : Over.mk t ⟶ A).left, W.pt.left]
    ![1, (k : ℤ) - 1, -(k : ℤ)] p
  obtain ⟨u, hu, -⟩ := exists_cubN c (1 : Over.mk t ⊗ A ⟶ A) (fst _ A ≫ W.pt) (snd _ A) k
  let i := ((fst (Over.mk t) A).left ⁻¹ᵁ V).ι
  obtain ⟨w, hw, -⟩ := exists_gen L.isLB (φ' := fun j => i ≫ (![((fst _ A ≫ W.pt ^ k) * snd _ A).left, (snd _ A).left] :
      Fin 2 → _) j) (ε' := ![1, -1]) (fun U _ h => by
      refine (prod_sum₂ (K := Fin 8 ⊕ Fin 2) (K' := Fin 3) (U := U) _ (prod_sum₂ (K := Fin 8) (K' := Fin 2) (U := U) _
        (Fin.prod_univ_eight _) (Fin.prod_univ_two _)) (Fin.prod_univ_three _)).trans ?_
      have e : ∀ q : Over.mk t ⟶ A, ((fst (Over.mk t) A).left ∣_ V) ≫ V.ι ≫ q.left = i ≫ (fst _ A ≫ q).left := fun q => by
        rw [← Category.assoc, morphismRestrict_ι, Category.assoc]; rfl
      rw [Fin.prod_univ_two]
      simp only [Sum.elim_inr, Sum.elim_inl, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, e, translPt_eq,
        _root_.one_mul, MonObj.comp_one, MonObj.comp_pow]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module) (LB.mulGen L.L _ _ _ _ (LB.mulGen L.L _ _ _ _ (LB.pullGen L.L _ _ u i)
        (LB.pullGen L.L _ _ (LB.invGen L.L _ _ (thG W)) i)) (LB.pullGen L.L _ _ v ((fst (Over.mk t) A).left ∣_ V)))
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (pullGen_isGen _ _ _ _ hu _)
      (pullGen_isGen _ _ _ _ (invGen_isGen _ _ _ _ W.isGen) _)) (pullGen_isGen _ _ _ _ hv _))
  exact ⟨V, hV, gen_chartPull (chartPullOut L.L _ _ _ _ fun _ => rfl) w hw⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
