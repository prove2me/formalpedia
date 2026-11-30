-- Prove2me | solution 1 for GlobalTheory.expandsAt_cancel_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:39:10.681219+00:00
-- url     : https://prove2.me/submissions/57bff276-aff6-406a-82ed-f1412b825fd4

import Mathlib
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_9c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSecIsMul
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Theorems.hex_f1.hex_d8.Thm_GlobalTheory_expandsAtUpTo_succ
import Theorems.hex_09.hex_d5.Thm_GlobalTheory_secIsMul_gs
import Theorems.hex_2c.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_of_val
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
section
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
end
private theorem sval_eq_cst_mul_sval_of_secIsMul {R : Type} [CommRing R] {X Y Z : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
    {φ : K → (Y ⟶ X)} {ε : K → ℤ} {p : Y ⟶ Spec (CommRingCat.of R)} {a : R} {s s' : LB.Sec (LB.LinComb L φ ε)}
    (h : SecIsMul p a s' s) (r : Z ⟶ Y) (z : Z) {J : (Z ⟶ X) → L.ι} (hJ : Good L z J) :
    sval s' r z J = cst (r ≫ p) z a * sval s r z J := by
  unfold sval
  exact secIsMul_gs h r z _ (hJ.mem φ r)
private theorem cst_one_rings_of_integers {V : Type} [CommRing V] {Z : Scheme.{0}} (q : Z ⟶ Sp V) (z : Z) : cst q z 1 = 1 := by
  unfold cst
  rw [map_one, gs_eq q z ⊤ (by simp), map_one, map_one]
end GlobalTheory
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : UnifPre (maximalIdeal V) D A G) (e n k : ℕ) (σ σ' : H0 U.LG.L k) (f f' : ∀ α : D.toPre.X, D.toPre.SecB k α), SecIsMul G.hom (ϖ ^ n) σ' σ → (∀ α, SecIsMul D.toPre.P.A.hom (ϖ ^ n) (f' α) (f α)) → U.ExpandsAt (e + n) k σ' f' → U.ExpandsAt e k σ f := by
  intro V _ _ _ ϖ hϖ D A G _ _ U e n k σ σ' f f' hσ hf hE
  have hA : ∀ e', pGl U e' ≫ D.toPre.P.A.hom = fGl (maximalIdeal V) G e' ≫ G.hom := fun e' =>
    (U.gt e').pG.w.trans pullback.condition.symm
  obtain ⟨S, hS⟩ := expandsAt_val U (e + n) k σ' f' hE
  have hstep : ∀ m c, ExpandsAtUpTo U (e + m) k σ f S (ϖ ^ m * c) → ExpandsAtUpTo U e k σ f S c := by
    intro m
    induction m with
    | zero => intro c h; simpa using h
    | succ m ih =>
      intro c h
      refine ih c (expandsAtUpTo_succ hϖ U (e + m) k σ f S (ϖ ^ m * c) ?_)
      rw [pow_succ', _root_.mul_assoc] at h
      exact h
  have h0 : ExpandsAtUpTo U (e + n) k σ f S (ϖ ^ n * 1) := by
    intro y J hJ
    obtain ⟨h1, h2⟩ := hS _ (𝟙 _) y J hJ
    simp only [Category.id_comp] at h1 h2
    have hsval : ∀ α, sval (f' α) (pGl U (e + n)) y J =
        cst (fGl (maximalIdeal V) G (e + n) ≫ G.hom) y (ϖ ^ n) * sval (f α) (pGl U (e + n)) y J := fun α => by
      rw [sval_eq_cst_mul_sval_of_secIsMul (hf α) _ _ hJ, hA]
    refine ⟨fun α hα => ?_, fun jL hL => ?_⟩
    · have := h1 α hα
      rw [hsval α] at this
      rwa [_root_.mul_one]
    · have := h2 jL (by simpa using hL)
      have hsv : sv U k σ' (fGl (maximalIdeal V) G (e + n)) y jL =
          cst (fGl (maximalIdeal V) G (e + n) ≫ G.hom) y (ϖ ^ n) * sv U k σ (fGl (maximalIdeal V) G (e + n)) y jL :=
        secIsMul_gs hσ _ y _ (Set.mem_iInter.2 fun _ => by simpa using hL)
      have e8 : ∑ α ∈ S, sval (f' α) (pGl U (e + n)) y J * (val (tG U (e + n) α) (𝟙 _) y J).val =
          ∑ α ∈ S, cst (fGl (maximalIdeal V) G (e + n) ≫ G.hom) y (ϖ ^ n) *
            (sval (f α) (pGl U (e + n)) y J * (val (tG U (e + n) α) (𝟙 _) y J).val) :=
        Finset.sum_congr rfl fun α _ => by rw [hsval α, _root_.mul_assoc]
      rw [hsv, e8] at this
      rw [_root_.mul_one, mul_sub, Finset.mul_sum, sub_eq_zero, ← this]
      ring
  have h1' := hstep n 1 h0
  refine expandsAt_of_val U e k σ f S (fun y J hJ => ?_)
  obtain ⟨a1, a2⟩ := h1' y J hJ
  refine ⟨fun α hα => ?_, fun jL hL => ?_⟩
  · have := a1 α hα
    rwa [cst_one_rings_of_integers, _root_.one_mul] at this
  · have := a2 jL hL
    rwa [cst_one_rings_of_integers, _root_.one_mul, sub_eq_zero] at this
end GlobalTheory
