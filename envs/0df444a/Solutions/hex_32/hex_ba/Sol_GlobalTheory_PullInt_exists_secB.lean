-- Prove2me | solution 1 for GlobalTheory.PullInt.exists_secB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:54.744491+00:00
-- url     : https://prove2.me/submissions/05dd02b0-1a6d-4db8-9c12-637051ff4bb1

import Mathlib
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_fd.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullbackSectionEndomorphismExpansion
import Theorems.hex_97.hex_2e.Thm_GlobalTheory_PullInt_oneLeft
import Theorems.hex_e9.hex_ba.Thm_GlobalTheory_PullInt_exists_zpow
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.PullInt
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable {U} (E : EndU U)
namespace GlobalTheory.PullInt
theorem _root_.solution (k' k : ℕ) (κ : LB.Gen (kapLB D.toPre E.aB k' k)) (hκ : κ.IsGen) (χ : D.toPre.X)
    (f : D.toPre.SecB k χ) :
    ∃ g : D.toPre.SecB k' (E.h χ), ∀ (Z : Scheme.{0}) (r : Z ⟶ D.toPre.P.A.left) (z : Z) (J), Good D.toPre.P.L z J →
      sval g r z J = sval f (r ≫ E.aB.left) z J * (val κ r z J *
        rigV D.toPre (r ≫ D.toPre.P.A.hom) z J ^ ((k' : ℤ) - k) * val (E.u χ) r z J).val := by
  obtain ⟨ρ, hρ, vρ⟩ := exists_zpow D.toPre.P.isLB (LB.pullGen D.toPre.P.L (fun _ : PUnit => eSec D.toPre.P.A)
    (fun _ => 1) D.toPre.rig D.toPre.P.A.hom) (pullGen_isGen _ _ _ _ D.toPre.rig_gen _) k' k
  obtain ⟨s, hs⟩ := exists_sec D.toPre.P.isLB (φ' := D.toPre.famφB (E.h χ)) (ε' := DegPre.famε k') (fun V _ h => by
      have p₁ := SectionScalarValuation.prod_famB D.toPre E.aB χ k h
      have p₂ := SectionScalarValuation.prod_famB D.toPre (𝟙 _) (E.h χ) k' h
      have e₃ : ∀ i, Over.Hom.left (𝟙 D.toPre.P.A) ≫ D.toPre.famφB (E.h χ) i = D.toPre.famφB (E.h χ) i :=
        fun i => by simp
      simp only [e₃] at p₂
      have p₃ : ∏ i, h (D.toPre.Oφ (𝟙 _) (E.h χ) i) ^ Oε i =
          h (𝟙 D.toPre.P.A * SectionScalarValuation.cQ D.toPre _ (E.h χ)).left ^ (1 : ℤ) * h (SectionScalarValuation.cQ D.toPre _ (E.h χ)).left ^ (-1 : ℤ) *
            h (Over.Hom.left (𝟙 D.toPre.P.A)) ^ (-1 : ℤ) * h (1 : D.toPre.P.A ⟶ D.toPre.P.A).left ^ (1 : ℤ) := by
        rw [Fin.prod_univ_four]; rfl
      have p₄ : ∏ i, h (D.toPre.Oφ E.aB χ i) ^ Oinvε i =
          h (E.aB * SectionScalarValuation.cQ D.toPre _ χ).left ^ (-1 : ℤ) * h (SectionScalarValuation.cQ D.toPre _ χ).left ^ (1 : ℤ) *
            h E.aB.left ^ (1 : ℤ) * h (1 : D.toPre.P.A ⟶ D.toPre.P.A).left ^ (-1 : ℤ) := by
        rw [Fin.prod_univ_four]; rfl
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [p₁, p₂, p₃, p₄]
      simp only [Fin.prod_univ_three, Matrix.cons_val, Fintype.prod_unique, oneLeft, Over.id_left]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow, ofMul_one]
      module)
    (pullMulSec f E.aB.left (LB.mulGen D.toPre.P.L _ _ _ _ (LB.mulGen D.toPre.P.L _ _ _ _ κ ρ) (E.u χ))
      (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ hκ hρ) (E.u_norm χ).1))
  refine ⟨s, fun Z r z J hJ => (hs Z r z J hJ).trans ((sval_pullMulSec _ _ _ _ r z hJ).trans ?_)⟩
  rw [val_mul hJ, val_mul hJ, vρ Z r z J hJ, val_pull hJ, rigV]
end GlobalTheory.PullInt
