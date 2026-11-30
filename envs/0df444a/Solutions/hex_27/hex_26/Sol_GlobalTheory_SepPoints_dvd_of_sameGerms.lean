-- Prove2me | solution 1 for GlobalTheory.SepPoints.dvd_of_sameGerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:40.982055+00:00
-- url     : https://prove2.me/submissions/f90c7581-3b4c-4ad4-ab43-fd7315549cda

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_a4.hex_25.Thm_GlobalTheory_SepPoints_exists_sec_three
import Theorems.hex_7f.hex_16.Thm_GlobalTheory_SepPoints_meetsFibres_transl
import Theorems.hex_b1.hex_54.Thm_GlobalTheory_SepPoints_associated_sval_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ff.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_dvd_descend
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : LB G.left}
variable {B : Over S} (θ : LB.Sec (LB.LinComb L (fun _ : Fin 1 => (snd B G).left) (fun _ => 1)))
namespace GlobalTheory.SepPoints
theorem _root_.solution [Flat G.hom] [GeometricallyIntegral G.hom] (hL : L.IsLB)
    (t : LB.Gen (Theta G L)) (ht : t.IsGen) (hD : MeetsFibres (fst B G).left (nonzeroLocus θ))
    (m : ℕ) [Surjective (mulA G m).left] {X : Over S} (v : X ⟶ B) (x y a : X ⟶ G)
    (H : SameGerms L (m + 2) x y) (q : X.left) (J) (hJ : Good L q J) :
    sval θ (lift v (a * y)).left q J ∣ sval θ (lift v (a * x)).left q J := by
  have : Flat (fst X G).left := inferInstanceAs (Flat (pullback.fst X.hom G.hom))
  have : GeometricallyIntegral (fst X G).left :=
    inferInstanceAs (GeometricallyIntegral (pullback.fst X.hom G.hom))
  have : Surjective (𝟙 G : G ⟶ G).left := inferInstanceAs (Surjective (𝟙 G.left))
  have : IsIso (GrpObj.inv : G ⟶ G).left := inferInstanceAs (IsIso ((Over.forget S).map GrpObj.inv))
  have : Surjective (mulA G m)⁻¹.left :=
    inferInstanceAs (Surjective ((mulA G m).left ≫ (GrpObj.inv : G ⟶ G).left))
  let c : X ⊗ G ⟶ G := ((fst X G ≫ a) * snd X G ^ m)⁻¹
  obtain ⟨w, ⟨h₁, h₂⟩, rfl⟩ := ((meetsFibres_transl hD v x (𝟙 G)).inf
    (meetsFibres_transl hD v (x * a⁻¹) (mulA G m)⁻¹)) q
  let χ : Fin 4 → ((X ⊗ G).left ⟶ G.left) :=
    ![(fst X G ≫ a).left, (snd X G).left, c.left, (1 : X ⊗ G ⟶ G).left]
  choose i hi using fun k => exists_chart hL (χ k w)
  obtain ⟨V, hV, hwV, hle⟩ := exists_isAffineOpen_mem_and_subset (X := (X ⊗ G).left)
    (U := LB.wchart L χ i) (x := w) (Set.mem_iInter.2 hi)
  let κ : overRes (T := X ⊗ G) V ⟶ X ⊗ G := overResι V
  have : IsAffine (overRes (T := X ⊗ G) V).left := hV
  obtain ⟨s, hs⟩ := exists_sec_three θ hL t ht (κ ≫ fst X G ≫ v) (κ ≫ fst X G ≫ a) (κ ≫ snd X G)
    (κ ≫ c) m (by
      rw [← MonObj.comp_pow, ← MonObj.comp_mul, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one])
    i (fun k z => by
      have := Set.mem_iInter.1 (hle z.2) k
      fin_cases k
      · exact this
      · exact this
      · exact this
      · rw [← MonObj.comp_one κ]; exact this)
  let z : (overRes (T := X ⊗ G) V).left := ⟨w, hwV⟩
  choose I hI using fun ψ : (overRes (T := X ⊗ G) V).left ⟶ G.left => exists_chart hL (ψ z)
  have key := (hs _ z I hI).symm.trans ((H _ (κ ≫ fst X G) s z I hI).trans (hs _ z I hI))
  have unit : ∀ (d : X ⊗ G ⟶ G) (d' : overRes (T := X ⊗ G) V ⟶ G), d' = κ ≫ d →
      (lift (fst X G ≫ v) d).left w ∈ nonzeroLocus θ →
      IsUnit (sval θ (lift (κ ≫ fst X G ≫ v) d').left z I) := by
    rintro d _ rfl hd
    obtain ⟨k, hk⟩ := Opens.mem_iSup.1 hd
    rw [← comp_lift]
    exact isUnit_sval θ _ z hI k hk
  have u₁ := unit _ ((κ ≫ snd X G) * ((κ ≫ fst X G) ≫ x)) (by
    rw [MonObj.comp_mul, Category.comp_id, Category.assoc, mul_comm]) h₁
  have u₂ := unit _ ((κ ≫ c) * ((κ ≫ fst X G) ≫ x)) (by
    rw [Category.assoc, ← MonObj.comp_mul]
    congr 1
    simp only [c, MonObj.comp_mul, GrpObj.comp_inv, MonObj.comp_pow, Category.comp_id, mul_inv]
    ac_rfl) h₂
  have dv := ((u₁.pow m).dvd_mul_right).1 ((u₂.dvd_mul_right).1
    (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans key.symm.dvd))
  have e : ∀ p : X ⟶ G, (lift (κ ≫ fst X G ≫ v) ((κ ≫ fst X G ≫ a) * ((κ ≫ fst X G) ≫ p))).left =
      (κ ≫ fst X G).left ≫ (lift v (a * p)).left := fun p => by
    rw [← Over.comp_left, comp_lift, MonObj.comp_mul]
    simp only [Category.assoc]
  rw [e, e] at dv
  have : Flat (κ ≫ fst X G).left := inferInstanceAs (Flat (V.ι ≫ (fst X G).left))
  exact dvd_descend (κ ≫ fst X G).left z
    (((associated_sval_comp θ _ (κ ≫ fst X G).left z hJ hI).symm.dvd.trans dv).trans
      (associated_sval_comp θ _ (κ ≫ fst X G).left z hJ hI).dvd)
end GlobalTheory.SepPoints
