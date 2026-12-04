-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.mem_of_cst_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:04.482557+00:00
-- url     : https://prove2.me/submissions/d2524786-55c3-4226-9a84-16b224ef310c

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_9e.hex_46.Thm_GlobalTheory_ConstFam_stalkMap_injective_of_flat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
omit [IsDomain R]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution {J : Ideal R} {Y : Scheme.{0}} (p : Y ⟶ Sp (R ⧸ J)) [Flat p] (y : Y)
    (hy : (p ≫ spMap (Ideal.Quotient.mk J)) y = closedPoint R) {a : R}
    (h : cst (p ≫ spMap (Ideal.Quotient.mk J)) y a = 0) : a ∈ J := by
  rw [cst_comp] at h
  have h₁ : cst (𝟙 _) (p y) (Ideal.Quotient.mk J a) = 0 := by
    refine stalkMap_injective_of_flat p y ?_
    rw [H1.cst_stalkMap, Category.comp_id, h, map_zero]
  rw [cst, gs_eq _ _ ⊤ trivial] at h₁
  obtain ⟨W, hW, i₁, i₂, e⟩ := TopCat.Presheaf.germ_eq (Sp (R ⧸ J)).presheaf (U := ⊤) (V := ⊤) (p y) trivial trivial
    _ 0 (h₁.trans (map_zero _).symm)
  have hWt : W = ⊤ := top_le_iff.1 fun z _ => by
    refine Specializes.mem_open ((PrimeSpectrum.le_iff_specializes z (p y)).1 fun t ht => ?_) W.isOpen hW
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    have h₂ : t ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk J) (p y)).asIdeal := by
      rw [show PrimeSpectrum.comap (Ideal.Quotient.mk J) (p y) = closedPoint R from hy]
      exact le_maximalIdeal (PrimeSpectrum.comap (Ideal.Quotient.mk J) z).isPrime.ne_top ht
    exact h₂
  subst hWt
  rw [map_zero, Subsingleton.elim i₁ (𝟙 _)] at e
  refine Ideal.Quotient.eq_zero_iff_mem.1
    ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ J))).inv).1 ?_)
  simp only [op_id, CategoryTheory.Functor.map_id] at e
  exact e.trans (map_zero _).symm
end GlobalTheory.ThetaUnit
