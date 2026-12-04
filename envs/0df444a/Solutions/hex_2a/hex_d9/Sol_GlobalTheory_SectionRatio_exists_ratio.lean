-- Prove2me | solution 1 for GlobalTheory.SectionRatio.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:21.532158+00:00
-- url     : https://prove2.me/submissions/e52f6af1-8621-47fe-acd6-18ee41125fad

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemBasicOpenIffGs
import Theorems.hex_0a.hex_aa.Thm_GlobalTheory_SectionRatio_mem_basicOpen_iff_gs
import Theorems.hex_75.hex_84.Thm_GlobalTheory_SectionRatio_exists_quot
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.SectionRatio
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
private theorem exists_global_unit_of_compatible_of_iSup_eq {Y : Scheme.{0}} {P : Type} (W : P → Y.Opens) (hW : ∀ y, ∃ p, y ∈ W p)
    (q : ∀ p, Γ(Y, W p))
    (hq : ∀ p p' (y : Y), y ∈ W p → y ∈ W p' → gs (𝟙 Y) y (W p) (q p) = gs (𝟙 Y) y (W p') (q p')) :
    ∃ c : Γ(Y, ⊤), ∀ p (y : Y), y ∈ W p → gs (𝟙 Y) y ⊤ c = gs (𝟙 Y) y (W p) (q p) := by
  have hcov : (⊤ : Y.Opens) ≤ iSup W := fun y _ => by
    obtain ⟨p, hp⟩ := hW y
    exact Opens.mem_iSup.2 ⟨p, hp⟩
  have hcomp : TopCat.Presheaf.IsCompatible Y.sheaf.1 W q := by
    intro p p'
    apply fn_ext
    intro y hy
    exact (gs_res (𝟙 Y) y inf_le_left hy (q p)).trans
      ((hq p p' y hy.1 hy.2).trans (gs_res (𝟙 Y) y inf_le_right hy (q p')).symm)
  obtain ⟨c, hc, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf W ⊤ (fun p => homOfLE le_top) hcov q hcomp
  refine ⟨c, fun p y hy => ?_⟩
  rw [← hc p]
  exact (gs_res (𝟙 Y) y le_top hy c).symm
private theorem gs_id_linComb_eq_trF_mul_sval {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    (s : LB.Sec (LB.LinComb L φ ε)) (j : K → L.ι) (y : Y) (hy : y ∈ (LB.LinComb L φ ε).U j)
    (J : (Y ⟶ X) → L.ι) (hJ : Good L y J) :
    gs (𝟙 Y) y ((LB.LinComb L φ ε).U j) (s.f j) =
      (trF φ ε (𝟙 Y) y j (fun k => J (𝟙 Y ≫ φ k))).val * sval s (𝟙 Y) y J :=
  sec_trans s (𝟙 Y) y hy (hJ.mem φ (𝟙 Y))
end GlobalTheory.SectionRatio
end

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SectionRatio
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
namespace GlobalTheory.SectionRatio
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    {Ix : Type} (a b : Ix → LB.Sec (LB.LinComb L φ ε))
    (hb : ∀ (y : Y) (J), Good L y J → ∃ i, IsUnit (sval (b i) (𝟙 Y) y J))
    (hab : ∀ i i' (y : Y) (J), Good L y J →
      sval (a i) (𝟙 Y) y J * sval (b i') (𝟙 Y) y J = sval (a i') (𝟙 Y) y J * sval (b i) (𝟙 Y) y J) :
    ∃ c : Γ(Y, ⊤), ∀ i (y : Y) (J), Good L y J →
      sval (a i) (𝟙 Y) y J = gs (𝟙 Y) y ⊤ c * sval (b i) (𝟙 Y) y J := by

  let W : Ix × (K → L.ι) → Y.Opens := fun p => Y.basicOpen ((b p.1).f p.2)
  choose q hq using fun p : Ix × (K → L.ι) => exists_quot ((a p.1).f p.2) ((b p.1).f p.2)
  have goodAt : ∀ y : Y, ∃ J, Good L y J := fun y => by
    obtain ⟨J, hJ, -⟩ := exists_good L hL y (K := Empty) (fun e => e.elim) (fun e => e.elim)
      (fun e => e.elim) (fun e => e.elim)
    exact ⟨J, hJ⟩

  have loc : ∀ p (y : Y), y ∈ W p → ∀ J, Good L y J →
      gs (𝟙 Y) y (W p) (q p) * sval (b p.1) (𝟙 Y) y J = sval (a p.1) (𝟙 Y) y J ∧
        IsUnit (sval (b p.1) (𝟙 Y) y J) := by
    intro p y hy J hJ
    have hyc : y ∈ (LB.LinComb L φ ε).U p.2 := Y.basicOpen_le _ hy
    have e := hq p y hy
    rw [gs_id_linComb_eq_trF_mul_sval (b p.1) p.2 y hyc J hJ, gs_id_linComb_eq_trF_mul_sval (a p.1) p.2 y hyc J hJ] at e
    have hu := (mem_basicOpen_iff_gs ((b p.1).f p.2) y hyc).1 hy
    rw [gs_id_linComb_eq_trF_mul_sval (b p.1) p.2 y hyc J hJ] at hu
    set T := trF φ ε (𝟙 Y) y p.2 (fun k => J (𝟙 Y ≫ φ k))
    refine ⟨?_, isUnit_of_mul_isUnit_right hu⟩
    apply T.isUnit.mul_left_cancel
    linear_combination e
  obtain ⟨c, hc⟩ := exists_global_unit_of_compatible_of_iSup_eq W (fun y => by
      obtain ⟨J, hJ⟩ := goodAt y
      obtain ⟨i, hi⟩ := hb y J hJ
      exact ⟨(i, fun k => J (𝟙 Y ≫ φ k)),
        (mem_basicOpen_iff_gs ((b i).f _) y (hJ.mem φ (𝟙 Y))).2 hi⟩) q
    (fun p p' y hy hy' => by
      obtain ⟨J, hJ⟩ := goodAt y
      obtain ⟨e1, u1⟩ := loc p y hy J hJ
      obtain ⟨e2, u2⟩ := loc p' y hy' J hJ
      have e3 := hab p.1 p'.1 y J hJ
      apply (u1.mul u2).mul_right_cancel
      linear_combination sval (b p'.1) (𝟙 Y) y J * e1 + e3 - sval (b p.1) (𝟙 Y) y J * e2)
  refine ⟨c, fun i y J hJ => ?_⟩
  obtain ⟨i₀, h₀⟩ := hb y J hJ
  have hy₀ : y ∈ W (i₀, fun k => J (𝟙 Y ≫ φ k)) :=
    (mem_basicOpen_iff_gs ((b i₀).f _) y (hJ.mem φ (𝟙 Y))).2 h₀
  obtain ⟨e1, -⟩ := loc _ y hy₀ J hJ
  rw [hc _ y hy₀]
  apply h₀.mul_right_cancel
  linear_combination hab i i₀ y J hJ - sval (b i) (𝟙 Y) y J * e1
end GlobalTheory.SectionRatio
