-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.basisAlong_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:28:15.57567+00:00
-- url     : https://prove2.me/submissions/6f35d397-bf90-4faa-9425-3d44fa759675

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_66.hex_10.Thm_GlobalTheory_Models_FamTest_gs_one
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Xo : ∀ l : Level H, Moduli D l} {n N : ℕ}
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.LN
variable {Z : Scheme.{0}} (G : Over Z) (N : ℕ)
namespace GlobalTheory.Models.FamTest
theorem _root_.solution {T T' : Over Z} (h : T' ⟶ T) (hb : Function.Bijective (fst T' G).left.appTop.hom) :
    BasisAlong G (Inh.trivLB G.left) N h (fun _ : Fin 1 => oneSec _ _) := by
  intro s
  have le : (⊤ : (T' ⊗ G).left.Opens) ≤
      LB.wchart (Inh.trivLB G.left) (fun _ : Fin 1 => (snd T' G).left) (fun _ => PUnit.unit) := fun y _ =>
    Set.mem_iInter.2 fun _ => trivial
  have gv : ∀ (c : Γ(T'.left, ⊤)) (y : (T' ⊗ G).left),
      gs (fst T' G).left y ⊤ c = gs (𝟙 _) y ⊤ ((fst T' G).left.appTop.hom c) := fun c y =>
    ((gs_pull (𝟙 _) (fst T' G).left y ⊤ trivial c).trans (by rw [Category.id_comp])).symm
  have o : ∀ (y : (T' ⊗ G).left) J, sval (L := Inh.trivLB G.left) (φ := fun _ : Fin 1 => (snd T G).left)
      (ε := fun _ => (N : ℤ)) (oneSec _ _) (h ▷ G).left y J = 1 := fun y J =>
    gs_one _ _ _ (Set.mem_iInter.2 fun _ => trivial)
  obtain ⟨c, hc⟩ := hb.2 (((T' ⊗ G).left.presheaf.map (homOfLE le).op).hom (s.f (fun _ => PUnit.unit)))
  have H : Lin G (Inh.trivLB G.left) N h (fun _ : Fin 1 => oneSec _ _) (fun _ => c) s := by
    intro y J hJ
    rw [Fin.sum_univ_one, o, _root_.mul_one, gv, hc]
    exact (gs_res (𝟙 _) y le trivial _).symm
  refine ⟨fun _ => c, H, fun c' H' => funext fun k => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine hb.1 (fn_ext fun y _ => ?_)
  have e1 := (H' y (fun _ => PUnit.unit) (fun _ => trivial)).symm.trans (H y (fun _ => PUnit.unit) (fun _ => trivial))
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at e1
  have e2 := ((congrArg (_ * ·) (o y _)).symm.trans e1).trans (congrArg (_ * ·) (o y _))
  rw [_root_.mul_one, _root_.mul_one, gv, gv] at e2
  exact e2
end GlobalTheory.Models.FamTest
