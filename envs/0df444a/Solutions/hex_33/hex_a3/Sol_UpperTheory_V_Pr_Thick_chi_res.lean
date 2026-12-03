-- Prove2me | solution 1 for UpperTheory.V.Pr.Thick.chi_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T21:04:14.794697+00:00
-- url     : https://prove2.me/submissions/54f30dbe-c3aa-4571-a81a-0c6c11d5ba10

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_8f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SelfTwistEigenvalues_UnipTorsion
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_4a.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ThickAlg
import Theorems.hex_41.hex_be.Thm_UpperTheory_V_Pr_Thick_chi_ofRep
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
namespace UpperTheory.V.Pr.Thick
section Th
variable {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
private theorem gdet_map_chi_mapRingHom {n : ℕ} {A Q G : Type} [CommRing A] [CommRing Q] [Group G]
    (D : GDet n A G) (f : A →+* Q) (y : MonoidAlgebra A G) :
    (D.map f).chi (MonoidAlgebra.mapRingHom G f y) = (D.chi y).map f := by
  letI : Algebra A Q[X] := ((algebraMap Q Q[X]).comp f).toAlgebra
  let φ : A[X] →ₐ[A] Q[X] :=
    { Polynomial.mapRingHom f with
      commutes' := fun a => by simp [RingHom.algebraMap_toAlgebra] }
  have hn := D.nat A[X] Q[X] φ (MonoidAlgebra.single 1 X - MonoidAlgebra.mapRingHom G C y)
  have e : MonoidAlgebra.mapRingHom G (φ : A[X] →+* Q[X])
      (MonoidAlgebra.single 1 X - MonoidAlgebra.mapRingHom G C y) =
      MonoidAlgebra.single 1 X - MonoidAlgebra.mapRingHom G C (MonoidAlgebra.mapRingHom G f y) := by
    rw [map_sub, MonoidAlgebra.mapRingHom_single]
    congr 1
    · congr 1
      show Polynomial.map f X = X
      simp
    · rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp,
        ← MonoidAlgebra.mapRingHom_comp]
      congr 2
      exact RingHom.ext fun a => by simp [φ]
  rw [e] at hn
  unfold GDet.chi GDet.map
  exact hn
end Th
section Field
variable {κ K G : Type} [Field κ] [Field K] [Group G]
end Field
section Unip
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]
end Unip
end UpperTheory.V.Pr.Thick
end
end

set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Polynomial UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.W UpperTheory.V.CA
open UpperTheory UpperTheory.V UpperTheory.V.Pr UpperTheory.V.Pr.Thick
variable {l : ℕ} [Fact l.Prime] {G : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid G O n} (B : UniversalOrdinaryDeterminantRing r) {Q : Type} [CommRing Q] [IsLocalRing Q]
set_option maxHeartbeats 400000
namespace UpperTheory.V.Pr.Thick
theorem _root_.solution {u : G.St} {g : G.G₀} (hg : g ∈ r.Ip u) (f : B.B →+* Q)
    (hf : ∀ a ∈ maximalIdeal B.B, f a ∈ maximalIdeal Q) :
    ((B.u.D.chi (MonoidAlgebra.single g 1)).map f).map (residue Q) = (X - 1) ^ n := by
  haveI : IsLocalHom f := ⟨fun a ha => by
    by_contra hna
    exact (IsLocalRing.mem_maximalIdeal _).mp (hf a ((IsLocalRing.mem_maximalIdeal _).mpr hna)) ha⟩
  have hcomp : (residue Q).comp f = ((ResidueField.map f).comp (ResidueField.map (algebraMap O B.B))).comp
      (res O B.B : B.B →+* ResidueField O) := by
    ext x
    simp only [res, RingHom.coe_comp, Function.comp_apply]
    simp only [AlgHom.coe_ringHom_mk, RingHom.coe_mk, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp,
      RingEquiv.coe_toRingHom, Function.comp_apply]
    rw [← ResidueField.map_residue]
    congr 1
    symm
    generalize_proofs at *
    rename_i hb
    exact (RingEquiv.ofBijective (ResidueField.map (algebraMap O B.B)) hb).apply_symm_apply ((residue B.B) x)
  have hg1 : ∀ i, r.chib i g = 1 := by
    intro i
    have := (Subgroup.mem_inf.mp hg).2
    exact (Subgroup.mem_iInf.mp this i)
  rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, ← gdet_map_chi_mapRingHom, B.u.red, Resid.Dbar,
    MonoidAlgebra.mapRingHom_single, map_one, chi_ofRep]
  have hM : GDet.repAlg (diagRep r.chib) (ResidueField O) (MonoidAlgebra.single g 1) = 1 := by
    ext i k
    simp [GDet.repAlg, MonoidAlgebra.lift_single, diagRep, hg1]
  rw [hM, Matrix.charpoly_one]
  simp
end UpperTheory.V.Pr.Thick
