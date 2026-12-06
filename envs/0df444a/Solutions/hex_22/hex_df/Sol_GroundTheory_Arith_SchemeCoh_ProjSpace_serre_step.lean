-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.serre_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:07:26.811749+00:00
-- url     : https://prove2.me/submissions/1f13cd83-ae22-4d7f-911b-aad89b9ed489

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux
import Definitions.hex_3f.hex_43.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerreP
import Theorems.hex_3d.hex_06.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_generatingSections_twist
import Theorems.hex_06.hex_e6.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_H_twist_free
import Theorems.hex_0a.hex_08.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isCoherent_freeP
import Theorems.hex_21.hex_c3.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isCoherent_twist
import Theorems.hex_68.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_subsingleton_H_twist_free
import Theorems.hex_de.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_kernel
import Theorems.hex_c0.hex_71.Thm_GroundTheory_Arith_SchemeCoh_shortExact_tensorEquiv
import Theorems.hex_ba.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_tensorEquivOfInvertible_functor
import Theorems.hex_c7.hex_f2.Thm_P2M_GroundTheory_Arith_SchemeCoh_finite_H_X__e868f55d8f16
import Theorems.hex_68.hex_e7.Thm_P2M_GroundTheory_Arith_SchemeCoh_subsingleton_H_X__21182fd668e8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
end ProjSpace
end
end GroundTheory.Arith.SchemeCoh
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ}
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem solution (p : ℕ)
    (ih : ∀ R : (projectiveSpace A n).Modules, IsCoherent R →
      Module.Finite A (Sheaf.H.{w'} (modulesAb R) (p + 1)) ∧
      ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Subsingleton (Sheaf.H.{w'} (modulesAb (twist R q)) (p + 1)))
    (G : (projectiveSpace A n).Modules) (hG : IsCoherent G) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb G) p) ∧
      (0 < p → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
        Subsingleton (Sheaf.H.{w'} (modulesAb (twist G q)) p)) := by
  have := hG.1
  obtain ⟨q₀, hq₀⟩ := exists_generatingSections_twist G hG
  obtain ⟨σ, hσ⟩ := hq₀ q₀ le_rfl
  have : Finite σ.I := hσ.finite
  let ψ : freeP A n σ.I ⟶ twist G q₀ := σ.π
  have : Epi ψ := σ.epi
  have hK : IsCoherent (kernel ψ) := isCoherent_kernel ψ (isCoherent_freeP σ.I)
  let S : ShortComplex (projectiveSpace A n).Modules :=
    ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
  have hS : S.ShortExact := ⟨S.exact_of_f_is_kernel (kernelIsKernel ψ)⟩
  have hSk : ∀ k : ℤ, (S.map (twistEquiv (A := A) (n := n) k).functor).ShortExact := fun k =>
    shortExact_tensorEquiv _ hS
  have eK : ∀ k : ℤ, (S.map (twistEquiv (A := A) (n := n) k).functor).X₁ ≅ twist (kernel ψ) k :=
    fun k => eqToIso (twistEquiv_obj k _)
  have eG : ∀ k : ℤ, (S.map (twistEquiv (A := A) (n := n) k).functor).X₃ ≅ twist G (q₀ + k) :=
    fun k => eqToIso (twistEquiv_obj k _) ≪≫ twistTwistIso G q₀ k
  constructor
  · have h1 : Module.Finite A (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) (-q₀)).functor).X₁) (p + 1)) :=
      have := (ih _ (isCoherent_twist hK (-q₀))).1
      Module.Finite.equiv (H.linearEquivOfIso A (eK (-q₀)) (p + 1)).symm
    have h2 : Module.Finite A (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) (-q₀)).functor).X₂) p) :=
      finite_H_twist_free σ.I (-q₀) p
    have h3 := finite_H_X₃ A (hSk (-q₀)) p
    have e : (S.map (twistEquiv (A := A) (n := n) (-q₀)).functor).X₃ ≅ G :=
      eG (-q₀) ≪≫ eqToIso (congrArg (twist G) (add_neg_cancel (q₀ : ℤ))) ≪≫ twistZero G
    exact Module.Finite.equiv (H.linearEquivOfIso A e p)
  · intro hp
    obtain ⟨q₁, hq₁⟩ := (ih (kernel ψ) hK).2
    refine ⟨q₀ + q₁, fun q hq => ?_⟩
    have h1 : Subsingleton (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) ((q - q₀ : ℕ) : ℤ)).functor).X₁) (p + 1)) :=
      have := hq₁ (q - q₀) (by omega)
      (H.linearEquivOfIso A (eK ((q - q₀ : ℕ) : ℤ)) (p + 1)).toEquiv.subsingleton
    have h2 : Subsingleton (Sheaf.H.{w'}
        (modulesAb (S.map (twistEquiv (A := A) (n := n) ((q - q₀ : ℕ) : ℤ)).functor).X₂) p) :=
      subsingleton_H_twist_free σ.I (Int.natCast_nonneg _) hp
    have h3 := subsingleton_H_X₃ (hSk ((q - q₀ : ℕ) : ℤ)) p
    have e : (S.map (twistEquiv (A := A) (n := n) ((q - q₀ : ℕ) : ℤ)).functor).X₃ ≅ twist G q :=
      eG _ ≪≫ eqToIso (congrArg (twist G) (by omega))
    exact (H.linearEquivOfIso A e p).symm.toEquiv.subsingleton
