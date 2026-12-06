-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.RelSerre.exists_vanishing_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:23:57.192405+00:00
-- url     : https://prove2.me/submissions/98f6c631-d3b5-4e2b-b981-761de87967e9

import Mathlib
import Definitions.hex_b2.hex_1f.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreLocal
import Definitions.hex_2d.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelSerreAffine
import Theorems.hex_3d.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_isCoherent_pushforward
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_de.hex_8e.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_subsingleton_H_twist
import Theorems.hex_5a.hex_84.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_H
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_70.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_twistMap_bijective
import Theorems.hex_ab.hex_b6.Thm_GroundTheory_Arith_SchemeCoh_RelSerre_embedProj_isOver
import Theorems.hex_ff.hex_08.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_pullbackUnitApp
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback
import Theorems.hex_d2.hex_c5.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_tensor_of_invertible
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (i : X ⟶ projectiveSpace A n) [IsClosedImmersion i]
  [i.IsOver (Spec (.of A))]
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
theorem exists_subsingleton_H_twist (F : X.Modules) (hF : IsCoherent F) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ p : ℕ, 0 < p →
      Subsingleton (Sheaf.H.{w'} (modulesAb (twist i F q)) p) := by
  have := hF.1
  obtain ⟨q₀, hq₀⟩ := ProjSpace.exists_subsingleton_H_twist.{w'} _ (isCoherent_pushforward i hF)
  refine ⟨q₀, fun q hq p hp => ?_⟩
  have h₁ := hq₀ q hq p hp
  have e₁ := HLinearEquivPushforward.{w'} i (twist i F q) p
  have e₂ : Sheaf.H.{w'} (modulesAb (ProjSpace.twist ((Scheme.Modules.pushforward i).obj F) q)) p ≃+
      Sheaf.H.{w'} (modulesAb ((Scheme.Modules.pushforward i).obj (twist i F q))) p :=
    ((H.moduleFunctor.{w'} A p).mapIso (pushforwardTwistIso i F q)).toLinearEquiv.toAddEquiv
  exact e₁.toEquiv.subsingleton_congr.2 (e₂.toEquiv.subsingleton_congr.1 h₁)
end ProjScheme
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (i : X ⟶ projectiveSpace A n) [IsClosedImmersion i]
  [i.IsOver (Spec (.of A))]
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
include i
theorem finite_H (F : X.Modules) (hF : IsCoherent F) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb F) p) := by
  have := hF.1
  have := ProjSpace.finite_H.{w'} _ (isCoherent_pushforward i hF) p
  exact Module.Finite.equiv (HLinearEquivPushforward.{w'} i F p).symm
end ProjScheme
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
namespace ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
end ProjTwist
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
namespace ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
end ProjTwist
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}} (i : X ⟶ projectiveSpace A n)
  [IsClosedImmersion i]
omit [IsClosedImmersion i]
end ProjScheme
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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.RelSerre
variable {A : Type u} [CommRing A] {X X' : Scheme.{u}} [X.Over (Spec (.of A))] {N : ℕ}
  (i : X' ⟶ projectiveSpace A N) (ψ : X' ⟶ X)
  (h : i ≫ ProjSpace.toSpecBase A N = ψ ≫ (X ↘ Spec (.of A)))
attribute [local instance] algebraOfOver
theorem solution [IsClosedImmersion i] [IsSeparated (X ↘ Spec (.of A))]
    {V : X.Opens} (hV : IsAffineOpen V) [IsNoetherianRing Γ(X, V)] (G : X'.Modules)
    (hG : IsCoherent G) :
    letI := overBase i ψ h hV
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      (∀ q : ℕ, Subsingleton
        (Sheaf.H.{u} (modulesAb ((ProjScheme.twist i G n).restrict (ψ ⁻¹ᵁ V).ι)) (q + 1))) ∧
      Module.Finite Γ(X, V)
        (Sheaf.H.{u} (modulesAb ((ProjScheme.twist i G n).restrict (ψ ⁻¹ᵁ V).ι)) 0) := by
  letI := overBase i ψ h hV
  haveI := embedProj_isOver i ψ h hV
  have hGr : IsCoherent (G.restrict (ψ ⁻¹ᵁ V).ι) := hG.restrict _
  obtain ⟨q₀, hq₀⟩ := ProjScheme.exists_subsingleton_H_twist.{u} (embedProj i ψ h hV) _ hGr
  refine ⟨q₀, fun n hn => ⟨fun q => ?_, ?_⟩⟩
  · have h1 := hq₀ n hn (q + 1) (Nat.succ_pos q)
    exact (H.linearEquivOfIso.{u} Γ(X, V) (twistRestrictIso i ψ h hV G n) (q + 1)).toEquiv.subsingleton_congr.1
      h1
  · have hc : IsCoherent (ProjScheme.twist (embedProj i ψ h hV) (G.restrict (ψ ⁻¹ᵁ V).ι) n) :=
      isCoherent_tensor_of_invertible hGr (ProjScheme.isInvertibleSheaf_twistingSheaf _ _)
    have h2 := ProjScheme.finite_H.{u} (embedProj i ψ h hV) _ hc 0
    exact Module.Finite.equiv (H.linearEquivOfIso.{u} Γ(X, V) (twistRestrictIso i ψ h hV G n) 0)
