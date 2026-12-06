-- Prove2me | solution 1 for GlobalTheory.VB.isVB_of_basis_stalk
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:58:11.984537+00:00
-- url     : https://prove2.me/submissions/017750de-0791-4b73-ad0f-c9b3f4c988f1

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Theorems.hex_d3.hex_86.Thm_GlobalTheory_QCoh_isLocalizedModule_germLinear
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen
import Theorems.hex_8f.hex_94.Thm_GlobalTheory_QCoh_mem_primeCompl_primeIdealOf_iff
import Theorems.hex_b0.hex_9f.Thm_GlobalTheory_VB_isFrame_of_basis_affine
import Theorems.hex_6e.hex_65.Thm_GlobalTheory_VB_nonempty_basis_of_localizedModule
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
section Finite
attribute [local instance 100] IsFiniteQC.isQuasicoherent
end Finite
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
section Finite
attribute [local instance 100] IsFiniteQC.isQuasicoherent
variable (F)
end Finite
end GlobalTheory.QCoh
end
end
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory GlobalTheory.VB
theorem solution (X : Scheme.{0}) [IsLocallyNoetherian X] (F : X.Modules)
    [GlobalTheory.QCoh.IsFiniteQC F] (r : ℕ)
    (h : ∀ x : X, Nonempty (Module.Basis (Fin r) (X.presheaf.stalk x) (F.presheaf.stalk x :))) :
    IsVB F r := by
  intro x
  obtain ⟨U, hU, hx, -⟩ := QCoh.exists_affine_mem_le (U := ⊤) x trivial
  obtain ⟨y, rfl⟩ : ∃ y : U, y.1 = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨b⟩ := h y
  have := QCoh.finite_sections F hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.FinitePresentation Γ(X, U) Γ(F, U) := Module.finitePresentation_of_finite _ _
  have := QCoh.isLocalizedModule_germLinear F hU y
  have := hU.isLocalization_stalk y
  obtain ⟨f, hf, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    (hU.primeIdealOf y).asIdeal.primeCompl (QCoh.germLinear F y) (X.presheaf.stalk (y : X)) b
  have := hU.isLocalization_basicOpen f
  have := QCoh.isLocalizedModule_resBasicOpen F hU f
  obtain ⟨c⟩ := nonempty_basis_of_localizedModule Γ(X, X.basicOpen f) (.powers f)
    (QCoh.resBasicOpen F f) b'
  exact ⟨X.basicOpen f, c, (QCoh.mem_primeCompl_primeIdealOf_iff hU y f).1 hf,
    isFrame_of_basis_affine (hU.basicOpen f) c⟩
