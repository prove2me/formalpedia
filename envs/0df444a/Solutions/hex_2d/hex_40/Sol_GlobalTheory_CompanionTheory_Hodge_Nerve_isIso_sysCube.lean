-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.isIso_sysCube
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:27.7536+00:00
-- url     : https://prove2.me/submissions/2d03d42b-34eb-4020-9615-74fbecf6e19b

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_f6.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechStructureSheafComparison
import Theorems.hex_58.hex_eb.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_sysVertex_bijective
import Theorems.hex_22.hex_78.Thm_GlobalTheory_isIso_cechComplexMap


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
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R)) [Algebra R Γ(X, ⊤)]
  {P : Type} [SemilatticeInf P] (S : MainStatements.Hodge.Sys X P) {κ : Type} (e : κ → P)
variable (hs : ∀ r : R, algebraMap R Γ(X, ⊤) r = s.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
namespace GlobalTheory.CompanionTheory.Hodge.Nerve
theorem _root_.solution [LinearOrder κ] : IsIso (GlobalTheory.cechComplexMap (sysCube s S e hs)) := by
  apply GlobalTheory.isIso_cechComplexMap
  intro t ht
  rw [sysCube, GlobalTheory.Cube.homMk_app, ModuleCat.hom_ofHom]
  exact sysVertex_bijective s S e hs t ht
end GlobalTheory.CompanionTheory.Hodge.Nerve
