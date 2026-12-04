-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Krull.exists_mul_eq_zero_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:21:40.757296+00:00
-- url     : https://prove2.me/submissions/2802d129-7767-4d53-a6f7-facbbf0bf65b

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_aa.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperBirationalPrimeCriterion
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Krull
theorem solution {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W) (y : Y)
    (hy : y ∈ W) (a : Γ(Y, W)) (e : Y.presheaf.germ W y hy a = 0) :
    ∃ u : Γ(Y, W), IsUnit (Y.presheaf.germ W y hy u) ∧ u * a = 0 := by
  have := hW.isLocalization_stalk ⟨y, hy⟩
  algebraize [(Y.presheaf.germ W y hy).hom]
  obtain ⟨⟨u, hu⟩, hua⟩ := (IsLocalization.map_eq_zero_iff (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl (Y.presheaf.stalk y) a).mp e
  refine ⟨u, ?_, hua⟩
  exact IsLocalization.map_units (M := (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) (Y.presheaf.stalk y) ⟨u, hu⟩
