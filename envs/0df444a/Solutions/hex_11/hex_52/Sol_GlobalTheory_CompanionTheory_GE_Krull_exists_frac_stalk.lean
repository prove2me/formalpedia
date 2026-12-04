-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Krull.exists_frac_stalk
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T21:23:57.940654+00:00
-- url     : https://prove2.me/submissions/064d2087-4a3c-41d5-ba3d-a680a77b63a0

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
theorem solution {Y : Scheme.{0}} {W : Y.Opens} (hW : IsAffineOpen W) (y : Y) (hy : y ∈ W)
    (s : Y.presheaf.stalk y) :
    ∃ a u : Γ(Y, W), IsUnit (Y.presheaf.germ W y hy u) ∧
      s * Y.presheaf.germ W y hy u = Y.presheaf.germ W y hy a := by
  have := hW.isLocalization_stalk ⟨y, hy⟩
  algebraize [(Y.presheaf.germ W y hy).hom]
  obtain ⟨⟨a, ⟨u, hu⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl s
  refine ⟨a, u, ?_, ?_⟩
  · exact IsLocalization.map_units (M := (hW.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl) (Y.presheaf.stalk y) ⟨u, hu⟩
  · exact IsLocalization.mk'_spec (Y.presheaf.stalk y) a ⟨u, hu⟩
