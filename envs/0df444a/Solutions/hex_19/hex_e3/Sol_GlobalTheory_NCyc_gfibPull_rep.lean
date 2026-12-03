-- Prove2me | solution 1 for GlobalTheory.NCyc.gfibPull_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:31:07.081207+00:00
-- url     : https://prove2.me/submissions/af9ebb71-f903-4d19-a367-c8f4774ba219

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Theorems.hex_de.hex_b1.Thm_GlobalTheory_NCyc_gfibMap_aut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
attribute [instance] StrictLoc.ring StrictLoc.isLocal
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable {O : Type} [CommRing O] (K : Type) [Field K] [Algebra O K]
namespace GlobalTheory.NCyc
theorem _root_.solution {T T' : Scheme.{0}} {g : T ⟶ Spec (CommRingCat.of O)} {g' : T' ⟶ Spec (CommRingCat.of O)}
    (u : T ⟶ T') (hu : u ≫ g' = g) (n : ℕ) (σ : K ≃ₐ[O] K) :
    (gfibPull R K u hu n).comp (gfibRep R K g' n σ) = (gfibRep R K g n σ).comp (gfibPull R K u hu n) := by
  change (GlobalTheory.Et.pull R n (gfibMap K u hu)).comp (GlobalTheory.Et.pull R n (gfibAut K g' σ)) =
    (GlobalTheory.Et.pull R n (gfibAut K g σ)).comp (GlobalTheory.Et.pull R n (gfibMap K u hu))
  rw [← GlobalTheory.Et.pull_comp, ← GlobalTheory.Et.pull_comp, gfibMap_aut]
end GlobalTheory.NCyc
