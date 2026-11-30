-- Prove2me | Definitions.hex_35.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionShapeOfTorsionCounts
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionShapeOfTorsionCounts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:35.966577+00:00
-- url     : https://prove2.me/theorems/3594c485-1c31-5e08-985f-cc222721067e
-- title:
--   Torsion Shape Of Torsion Counts
-- statement:
--   Definitions and structural lemmas for Torsion Shape Of Torsion Counts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionShapeOfTorsionCounts.lean

import Mathlib
import Definitions.hex_a9.hex_69.Def_Formalism_CharacterColumnKernels_StatementRho
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_54.hex_2b.Def_ReciprocityTheory_Hypotheses_GalCohDefs
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
import Definitions.hex_a5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCardTorsionLevelFractionRingQuot
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply


set_option autoImplicit false
open ReciprocityTheory.Gal
noncomputable section
namespace GlobalTheory.ShapeNeg.Shape
def kerProd {O : Type} [CommRing O] (c : O) {ι M N : Type} [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] :
    LinearMap.ker (c • LinearMap.id : (ι → M) × N →ₗ[O] (ι → M) × N) ≃
      (ι → LinearMap.ker (c • LinearMap.id : M →ₗ[O] M)) ×
        LinearMap.ker (c • LinearMap.id : N →ₗ[O] N) where
  toFun x := (fun i => ⟨x.1.1 i, by
      have h := LinearMap.mem_ker.1 x.2
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Prod.ext_iff, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.smul_apply, Pi.zero_apply] at h
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
      exact h.1 i⟩, ⟨x.1.2, by
      have h := LinearMap.mem_ker.1 x.2
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Prod.ext_iff, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
      exact h.2⟩)
  invFun y := ⟨(fun i => (y.1 i).1, y.2.1), by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, Prod.ext_iff,
        Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.smul_apply,
        Pi.zero_apply]
      refine ⟨fun i => ?_, ?_⟩
      · have := (y.1 i).2
        simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] using this
      · have := y.2.2
        simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] using this⟩
  left_inv x := rfl
  right_inv y := rfl
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end GlobalTheory.ShapeNeg.Shape


