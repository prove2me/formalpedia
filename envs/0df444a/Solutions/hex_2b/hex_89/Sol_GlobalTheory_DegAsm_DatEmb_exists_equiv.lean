-- Prove2me | solution 1 for GlobalTheory.DegAsm.DatEmb.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:27:54.449067+00:00
-- url     : https://prove2.me/submissions/fef944d3-66b3-4d32-b277-14eb29612d33

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBound
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_bc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLiftEmbeddedDatumOfTermStatement
import Definitions.hex_15.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpace
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b0.Thm_GlobalTheory_DegCnt_Compl_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.DatEmb
open GlobalTheory.Mass
variable {K V W C : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup C] [Module K C]
namespace GlobalTheory.DegAsm.DatEmb
theorem _root_.solution (X : Submodule K V) (e : W →ₗ[K] V) (c : C →ₗ[K] V) (he : ∀ w, e w ∈ X → w = 0)
    (hc : ∀ y, c y ∈ X → y = 0) (h1 : ∀ w, ∃ y, e w - c y ∈ X) (h2 : ∀ y, ∃ w, e w - c y ∈ X) :
    ∃ φ : W ≃ₗ[K] C, ∀ w, e w - c (φ w) ∈ X := by
  let q := X.mkQ
  have ie : Function.Injective (q ∘ₗ e) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact he w ((Submodule.Quotient.mk_eq_zero X).1 hw)
  have ic : Function.Injective (q ∘ₗ c) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hc y ((Submodule.Quotient.mk_eq_zero X).1 hy)
  have hr : LinearMap.range (q ∘ₗ e) = LinearMap.range (q ∘ₗ c) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨y, hy⟩ := h1 w
      exact ⟨y, ((Submodule.Quotient.eq X).2 hy).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨w, hw⟩ := h2 y
      exact ⟨w, (Submodule.Quotient.eq X).2 hw⟩
  refine ⟨(LinearEquiv.ofInjective _ ie).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective _ ic).symm), fun w => ?_⟩
  have key := congrArg Subtype.val ((LinearEquiv.ofInjective _ ic).apply_symm_apply
    (LinearEquiv.ofEq _ _ hr (LinearEquiv.ofInjective _ ie w)))
  simp only [LinearEquiv.ofInjective_apply, LinearEquiv.coe_ofEq_apply] at key
  exact (Submodule.Quotient.eq X).1 key.symm
end GlobalTheory.DegAsm.DatEmb
