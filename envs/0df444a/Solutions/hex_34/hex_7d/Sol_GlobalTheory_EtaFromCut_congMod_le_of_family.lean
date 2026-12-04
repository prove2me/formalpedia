-- Prove2me | solution 1 for GlobalTheory.EtaFromCut.congMod_le_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:59.667493+00:00
-- url     : https://prove2.me/submissions/e017eaac-9e1a-4c28-a8a5-650275d2d406

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_46.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOfMemCcAt
import Definitions.hex_90.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitLeOfFamily
import Theorems.hex_ef.hex_5f.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_baseChange_latIn
import Theorems.hex_35.hex_eb.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_eigSpan
import Theorems.hex_14.hex_1c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_fg_latIn
import Theorems.hex_11.hex_14.Thm_Formalism_NG_QuotientPowerLengths_congMod_le
import Theorems.hex_6e.hex_96.Thm_Formalism_NG_QuotientPowerLengths_mem_Vx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open GlobalTheory GlobalTheory.EtaFromCut
open Formalism.MainNotions.TruncatedSeriesCountingIdentities.Br Formalism.NG Formalism.NG.QuotientPowerLengths IsDiscreteValuationRing
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type} [Fintype X]
  {M : Type} [AddCommGroup M] [Module O M] [Module.Finite O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M)
namespace GlobalTheory.EtaFromCut
theorem _root_.solution (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y) (S : Finset X)
    (E : Set (Module.End O M)) (a : X → O)
    (hc : ∀ α ∈ E, ∀ f : T, α * act f = act f * α)
    (h1 : ∀ x ∈ S, ∃ α ∈ E, ∀ u ∈ Vx T (actK T act).toRingHom x,
      α.baseChange (FractionRing O) u = a x • u)
    (h0 : ∀ α ∈ E, ∀ x, x ∉ S → ∀ u ∈ Vx T (actK T act).toRingHom x,
      α.baseChange (FractionRing O) u = 0) :
    Module.length O (CongMod T (actK T act).toRingHom (latIn O M) (S : Set X)) ≤
      ∑ x ∈ S, (finrank (FractionRing O) (Vx T (actK T act).toRingHom x) : ℕ∞) * addVal O (a x) := by
  have hspan := eigSpan T act hsep
  have hcK : ∀ α ∈ E, ∀ f : T, α.baseChange (FractionRing O) * (actK T act).toRingHom f =
      (actK T act).toRingHom f * α.baseChange (FractionRing O) := by
    intro α hα f
    show α.baseChange (FractionRing O) * (act f).baseChange (FractionRing O) =
      (act f).baseChange (FractionRing O) * α.baseChange (FractionRing O)
    rw [← LinearMap.baseChange_mul, hc α hα f, LinearMap.baseChange_mul]
  refine congMod_le hspan (latIn O M) fg_latIn S ((fun α => α.baseChange (FractionRing O)) '' E)
    (fun x => addVal O (a x)) ?_ ?_ ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩ f
    exact hcK α hα f
  · rintro _ ⟨α, hα, rfl⟩ v hv
    exact baseChange_latIn α v hv
  · rintro _ ⟨α, hα, rfl⟩ v _
    have hle : (⨆ x, Vx T (actK T act).toRingHom x) ≤
        (Formalism.NG.VS T (actK T act).toRingHom (S : Set X)).comap (α.baseChange (FractionRing O)) := by
      refine iSup_le fun x u hu => ?_
      rw [Submodule.mem_comap]
      by_cases hx : x ∈ S
      · refine le_iSup₂ (f := fun y (_ : y ∈ (S : Set X)) => Vx T (actK T act).toRingHom y) x hx ?_
        refine mem_Vx.mpr fun f => ?_
        rw [← Module.End.mul_apply, ← hcK α hα f, Module.End.mul_apply, mem_Vx.mp hu f,
          LinearMap.map_smul_of_tower]
      · rw [h0 α hα x hx u hu]
        exact zero_mem _
    rw [hspan] at hle
    exact hle (Submodule.mem_top (x := v))
  · intro x hx
    obtain ⟨α, hα, h⟩ := h1 x hx
    exact ⟨_, ⟨α, hα, rfl⟩, a x, h, le_rfl⟩
end GlobalTheory.EtaFromCut
