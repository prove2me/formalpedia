-- Prove2me | solution 1 for GlobalTheory.GrowthOfInvariants.exists_basis_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:48:31.066707+00:00
-- url     : https://prove2.me/submissions/36c89ff8-cb38-4d8b-bc20-dd7c8247d61f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsTail
import Definitions.hex_c3.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetFixedMemInvariants
import Definitions.hex_c6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_fb.hex_b2.Thm_GlobalTheory_GrowthOfInvariants_exists_smul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.GrowthOfInvariants
open Pointwise
namespace GlobalTheory.GrowthOfInvariants
theorem _root_.solution {O LL V : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Field LL] [Algebra O LL] [IsFractionRing O LL] [AddCommGroup V] [Module LL V] [Module O V]
    [IsScalarTower O LL V] (T : Submodule O V) [Module.Free O T] [Module.Finite O T]
    (hspan : Submodule.span LL (T : Set V) = ⊤) (W : Submodule LL V) :
    Nonempty (Basis (Fin (finrank LL W)) O ↥((W.restrictScalars O).comap T.subtype)) := by
  set T₀ := (W.restrictScalars O).comap T.subtype
  obtain ⟨n, b0⟩ := Submodule.basisOfPid (Module.Free.chooseBasis O T) T₀
  let ι : T₀ →ₗ[O] V := T.subtype ∘ₗ T₀.subtype
  have hι : Function.Injective ι := T.injective_subtype.comp T₀.injective_subtype
  let v : Fin n → V := fun i => ι (b0 i)
  have hvW : ∀ i, v i ∈ W := fun i => (b0 i).2
  have hliO : LinearIndependent O v := b0.linearIndependent.map' ι (LinearMap.ker_eq_bot.2 hι)
  have hli : LinearIndependent LL v := (LinearIndependent.iff_fractionRing O LL).1 hliO
  have hspanW : Submodule.span LL (Set.range v) = W := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hvW i
    · intro x hx
      obtain ⟨d, hd, hdx⟩ := exists_smul_mem T hspan x
      have hdxW : d • x ∈ W := by rw [← algebraMap_smul LL]; exact W.smul_mem _ hx
      let t0 : T₀ := ⟨⟨d • x, hdx⟩, hdxW⟩
      have hmem : d • x ∈ Submodule.span O (Set.range v) := by
        have ht : ι t0 = d • x := rfl
        rw [← ht, ← b0.sum_repr t0, map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hmemLL : d • x ∈ Submodule.span LL (Set.range v) :=
        Submodule.span_le_restrictScalars O LL _ hmem
      have hd' : algebraMap O LL d ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hd)
      have hx' : x = (algebraMap O LL d)⁻¹ • (d • x) := by
        rw [← algebraMap_smul LL d x, smul_smul, inv_mul_cancel₀ hd', one_smul]
      rw [hx']; exact Submodule.smul_mem _ _ hmemLL
  have hrank : finrank LL W = n := by
    rw [← hspanW, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨b0.reindex (finCongr hrank.symm)⟩
end GlobalTheory.GrowthOfInvariants
