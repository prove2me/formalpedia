-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation.disj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:56:36.837866+00:00
-- url     : https://prove2.me/submissions/fd5f3815-1512-4a51-a353-5f105abcc6c2

import Definitions.hex_57.hex_79.Def_Formalism_TruncatedSeriesCounting_LemmaDetPoly
import Definitions.hex_8d.hex_c8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthQuotSmulRangeFree
import Definitions.hex_a1.hex_31.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_PropEta
import Theorems.hex_2e.hex_84.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_EtaCongruenceSeparation_exists_sep
import Theorems.hex_6e.hex_96.Thm_Formalism_NG_QuotientPowerLengths_mem_Vx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG Formalism.NG.QuotientPowerLengths Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Module IsDiscreteValuationRing
noncomputable section
universe u v w
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type*} [Finite X]
  {T : Subalgebra O (X → O)} {V : Type*} [AddCommGroup V] [Module (FractionRing O) V]
  [Module O V] [IsScalarTower O (FractionRing O) V] [FiniteDimensional (FractionRing O) V]
  {act : T →+* Module.End (FractionRing O) V}
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
theorem _root_.solution (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, f x ≠ f y) (S : Set X) :
    Disjoint (VS T act S) (VS T act Sᶜ) := by
  obtain ⟨u, hu, hu0, hu1⟩ := exists_sep hs S
  let g : Module.End (FractionRing O) V := act ⟨u, hu⟩
  have hV : ∀ x, Vx T act x ≤ Module.End.eigenspace g (algebraMap O (FractionRing O) (u x)) := by
    intro x v hv
    rw [Module.End.mem_eigenspace_iff]
    rw [mem_Vx.mp hv ⟨u, hu⟩, algebraMap_smul]
  have h1 : VS T act S ≤ Module.End.eigenspace g 0 := by
    refine iSup₂_le fun x hx => ?_
    have := hV x
    rwa [hu0 x hx, map_zero] at this
  have h2 : VS T act Sᶜ ≤ ⨆ μ ∈ ({0}ᶜ : Set (FractionRing O)), Module.End.eigenspace g μ := by
    refine iSup₂_le fun x hx => (hV x).trans ?_
    refine le_iSup₂ (f := fun μ (_ : μ ∈ ({0}ᶜ : Set (FractionRing O))) => Module.End.eigenspace g μ)
      _ ?_
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).mpr (hu1 x hx)
  exact ((Module.End.eigenspaces_iSupIndep g).disjoint_biSup (by simp)).mono h1 h2
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
