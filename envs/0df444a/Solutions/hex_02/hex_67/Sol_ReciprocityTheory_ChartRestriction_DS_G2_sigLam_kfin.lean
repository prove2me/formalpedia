-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.sigLam_kfin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:43:06.710155+00:00
-- url     : https://prove2.me/submissions/b11814c5-d388-48d9-811f-5e35949f6fea

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_eb.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamEquivData
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_8e.hex_49.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamKTypeBounds
import Definitions.hex_a5.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_InfChar
import Definitions.hex_2f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_SigLamEquivData
import Definitions.hex_e0.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_PropsKfin
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Theorems.hex_4c.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_G2_data_kfin_le
import Theorems.hex_98.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_G2_subtype_sigLam
import Theorems.hex_34.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_data_kfin_le
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_kStable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_32.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_kStableOn_map_iff
import Theorems.hex_94.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_map_subtype_le_closGen
import Theorems.hex_77.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_mir_Kset_eq
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_b1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_subtype_sigLam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) (S : Submodule ℂ (Hlam ε Ψ v₀)) (hSf : FiniteDimensional ℂ S)
    (hSK : Formalism.MainNotions.S.IsKStableOn ε (sigLam ε Ψ v₀) S) : S ≤ kfinLam ε Ψ v₀ := by
  have hinj : Function.Injective (Hlam ε Ψ v₀).subtype := Subtype.val_injective
  have hint := subtype_sigLam hgap hP hv₀
  have := hSf
  have hf : FiniteDimensional ℂ (S.map (Hlam ε Ψ v₀).subtype) :=
    (Submodule.equivMapOfInjective _ hinj S).finiteDimensional
  have hK : ∀ k ∈ Kset ε, ∀ x ∈ S.map (Hlam ε Ψ v₀).subtype, rreg ε k x ∈ S.map (Hlam ε Ψ v₀).subtype := by
    intro k hk x hx
    rw [← mir_Kset_eq] at hk
    exact (kStableOn_map_iff _ hinj hint S).1 hSK k hk x hx
  have h := data_kfin_le hgap (rreg_isURepOn ε) (isDerivedOn_smE (rreg_isURepOn ε))
    (datumV_isKIrrHW hP hv₀) (datumV_casimir hP v₀) (datumV_kStable hP v₀) _ (map_subtype_le_closGen S) hf hK
  intro x hx
  exact h ⟨x, hx, rfl⟩
end ReciprocityTheory.ChartRestriction.DS.G2
