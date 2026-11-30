-- Prove2me | Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T14:26:46.571143+00:00
-- url     : https://prove2.me/theorems/5f3a33c9-29d7-5e1f-931a-23a19a6ccf8e
-- title:
--   Smooth
-- statement:
--   Definitions and structural lemmas for Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/Smooth.lean

import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_d3.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_kStable
import Theorems.hex_af.hex_1d.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_EcL_apply
import Theorems.hex_18.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_EcL_glRep
import Theorems.hex_a7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_EcL_inG
import Theorems.hex_32.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_EcL
import Theorems.hex_f8.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_dS
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Exists
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem exists_smoothDerived (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    ∃ (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D),
      (∀ v : H, v ∈ D ↔ IsSmoothVecU ε σ v) ∧
      (IsURepOn (UJset ε) σ →
        (∀ (v : D) (a b : Fin n), ((E a b v : D) : H) =
          dS σ (S7.cpart1 ε (Matrix.single a b 1)) v +
            Complex.I • dS σ (S7.cpart2 ε (Matrix.single a b 1)) v) ∧
        IsDerivedOn ε σ D E) := by
  classical
  by_cases hσ : IsURepOn (UJset ε) σ
  · refine ⟨SmDerA.smSub ε σ, fun a b => SmDerA.EcL hσ (Matrix.single a b 1), fun v => Iff.rfl,
      fun _ => ⟨?_, ?_⟩⟩
    · intro v a b
      show ((SmDerA.EcL hσ (Matrix.single a b 1) v : SmDerA.smSub ε σ) : H) = _
      rw [SmDerA.EcL_apply, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
        Submodule.coe_smul, SmDerA.Tm_apply hσ (SmDerA.inG_cpart1 ε _),
        SmDerA.Tm_apply hσ (SmDerA.inG_cpart2 ε _)]
    · refine ⟨SmDerA.EcL_glRep hσ, fun k hk v hv => IsSmoothVecU.kStable hσ hk hv, fun X hX v => ?_⟩
      rw [SmDerA.actM_EcL hσ X, SmDerA.EcL_inG hσ hX, SmDerA.Tm_apply hσ hX]
      exact hasDerivAt_dS hσ hX v.2
  · exact ⟨SmDerA.smSub ε σ, fun _ _ => 0, fun v => Iff.rfl, fun h => absurd h hσ⟩
def smD (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Submodule ℂ H :=
  (exists_smoothDerived ε σ).choose
def smE (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) :
    Fin n → Fin n → Module.End ℂ (smD ε σ) :=
  (exists_smoothDerived ε σ).choose_spec.choose
end Exists
section Derived
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
end Derived
end ReciprocityTheory.ChartRestriction.DS


