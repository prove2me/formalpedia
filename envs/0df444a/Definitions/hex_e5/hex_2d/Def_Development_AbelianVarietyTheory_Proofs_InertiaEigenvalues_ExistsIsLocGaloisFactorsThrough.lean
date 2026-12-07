-- Prove2me | Definitions.hex_e5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLocGaloisFactorsThrough
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLocGaloisFactorsThrough
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:07.191271+00:00
-- url     : https://prove2.me/theorems/e52dc9da-686f-51d4-be94-31d675be591b
-- title:
--   Exists Is Loc Galois Factors Through
-- statement:
--   Definitions and structural lemmas for Exists Is Loc Galois Factors Through, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLocGaloisFactorsThrough.lean

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ae.hex_96.Thm_GlobalTheory_LocLanglands_EpsUnique_index_eq_finrank
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.WeilRestrict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.DelEps
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
section Defs
variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
  {h : IsPlaceOver A v}
def LocExt.fixSub (M : LocExt h) : Subgroup (Weil h) where
  carrier := {σ | ∀ z : M.L, (σ : G K Ω) (algebraMap M.L Ω z) = algebraMap M.L Ω z}
  one_mem' := fun _ => rfl
  mul_mem' := fun {σ τ} hσ hτ z => by
    show (σ : G K Ω) ((τ : G K Ω) _) = _
    rw [hτ z, hσ z]
  inv_mem' := fun {σ} hσ z => by
    show (σ : G K Ω).symm _ = _
    rw [AlgEquiv.symm_apply_eq, hσ z]
theorem LocExt.mem_fixSub (M : LocExt h) (σ : Weil h) :
    σ ∈ M.fixSub ↔ ∀ z : M.L, (σ : G K Ω) (algebraMap M.L Ω z) = algebraMap M.L Ω z := Iff.rfl
theorem LocExt.index_fixSub (M : LocExt h) : M.fixSub.index = Module.finrank K M.L :=
  EpsUnique.index_eq_finrank K M.L Ω A v h M.loc _ M.mem_fixSub
instance LocExt.finiteIndex_fixSub (M : LocExt h) : M.fixSub.FiniteIndex :=
  ⟨by rw [M.index_fixSub]; exact Module.finrank_pos.ne'⟩
def LocExt.IsLocGalois (M : LocExt h) : Prop := M.fixSub.Normal
variable {ψ : AddChar (v.adicCompletion K) Circle}
def BTerm.FactorsThrough (t : BTerm h ψ) (M : LocExt h) : Prop :=
  M.fixSub ≤ t.E.fixSub ∧ ∀ σ : Weil t.E.h', resWeil h t.E.h' σ ∈ M.fixSub → t.χ (t.a σ) = 1
end Defs
def WeilDeligneFactorsFiniteGalois (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] (A : ValuationSubring Ω) (K : Type) [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
    (v : HeightOneSpectrum (𝓞 K)) (h : IsPlaceOver A v) (ψ : AddChar (v.adicCompletion K) Circle), Continuous ψ → ψ ≠ 1 →
    ∀ M : LocExt h, M.IsLocGalois → Module.finrank K M.L ≤ n →
    ∀ l : List (BTerm h ψ), (∀ t ∈ l, t.FactorsThrough M) →
      (∀ σ : Weil h, (l.map fun t => (t.n : ℂ) * (trW t.indChi σ - trW t.indOne σ)).sum = 0) → val l = 1
end GlobalTheory.DelEps
end


