-- Prove2me | Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:36:12.541572+00:00
-- url     : https://prove2.me/theorems/712adb32-73de-5f31-b4b1-c4a2ac03c117
-- title:
--   Part HOf Ss
-- statement:
--   Definitions and structural lemmas for Part HOf Ss, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/PartHOfSs.lean

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg
import Theorems.hex_0f.hex_95.Thm_GroundTheory_Automorphic_Sobolev_OpBound_neg
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor
open scoped TensorProduct
namespace UpperTheory.V.Cj
section Defs
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def ConjMat (σ : ℂ ≃+* ℂ) {Ξ Ξ' : AlgRep E a} (h : Ξ.d = Ξ'.d) : Prop :=
  ∀ γ i j, ratC Ξ' γ (Fin.cast h i) (Fin.cast h j) = σ (ratC Ξ γ i j)
def sigC {L S : Type} {d d' : ℕ} (σ : ℂ ≃+* ℂ) (h : d = d') (c : L → S → Fin d → ℂ) : L → S → Fin d' → ℂ :=
  fun z y i => σ (c z y (Fin.cast h.symm i))
def RelAt (U : Subgroup (GL (Fin a) (Af E))) (σ : ℂ ≃+* ℂ) {Ξ Ξ' : AlgRep E a} (h : Ξ.d = Ξ'.d) {q : ℕ}
    (α : Co Ξ q) (β : Co Ξ' q) : Prop :=
  IsLev U Ξ α ∧ IsLev U Ξ' β ∧ ∃ c c', IsPer U Ξ α c ∧ IsPer U Ξ' β c' ∧ HCob (levelRep ⊤ U (ratC Ξ')) q (c' - sigC σ h c)
def Lev (Ξ : AlgRep E a) {q : ℕ} (ω : Co Ξ q) : Prop :=
  ∃ U : Subgroup (GL (Fin a) (Af E)), IsOpen (U : Set (GL (Fin a) (Af E))) ∧ IsCompact (U : Set (GL (Fin a) (Af E))) ∧ IsLev U Ξ ω
def Exact (Ξ : AlgRep E a) {q : ℕ} (ω : Co Ξ q) : Prop :=
  ∃ U : Subgroup (GL (Fin a) (Af E)), IsOpen (U : Set (GL (Fin a) (Af E))) ∧ IsCompact (U : Set (GL (Fin a) (Af E))) ∧
    IsRelExact U Ξ ω
def HasChar (m : (E →+* ℂ) → Multiset ℂ) (φ : Sm E a) : Prop :=
  ∀ (t : E →+* ℂ) (u : ℂ), cap t u φ = ((m t).map (u + ·)).prod • φ
end Defs
def PartA : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (U : Subgroup (GL (Fin a) (Af E))),
    IsOpen (U : Set (GL (Fin a) (Af E))) → IsCompact (U : Set (GL (Fin a) (Af E))) →
    ∀ (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d), ConjMat σ h → ∀ (q : ℕ) (α : Co Ξ q),
      IsLev U Ξ α → dCo (smLie Ξ) α = 0 → CSupp α →
      ∃ U' ≤ U, IsOpen (U' : Set (GL (Fin a) (Af E))) ∧ IsCompact (U' : Set (GL (Fin a) (Af E))) ∧
        ∃ β : Co Ξ' q, dCo (smLie Ξ') β = 0 ∧ CSupp β ∧ RelAt U' σ h α β
def PartH : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (Ξ : AlgRep E a) (m : (E →+* ℂ) → Multiset ℂ),
    (∀ t, AlgInfChar Ξ t ((m t).map Neg.neg)) → ∀ q : ℕ, ∃ M : Submodule ℂ (Co Ξ q),
      (∀ x, ∀ ω ∈ M, trans x ω ∈ M) ∧ (∀ ω ∈ M, Lev Ξ ω ∧ dCo (smLie Ξ) ω = 0) ∧
      (∀ ω ∈ M, ∀ X i, IsAutForm (cmp i (ω X)) ∧ HasChar m (cmp i (ω X))) ∧
      (∀ ω ∈ M, Exact Ξ ω → ω = 0) ∧
      ∀ α : Co Ξ q, Lev Ξ α → dCo (smLie Ξ) α = 0 → CSupp α → ∃ ω ∈ M, Exact Ξ (α - ω)
def PartHss : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (Ξ : AlgRep E a) (m : (E →+* ℂ) → Multiset ℂ),
    (∀ t, AlgInfChar Ξ t ((m t).map Neg.neg)) → ∀ q : ℕ, ∃ M : Submodule ℂ (Co Ξ q),
      (∀ x, ∀ ω ∈ M, trans x ω ∈ M) ∧ (∀ ω ∈ M, Lev Ξ ω ∧ dCo (smLie Ξ) ω = 0) ∧
      (∀ ω ∈ M, ∀ X i, IsAutForm (cmp i (ω X)) ∧ HasChar m (cmp i (ω X))) ∧
      (∀ N ≤ M, (∀ x, ∀ ω ∈ N, trans x ω ∈ N) → ∃ N' ≤ M, (∀ x, ∀ ω ∈ N', trans x ω ∈ N') ∧ N ⊓ N' = ⊥ ∧ N ⊔ N' = M) ∧
      ∀ α : Co Ξ q, Lev Ξ α → dCo (smLie Ξ) α = 0 → CSupp α → ∃ ω ∈ M, Exact Ξ (α - ω)
def ExactSub : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (q : ℕ),
    ∃ B : Submodule ℂ (Co Ξ q), (∀ ω, ω ∈ B ↔ Exact Ξ ω) ∧ ∀ x, ∀ ω ∈ B, trans x ω ∈ B
end UpperTheory.V.Cj


