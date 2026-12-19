-- Prove2me | Definitions.hex_e1.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ClozelConjCOfSteps
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ClozelConjCOfSteps
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:39:21.643395+00:00
-- url     : https://prove2.me/theorems/e1a2c6d0-6626-51db-9476-198d39db7e19
-- title:
--   Clozel Conj COf Steps
-- statement:
--   Definitions and structural lemmas for Clozel Conj COf Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ConjugateRepresentations/CobordismLinearRelations/ClozelConjCOfSteps.lean

import Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
import Definitions.hex_69.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HasCapOneFn
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_neg
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_95.Thm_GroundTheory_Automorphic_Sobolev_OpBound_neg
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_5a.hex_9d.Thm_UpperTheory_V_Af_Sep_comp
import Theorems.hex_15.hex_f9.Thm_UpperTheory_V_Af_Sep_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.LFun
open UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor
open scoped TensorProduct
namespace UpperTheory.V.Cj
section Defs
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def transRep (Ξ : AlgRep E a) (q : ℕ) : Representation ℂ (GL (Fin a) (Af E)) (Co Ξ q) where
  toFun x :=
    { toFun := trans x
      map_add' := fun α β => AlternatingMap.ext fun X => map_add ((act (.fin x)).rTensor (Fin Ξ.d → ℂ)) (α X) (β X)
      map_smul' := fun c α => AlternatingMap.ext fun X => map_smul ((act (.fin x)).rTensor (Fin Ξ.d → ℂ)) c (α X) }
  map_one' := LinearMap.ext fun α => AlternatingMap.ext fun X => by
    change (finRep E a 1).rTensor (Fin Ξ.d → ℂ) (α X) = α X
    rw [map_one, Module.End.one_eq_id, LinearMap.rTensor_id]; rfl
  map_mul' x y := LinearMap.ext fun α => AlternatingMap.ext fun X => by
    change (finRep E a (x * y)).rTensor (Fin Ξ.d → ℂ) (α X) =
      (finRep E a x).rTensor (Fin Ξ.d → ℂ) ((finRep E a y).rTensor (Fin Ξ.d → ℂ) (α X))
    rw [map_mul, LinearMap.rTensor_mul]; rfl
def Rel (σ : ℂ ≃+* ℂ) {Ξ Ξ' : AlgRep E a} (h : Ξ.d = Ξ'.d) {q : ℕ} (α : Co Ξ q) (β : Co Ξ' q) : Prop :=
  ∃ U : Subgroup (GL (Fin a) (Af E)), IsOpen (U : Set (GL (Fin a) (Af E))) ∧ IsCompact (U : Set (GL (Fin a) (Af E))) ∧
    RelAt U σ h α β
def IsPiHarm (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ) {n : ℕ} (e : Fin n → Herm E a) {q : ℕ} (ω : Co Ξ q) : Prop :=
  Lev Ξ ω ∧ dCo (smLie Ξ) ω = 0 ∧ Coclosed (smAdj Ξ r) e ω ∧ ∀ X, ω X ∈ tens Ξ.d π.V
variable (E a) in

def ConjAt : Prop :=
  ∀ (π : CuspSub E a), (CG.mk π).IsRegAlg → ∀ σ : ℂ ≃+* ℂ,
    ∃ (π' : CuspSub E a) (τ τ' : SmIrr (GL (Fin a) (Af E))), IsFinComp π τ ∧ IsFinComp π' τ' ∧ IsConjBy σ τ τ' ∧
      ∀ (φ : E →+* ℂ) (m : Multiset ℂ), π.HasInfChar φ m → π'.HasInfChar (σ.toRingHom.comp φ) m
end Defs
def LevSub : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Ξ : AlgRep E a) (q : ℕ),
    (∀ (U : Subgroup (GL (Fin a) (Af E))) (s : ℂ) (α β : Co Ξ q), IsLev U Ξ α → IsLev U Ξ β → IsLev U Ξ (s • α + β)) ∧
    (∀ U U' : Subgroup (GL (Fin a) (Af E)), U' ≤ U → ∀ α : Co Ξ q, (IsLev U Ξ α → IsLev U' Ξ α) ∧
      (IsRelExact U Ξ α → IsRelExact U' Ξ α)) ∧
    ∃ L : Submodule ℂ (Co Ξ q), (∀ ω, ω ∈ L ↔ Lev Ξ ω) ∧ ∀ x, ∀ ω ∈ L, trans x ω ∈ L
def CobLin : Prop :=
  ∀ (Γ M : Type) [Group Γ] [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ Γ M) (q : ℕ) (s : ℂ) (c c' : List Γ → M),
    HCob ρ q c → HCob ρ q c' → HCob ρ q (s • c + c')
def SigCob : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E))) (σ : ℂ ≃+* ℂ)
    (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d), ConjMat σ h → ∀ (q : ℕ) c,
      HCob (levelRep ⊤ U (ratC Ξ')) q (sigC σ h c) ↔ HCob (levelRep ⊤ U (ratC Ξ)) q c
def RelPull : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U U' : Subgroup (GL (Fin a) (Af E)))
    (x : GL (Fin a) (Af E)), (∀ u ∈ U', x⁻¹ * u * x ∈ U) → ∀ (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d) (q : ℕ)
    (α : Co Ξ q) (β : Co Ξ' q), RelAt U σ h α β → RelAt U' σ h (trans x α) (trans x β)
def RelLin : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (U : Subgroup (GL (Fin a) (Af E)))
    (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d) (q : ℕ) (s : ℂ) (α α' : Co Ξ q) (β β' : Co Ξ' q),
    RelAt U σ h α β → RelAt U σ h α' β' → RelAt U σ h (s • α + α') (σ s • β + β')
def RelKer : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (U : Subgroup (GL (Fin a) (Af E))),
    IsCompact (U : Set (GL (Fin a) (Af E))) → ∀ (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d), ConjMat σ h →
    ∀ (q : ℕ) (α : Co Ξ q) (β : Co Ξ' q), (RelAt U σ h α β → (IsRelExact U Ξ α ↔ IsRelExact U Ξ' β)) ∧
      (IsLev U Ξ α → IsLev U Ξ' β → dCo (smLie Ξ) α = 0 → dCo (smLie Ξ') β = 0 → IsRelExact U Ξ α → IsRelExact U Ξ' β →
        RelAt U σ h α β)
def RelFacts : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a →
    ∀ (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d), ConjMat σ h → ∀ q : ℕ,
    (∀ (s : ℂ) (α α' : Co Ξ q) (β β' : Co Ξ' q), Rel σ h α β → Rel σ h α' β' → Rel σ h (s • α + α') (σ s • β + β')) ∧
    (∀ x (α : Co Ξ q) (β : Co Ξ' q), Rel σ h α β → Rel σ h (trans x α) (trans x β)) ∧
    (∀ (α : Co Ξ q) (β : Co Ξ' q), Rel σ h α β → (Exact Ξ α ↔ Exact Ξ' β)) ∧
    ∀ (α : Co Ξ q) (β : Co Ξ' q), Lev Ξ α → Lev Ξ' β → dCo (smLie Ξ) α = 0 → dCo (smLie Ξ') β = 0 → Exact Ξ α → Exact Ξ' β →
      Rel σ h α β
def RelOnto : Prop :=
  PartA → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a →
    ∀ (σ : ℂ ≃+* ℂ) (Ξ Ξ' : AlgRep E a) (h : Ξ.d = Ξ'.d), ConjMat σ h → ∀ (q : ℕ) (M : Submodule ℂ (Co Ξ' q)),
    (∀ β ∈ M, Lev Ξ' β ∧ dCo (smLie Ξ') β = 0) →
    (∀ β : Co Ξ' q, Lev Ξ' β → dCo (smLie Ξ') β = 0 → CSupp β → ∃ β' ∈ M, Exact Ξ' (β - β')) →
    ∀ ω : Co Ξ q, Lev Ξ ω → dCo (smLie Ξ) ω = 0 → RapidD ω → ∃ β ∈ M, Rel σ h ω β
def HarmSub : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ) (n : ℕ)
    (e : Fin n → Herm E a) (q : ℕ), ∃ P : Submodule ℂ (Co Ξ q), (∀ ω, ω ∈ P ↔ IsPiHarm π Ξ r e ω) ∧ ∀ x, ∀ ω ∈ P, trans x ω ∈ P
def HarmNe : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ)
    (n : ℕ) (e : Fin n → Herm E a), IsFrame e → HasOne Ξ r → IsCohFor π Ξ →
    ∃ (q : ℕ) (ω : Co Ξ q), ω ≠ 0 ∧ IsPiHarm π Ξ r e ω
def HarmInj : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CuspSub E a) (Ξ : AlgRep E a) (r : ℝ)
    (n : ℕ) (e : Fin n → Herm E a), IsFrame e → HasOne Ξ r → ∀ (q : ℕ) (ω : Co Ξ q), IsPiHarm π Ξ r e ω → Exact Ξ ω → ω = 0
def IrrAbs : Prop :=
  ∀ (G S V W ι : Type) [Group G] [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Finite ι] [Nontrivial W] (ρS : Representation ℂ G S) (ρV : Representation ℂ G V) (ρW : Representation ℂ G W),
    ρS.IsIrreducible → ⨆ f : {f : S →ₗ[ℂ] V // ∀ g v, f (ρS g v) = ρV g (f v)}, LinearMap.range f.1 = ⊤ →
    ∀ p : ι → W →ₗ[ℂ] V, (∀ i g w, p i (ρW g w) = ρV g (p i w)) → (∀ w, (∀ i, p i w = 0) → w = 0) →
      ∃ Φ : S →ₗ[ℂ] W, Function.Injective Φ ∧ ∀ g v, Φ (ρS g v) = ρW g (Φ v)
def IrrCo : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a) (τ : SmIrr (GL (Fin a) (Af E))),
    IsFinComp π τ → ∀ (Ξ : AlgRep E a) (q : ℕ) (P : Submodule ℂ (Co Ξ q)), P ≠ ⊥ → (∀ x, ∀ ω ∈ P, trans x ω ∈ P) →
    (∀ ω ∈ P, ∀ X, ω X ∈ tens Ξ.d π.V) →
      ∃ Φ : τ.V →ₗ[ℂ] Co Ξ q, Function.Injective Φ ∧ (∀ v, Φ v ∈ P) ∧ ∀ g v, Φ (τ.ρ g v) = trans g (Φ v)
def ConjEx : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (σ : ℂ ≃+* ℂ) (τ : SmIrr (GL (Fin a) (Af E))), ∃ τ', IsConjBy σ τ τ'
def Graph : Prop :=
  ∀ (G V V' W : Type) [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (ρ' : Representation ℂ G V') (ρW : Representation ℂ G W) (σ : ℂ ≃+* ℂ) (T : V ≃+ V'),
    (∀ (c : ℂ) v, T (c • v) = σ c • T v) → (∀ g v, T (ρ g v) = ρ' g (T v)) →
    ∀ (M : Submodule ℂ W), (∀ g, ∀ w ∈ M, ρW g w ∈ M) → ∀ R : V → W → Prop,
      (∀ (s : ℂ) v v' w w', R v w → R v' w' → R (s • v + v') (σ s • w + w')) → (∀ g v w, R v w → R (ρ g v) (ρW g w)) →
      (∀ v, ∃ w ∈ M, R v w) → (∀ v, ∀ w ∈ M, R v w → (v = 0 ↔ w = 0)) →
      ∃ J : V' →ₗ[ℂ] W, Function.Injective J ∧ (∀ v, J v ∈ M) ∧ ∀ g v, J (ρ' g v) = ρW g (J v)
def Embed : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a → ∀ (π : CuspSub E a) (σ : ℂ ≃+* ℂ)
    (Ξ Ξ' : AlgRep E a), R.IsConjRep σ Ξ Ξ' → IsCohFor π Ξ → ∀ m : (E →+* ℂ) → Multiset ℂ,
    (∀ t, AlgInfChar Ξ' t ((m t).map Neg.neg)) → ∀ τ τ' : SmIrr (GL (Fin a) (Af E)), IsFinComp π τ → IsConjBy σ τ τ' →
      ∃ j : τ'.V →ₗ[ℂ] Sm E a, j ≠ 0 ∧ (∀ g v, j (τ'.ρ g v) = finRep E a g (j v)) ∧ (∀ v, IsAutForm (j v)) ∧
        ∀ v, S.HasCap (j v) m
def TwReg : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a n : ℕ) (π : CG E n) (μ m : (E →+* ℂ) → Multiset ℂ),
    (∀ t, π.HasInfChar t (μ t)) → (∀ t, μ t ≤ m t) → (∀ t, R.IsRegInt a (m t)) →
    ∀ ν : HChar E, ν.IsAbsPow (((n : ℝ) - a) / 2) → (π.twist ν).IsRegAlg
def SatConj : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ), ConjAt E n → ∀ π : CG E n, π.IsRegAlg → ∀ σ : ℂ ≃+* ℂ,
    ∃ π' : CG E n, ∀ w B, π.HasSat w B → ∃ B', π'.HasSat w B' ∧
      algSat n (Formalism.ConjugateSelfDual.normV w) B' = (algSat n (Formalism.ConjugateSelfDual.normV w) B).map σ
def BlockConj : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a n : ℕ), ConjAt E n →
    ∀ (π : CG E n) (μ m : (E →+* ℂ) → Multiset ℂ),
    (∀ t, π.HasInfChar t (μ t)) → (∀ t, μ t ≤ m t) → (∀ t, R.IsRegInt a (m t)) → ∀ σ : ℂ ≃+* ℂ,
    ∃ π' : CG E n, ∀ w B, π.HasSat w B → ∃ B', π'.HasSat w B' ∧
      algSat a (Formalism.ConjugateSelfDual.normV w) B' = (algSat a (Formalism.ConjugateSelfDual.normV w) B).map σ
def NoEis : Prop :=
  GlobalTheory.Published.JacquetShalikaRigidity → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a →
    (∀ b, 1 ≤ b → b < a → ConjAt E b) → ∀ (π : CuspSub E a) (σ : ℂ ≃+* ℂ) (τ τ' : SmIrr (GL (Fin a) (Af E))),
    IsFinComp π τ → IsConjBy σ τ τ' → ∀ m : (E →+* ℂ) → Multiset ℂ, (∀ t, R.IsRegInt a (m t)) →
    ∀ (ι : Type) [Fintype ι] (n : ι → ℕ) (P : ∀ i, CG E (n i)) (μ : ι → (E →+* ℂ) → Multiset ℂ),
      2 ≤ Fintype.card ι → (∀ i, 1 ≤ n i) → (∀ i, n i < a) → (∀ i t, (P i).HasInfChar t (μ i t)) → (∀ t, ∑ i, μ i t = m t) →
      ¬ ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ B : ι → Multiset ℂˣ,
        (∀ i, (P i).HasSat w (B i)) ∧ HasSatGL w (S.locOf τ'.ρ w) (∑ i, B i)
end UpperTheory.V.Cj


