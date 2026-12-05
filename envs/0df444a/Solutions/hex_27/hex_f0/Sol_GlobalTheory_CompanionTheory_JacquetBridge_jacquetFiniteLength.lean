-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacquetBridge.jacquetFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:05:30.865224+00:00
-- url     : https://prove2.me/submissions/551e6c72-37c6-4832-9a15-3915958e04b4

import Mathlib
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_82.hex_53.Def_GroundTheory_AutomorphicForms_FiniteLengthCuspidal
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_7e.hex_3a.Def_GroundTheory_AutomorphicForms_FiniteLengthLevi
import Definitions.hex_8f.hex_72.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviBlock
import Definitions.hex_74.hex_6b.Def_GroundTheory_AutomorphicForms_FiniteLengthLeviJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_da.hex_74.Thm_GlobalTheory_CompanionTheory_JacquetBridge_hasFiniteLength_jacU_of_labelling
import Theorems.hex_0a.hex_96.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_jacU_reindex
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_twist_iff
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_SmGL_hasFiniteLength_comp_iff
import Theorems.hex_75.hex_98.Thm_GroundTheory_Automorphic_IsSubquotient_exists_piece
import Theorems.hex_75.hex_cd.Thm_GroundTheory_Automorphic_IsSubquotient_leviJacquetRep
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_e1.hex_db.Thm_GroundTheory_Automorphic_IsSubquotient_subsingleton
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_76.hex_32.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_commute
import Theorems.hex_75.hex_79.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_cellLeviSub
import Theorems.hex_35.hex_fc.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mem_unipotentRadical
import Theorems.hex_94.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockEmb_mul_blockRest
import Theorems.hex_08.hex_da.Thm_GroundTheory_Automorphic_Parabolic_eq_iff_eq_of_lt_iff
import Theorems.hex_7a.hex_a2.Thm_GroundTheory_Automorphic_Parabolic_exists_compactOpen_leviUnipotent
import Theorems.hex_9d.hex_dd.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_leviParabolicInd
import Theorems.hex_97.hex_87.Thm_GroundTheory_Automorphic_Parabolic_exists_embedding_parabolicInd
import Theorems.hex_66.hex_26.Thm_GroundTheory_Automorphic_Parabolic_exists_indRep_blockEmb_center
import Theorems.hex_fa.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_geometricLemma
import Theorems.hex_d2.hex_99.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_jacquetRep_of_factors
import Theorems.hex_e4.hex_8d.Thm_GroundTheory_Automorphic_Parabolic_hasFiniteLength_jacquetRep_parabolicInd
import Theorems.hex_9f.hex_5d.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_jacquetRep
import Theorems.hex_48.hex_be.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_parabolicInd
import Theorems.hex_71.hex_b5.Thm_GroundTheory_Automorphic_Parabolic_jacquetMap_injective
import Theorems.hex_cd.hex_50.Thm_GroundTheory_Automorphic_Parabolic_leviEquivPi_blockRest_self
import Theorems.hex_21.hex_45.Thm_GroundTheory_Automorphic_Parabolic_normInducing_eq_one_of_mem_unipotentRadical
import Theorems.hex_f3.hex_17.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_blockEmb
import Theorems.hex_91.hex_90.Thm_GroundTheory_Automorphic_Parabolic_rankFun_lt_iff
import Theorems.hex_1a.hex_25.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_piece_of_isCuspidal
import Theorems.hex_35.hex_5e.Thm_GroundTheory_Automorphic_Parabolic_surjective_leviFrobenius
import Theorems.hex_d4.hex_09.Thm_GroundTheory_Automorphic_Parabolic_unipotentRadical_congr
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_1d.hex_72.Thm_GroundTheory_Automorphic_hasFiniteLength_of_coinvariants
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective
import Theorems.hex_f9.hex_00.Thm_GroundTheory_Automorphic_isSmooth_indRep

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
noncomputable section

namespace GroundTheory.Automorphic
section
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}
private theorem localMemStabilizer {v : V} {g : G} : g ∈ stabilizerOf ρ v ↔ ρ g v = v := Iff.rfl
end
end GroundTheory.Automorphic

namespace GroundTheory.Automorphic.Parabolic
section
open Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
private theorem localLeviJacquetMk (h : Refines β γ) (σ : Representation ℂ (levi F n β) W)
    (m : levi F n γ) (w : W) :
    leviJacquetRep h σ m (Representation.Coinvariants.mk _ w) =
      invSqrtModularLeviPar F n β γ (h.leviToLeviPar F m) •
        Representation.Coinvariants.mk _ (σ (h.leviIncl F m) w) := rfl
end

section
set_option maxSynthPendingDepth 1
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ (levi F n β) W) {w : Equiv.Perm (Fin n)}
set_option maxHeartbeats 400000
private theorem intertwiningMap_blockEmb_eq_zero {a : Set.range δ} {V₀ : Type*} [AddCommGroup V₀]
    [Module ℂ V₀] {π₀ : Representation ℂ (GL (Fin (blockSize δ a)) F) V₀}
    (hsc : Subsingleton (JacquetModule F (blockSize δ a) (restrictFun δ (β ∘ w) a) π₀))
    (φ : Representation.IntertwiningMap π₀
      ((indRep (cellLeviSub F β δ w) (normInducing σ δ w)).comp (blockEmb F δ a))) :
    φ = 0 := by
  have hφ : ∀ y v, φ (π₀ y v) =
      indRep (cellLeviSub F β δ w) (normInducing σ δ w) (blockEmb F δ a y) (φ v) := fun y v =>
    Representation.IntertwiningMap.isIntertwining _ _ φ y v
  have hL : ∀ m' : levi F n δ, leviEquivPi F δ m' a = 1 → ∀ v, (φ v).1 m' = 0 := by
    intro m' hm' v
    let L : V₀ →ₗ[ℂ] innerJacquetSpace β δ w σ :=
      { toFun := fun v => (φ v).1 m'
        map_add' := fun x y => by
          show (φ (x + y)).1 m' = (φ x).1 m' + (φ y).1 m'
          rw [map_add]
          rfl
        map_smul' := fun c x => by
          show (φ (c • x)).1 m' = c • (φ x).1 m'
          rw [map_smul]
          rfl }
    have hLapp : ∀ v, L v = (φ v).1 m' := fun _ => rfl
    have hker : Representation.Coinvariants.ker
        (π₀.comp (unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a)).subtype) ≤
          LinearMap.ker L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨y, x⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hLapp, hLapp]
      have hy : (y : GL (Fin (blockSize δ a)) F) ∈
          unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a) := y.2
      have hc : m' * blockEmb F δ a y = blockEmb F δ a y * m' :=
        (blockEmb_commute a (y : GL (Fin (blockSize δ a)) F) m' hm').symm
      have h1 : (φ (π₀ y x)).1 m' = (φ x).1 (m' * blockEmb F δ a y) :=
        congrArg (fun f => f.1 m') (hφ y x)
      have h2 : (φ x).1 (blockEmb F δ a y * m') =
          normInducing σ δ w ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ ((φ x).1 m') :=
        (φ x).2.1 ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ m'
      have h3 := normInducing_eq_one_of_mem_unipotentRadical σ
        ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ (blockEmb_mem_unipotentRadical (β ∘ w) hy)
      have h4 : normInducing σ δ w ⟨blockEmb F δ a y, blockEmb_mem_cellLeviSub hy⟩ ((φ x).1 m') =
          (1 : Module.End ℂ (innerJacquetSpace β δ w σ)) ((φ x).1 m') :=
        congrArg (fun T : Module.End ℂ (innerJacquetSpace β δ w σ) => T ((φ x).1 m')) h3
      exact h1.trans ((congrArg (φ x).1 hc).trans (h2.trans (h4.trans rfl)))
    have hv : v ∈ Representation.Coinvariants.ker
        (π₀.comp (unipotentRadical F (blockSize δ a) (restrictFun δ (β ∘ w) a)).subtype) :=
      (Representation.Coinvariants.mk_eq_zero _).1 (Subsingleton.elim _ _)
    exact (hLapp v).symm.trans (LinearMap.mem_ker.1 (hker hv))
  have hall : ∀ v x, (φ v).1 x = 0 := by
    intro v x
    have h1 : blockEmb F δ a (leviEquivPi F δ x a) * blockRest F δ a x = x :=
      blockEmb_mul_blockRest a x
    have h2 : blockEmb F δ a (leviEquivPi F δ x a) * blockRest F δ a x =
        blockRest F δ a x * blockEmb F δ a (leviEquivPi F δ x a) :=
      blockEmb_commute a _ _ (leviEquivPi_blockRest_self a x)
    have h3 : (φ (π₀ (leviEquivPi F δ x a) v)).1 (blockRest F δ a x) =
        (φ v).1 (blockRest F δ a x * blockEmb F δ a (leviEquivPi F δ x a)) :=
      congrArg (fun f => f.1 (blockRest F δ a x)) (hφ _ v)
    exact (congrArg (φ v).1 (h1.symm.trans h2)).trans
      (h3.symm.trans (hL _ (leviEquivPi_blockRest_self a x) _))
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
  rw [Representation.IntertwiningMap.zero_toLinearMap, LinearMap.zero_apply]
  exact (Submodule.coe_eq_zero).1 (funext fun x => hall v x)
end

section
set_option maxSynthPendingDepth 1
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
universe u
variable {β δ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W} {w : Equiv.Perm (Fin n)}
private theorem not_surjective_of_isCuspidal_piece [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hinc : ∀ a b, β (w a) = β (w b) → δ a = δ b)
    (hprop : ∃ a b, δ a = δ b ∧ β (w a) ≠ β (w b))
    {U : Type*} [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ (levi F n δ) U}
    [τ.IsIrreducible] (hτ : IsSmooth τ) (hτc : IsCuspidal τ)
    (C : Subrepresentation (indRep (cellLeviSub F β δ w) (normInducing σ δ w)))
    (p : Representation.IntertwiningMap C.toRepresentation τ) : ¬ Function.Surjective p := by
  obtain ⟨i₀, j₀, hδij, hβij⟩ := hprop

  obtain ⟨a, hi₀⟩ : ∃ a : Set.range δ, blockOf δ i₀ = a := ⟨_, rfl⟩
  have hj₀ : blockOf δ j₀ = a := (Subtype.ext hδij.symm).trans hi₀
  have hε : ∃ k l, restrictFun δ (β ∘ w) a k ≠ restrictFun δ (β ∘ w) a l := by
    refine ⟨(fiberFin δ a).symm ⟨i₀, hi₀⟩, (fiberFin δ a).symm ⟨j₀, hj₀⟩, ?_⟩
    simp only [restrictFun, Equiv.apply_symm_apply, Function.comp_apply]
    exact hβij
  exact not_surjective_of_blockEmb (isSmooth_indRep _ _) hε
    (fun z hz => exists_indRep_blockEmb_center hσ hinc hz)
    (fun V₀ _ _ π₀ hsc φ => intertwiningMap_blockEmb_eq_zero σ hsc φ) hτ hτc C p
end

section
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}
private theorem exists_piece_of_isSubquotient_jacquetRep [σ.IsIrreducible] (hσ : IsSmooth σ)
    (hc : IsCuspidal σ) {δ : Fin n → ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
    {τ : Representation ℂ (levi F n δ) U} [τ.IsIrreducible] (hτ : IsSmooth τ)
    (hτc : IsCuspidal τ) (h : IsSubquotient τ (jacquetRep F n δ (parabolicInd F n β σ))) :
    ∃ w : Equiv.Perm (Fin n), ∃ _ : ∀ a b, δ a = δ b ↔ β (w a) = β (w b),
      IsSubquotient τ (indRep (cellLeviSub F β δ w) (normInducing σ δ w)) := by
  obtain ⟨k, w, -, V, h0, hk, -, hV, hΨ⟩ := geometricLemma (γ := δ) σ hσ
  choose Ψ _ hΨk using hΨ
  obtain ⟨j, hj⟩ := h.exists_piece V hV h0 hk
    (fun j => indRep (cellLeviSub F β δ (w j)) (normInducing σ δ (w j))) Ψ hΨk
  have hinc : ∀ a b, β (w j a) = β (w j b) → δ a = δ b := by
    by_contra hne
    have := subsingleton_piece_of_isCuspidal hc hne
    have := hj.subsingleton
    obtain ⟨u, hu⟩ := exists_ne_zero_of_isIrreducible (ρ := τ)
    exact hu (Subsingleton.elim _ _)
  refine ⟨w j, fun a b => ⟨fun hab => ?_, hinc a b⟩, hj⟩
  by_contra hne
  obtain ⟨C, p, hp⟩ := hj
  exact not_surjective_of_isCuspidal_piece hσ hinc ⟨a, b, hab, hne⟩ hτ hτc C p hp
end

section
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {τ : Representation ℂ (levi F n γ) W}
private theorem hasFiniteLength_jacquetRep_parabolicInd_of_isCuspidal [τ.IsIrreducible] (hτ : IsSmooth τ)
    (hτc : IsCuspidal τ) (β : Fin n → ℕ) :
    HasFiniteLength (jacquetRep F n β (parabolicInd F n γ τ)) := by
  classical
  set X := parabolicInd F n γ τ
  have hX : IsSmooth X := isSmooth_parabolicInd τ
  have hY : IsSmooth (jacquetRep F n β X) := isSmooth_jacquetRep X hX

  let ι := {δ : Fin n → Fin n // Refines β (fun i => (δ i : ℕ)) ∧
    ∃ w : Equiv.Perm (Fin n), ∀ a b, δ a = δ b ↔ γ (w a) = γ (w b)}
  let dN : ι → Fin n → ℕ := fun δ i => (δ.1 i : ℕ)
  have hdN : ∀ (δ : ι) a b, dN δ a = dN δ b ↔ δ.1 a = δ.1 b := fun δ a b => Fin.val_inj
  refine hasFiniteLength_of_coinvariants hY (fun δ : ι => leviUnipotent F n β (dN δ))
    (fun δ => exists_compactOpen_leviUnipotent) (M := fun δ => levi F n (dN δ))
    (fun δ => leviJacquetRep δ.2.1 (jacquetRep F n β X))
    (fun δ m => ⟨δ.2.1.leviIncl F m, _, fun v => localLeviJacquetMk _ _ m v⟩)
    (fun δ => hasFiniteLength_of_injective (jacquetStages X δ.2.1).toIntertwiningMap
      (fun a b hab => (jacquetStages X δ.2.1).toLinearEquiv.injective hab)
      (hasFiniteLength_jacquetRep_parabolicInd hτ hτc
        (let ⟨w', hw'⟩ := δ.2.2; ⟨w', fun a b => (hdN δ a b).trans (hw' a b)⟩))) ?_
  intro V' _ _ π _ hπ hsub
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have : Nontrivial V' := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨δ', h', U, _, _, τ', hτ'i, hτ's, hτ'c, Φ, hΦ⟩ := exists_embedding_leviParabolicInd hπ
  have hq := surjective_leviFrobenius h' hπ Φ hΦ
  have hsubτ : IsSubquotient τ' (jacquetRep F n δ' X) :=
    ((IsSubquotient.of_surjective _ hq).trans (hsub.leviJacquetRep h' hY)).trans
      (IsSubquotient.of_injective (jacquetStages X h').toIntertwiningMap
        (fun a b hab => (jacquetStages X h').toLinearEquiv.injective hab))
  obtain ⟨w, hw, -⟩ := exists_piece_of_isSubquotient_jacquetRep hτ hτc hτ's hτ'c hsubτ
  have hrank : ∀ a b, δ' a = δ' b ↔ (rankFun δ' a : ℕ) = rankFun δ' b := fun a b =>
    eq_iff_eq_of_lt_iff (fun i j => (rankFun_lt_iff δ' i j).symm) a b
  let δ : ι := ⟨rankFun δ', fun i j hij => (rankFun_lt_iff δ' j i).2 (h' i j hij),
    w, fun a b => Fin.val_inj.symm.trans ((hrank a b).symm.trans (hw a b))⟩
  refine ⟨δ, ?_⟩
  have hN : leviUnipotent F n β (dN δ) = leviUnipotent F n β δ' := by
    simp only [leviUnipotent]
    rw [unipotentRadical_congr (rankFun_lt_iff δ')]
  rw [hN]
  obtain ⟨u, hu⟩ := exists_ne_zero_of_isIrreducible (ρ := τ')
  obtain ⟨y, hy⟩ := hq u
  exact ⟨y, 0, fun h => hu (by rw [← hy, h, map_zero])⟩
end

section
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
private theorem hasFiniteLength_jacquetRep_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} [π.IsIrreducible] (hπ : IsSmooth π) (β : Fin n → ℕ) :
    HasFiniteLength (jacquetRep F n β π) := by
  obtain ⟨γ, U, _, _, τ, hτi, hτs, hτc, -, Φ, hΦ⟩ := exists_embedding_parabolicInd hπ
  exact hasFiniteLength_of_injective (jacquetMap F n β Φ)
    (jacquetMap_injective hπ (isSmooth_parabolicInd τ) Φ hΦ β)
    (hasFiniteLength_jacquetRep_parabolicInd_of_isCuspidal hτs hτc β)
end

section
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
private theorem hasFiniteLength_jacquetRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin n) F) V} (hπ : IsSmooth π) (hfl : HasFiniteLength π)
    (β : Fin n → ℕ) : HasFiniteLength (jacquetRep F n β π) :=
  hasFiniteLength_jacquetRep_of_factors hπ hfl β fun _ _ _ _ _ hπ' _ =>
    hasFiniteLength_jacquetRep_of_isIrreducible hπ' β
end

end GroundTheory.Automorphic.Parabolic

open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge

theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.JacquetFiniteLength k := by
  intro k _ _ _ _ α n m _ _ _ _ _ _ e V _ _ π hπ hfl
  show HasFiniteLength (GlobalTheory.SmGL.twist (jacU e π) (deltaHalf k m)⁻¹)
  rw [hasFiniteLength_twist_iff]
  let ψ : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let e0 : (Σ a, m a) ≃ Fin (Fintype.card n) := e.trans ψ.symm
  have he : e0.trans ψ = e := by
    ext x
    simp [e0]
  rw [← he]
  refine hasFiniteLength_jacU_reindex e0 ψ π ?_
  let o : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let β : Fin (Fintype.card n) → ℕ := fun i => (o (blk e0 i) : ℕ)
  have hβ : ∀ i j, β i < β j ↔ blk e0 i < blk e0 j := fun i j => by
    show (o (blk e0 i) : ℕ) < (o (blk e0 j) : ℕ) ↔ _
    rw [← Fin.lt_def]
    exact o.lt_iff_lt
  refine hasFiniteLength_jacU_of_labelling e0 hβ _ ?_
  refine _root_.GroundTheory.Automorphic.Parabolic.hasFiniteLength_jacquetRep ?_ ?_ β
  · intro v
    have hcont : Continuous (Units.mapEquiv (Matrix.reindexAlgEquiv k k ψ).toMulEquiv) := by
      show Continuous (Units.map (Matrix.reindexAlgEquiv k k ψ).toMulEquiv.toMonoidHom)
      exact Units.continuous_map (continuous_id.matrix_reindex ψ ψ)
    have hset : (GroundTheory.Automorphic.stabilizerOf
        (π.comp (Units.mapEquiv (Matrix.reindexAlgEquiv k k ψ).toMulEquiv).toMonoidHom) v :
          Set (GL (Fin (Fintype.card n)) k)) =
        (Units.mapEquiv (Matrix.reindexAlgEquiv k k ψ).toMulEquiv) ⁻¹' {g | π g v = v} := by
      ext g
      exact _root_.GroundTheory.Automorphic.localMemStabilizer
    rw [hset]
    exact (hπ v).preimage hcont
  · exact (hasFiniteLength_comp_iff π _ (MulEquiv.surjective _)).2 hfl
