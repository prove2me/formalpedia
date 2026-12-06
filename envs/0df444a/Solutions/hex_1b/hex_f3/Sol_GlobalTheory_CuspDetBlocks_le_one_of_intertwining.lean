-- Prove2me | solution 1 for GlobalTheory.CuspDetBlocks.le_one_of_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:33:37.107495+00:00
-- url     : https://prove2.me/submissions/2b0c87bf-e415-4caf-9284-fe66d43ef728

import Mathlib
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeries
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CuspDetBlocks_exists_isGeneric_subrep
import Theorems.hex_1e.hex_4a.Thm_GlobalTheory_CuspDetBlocks_piTensor_detRep_mulSingle
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_d4.hex_88.Thm_GlobalTheory_SmGL_isSmooth_parInd
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_14.hex_60.Thm_GlobalTheory_Whittaker_IsGeneric_of_injective
import Theorems.hex_83.hex_53.Thm_GlobalTheory_Whittaker_not_isGeneric_detRep
import Theorems.hex_b4.hex_d0.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_multiProd_9338b2387cd0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
namespace GlobalTheory.Whittaker
section Bridge
variable {k : Type} [Field k] {N : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem IsGeneric.of_surjective {ψ : AddChar k Circle} {π : Representation ℂ (GL (Fin N) k) V}
    {σ : Representation ℂ (GL (Fin N) k) W} (f : π.IntertwiningMap σ) (hf : Function.Surjective f) (h : IsGeneric ψ σ) :
    IsGeneric ψ π := by
  obtain ⟨l, hl, h⟩ := h
  refine ⟨l ∘ₗ f.toLinearMap, fun e => hl (LinearMap.ext fun w => ?_), fun u hu v => ?_⟩
  · obtain ⟨v, rfl⟩ := hf w
    exact LinearMap.congr_fun e v
  · exact (congrArg l (f.isIntertwining _ _ u v)).trans (h u hu _)
end Bridge
end GlobalTheory.Whittaker
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
namespace GlobalTheory.Whittaker
section Exact
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
theorem IsGeneric.of_isSubquotient {ψ : AddChar k Circle} (hψ : Continuous ψ) {σ : Representation ℂ (GL (Fin N) k) V}
    {π : Representation ℂ (GL (Fin N) k) W} (hπ : IsSmooth π) (hs : IsSubquotient σ π) (h : IsGeneric ψ σ) :
    IsGeneric ψ π := by
  obtain ⟨S, f, hf⟩ := hs
  exact (h.of_surjective f hf).of_injective hψ ⟨S.toSubmodule.subtype, fun _ => rfl⟩ hπ Subtype.val_injective
end Exact
end GlobalTheory.Whittaker
end
end
section
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
namespace GlobalTheory.Published
open GlobalTheory.Whittaker
namespace GenericityGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem block_le_one (H : GenericityGL) {ψ : AddChar k Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) {N c : ℕ} {m : Fin c → ℕ}
    (e : (Σ a, Fin (m a)) ≃ Fin N) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Levi k fun a => Fin (m a)) W} (hρ : IsSmooth ρ) {σ : Representation ℂ (GL (Fin N) k) V}
    (hs : IsSubquotient σ (parInd e ρ)) (hg : GlobalTheory.Whittaker.IsGeneric ψ σ) (a : Fin c)
    (ha : ∀ u ∈ unipB k (Fin (m a)), ∀ v, ρ (Pi.mulSingle a u) v = v) : m a ≤ 1 := by
  by_contra hm
  obtain ⟨l, hl, h⟩ := H k ψ hc h1 N c m e W ρ hρ (hg.of_isSubquotient hc (isSmooth_parInd e ρ) hs)
  obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hl (LinearMap.ext h0)
  refine not_isGeneric_detRep h1 (N := m a) (by omega) 1
    ⟨LinearMap.id, fun e => one_ne_zero (LinearMap.congr_fun e 1), fun u hu x => ?_⟩
  have h2 := h (Pi.mulSingle a u) (fun b => by
    by_cases hb : b = a
    · subst hb; simpa using hu
    · rw [Pi.mulSingle_eq_of_ne hb]; exact one_mem _) v
  have h3 : ∀ b, superDiag (1 : GL (Fin (m b)) k) = 0 := fun b =>
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      Matrix.one_apply_ne fun e => by have := (Finset.mem_filter.1 hj).2; rw [e] at this; omega
  rw [Finset.prod_eq_single a (fun b _ hb => by rw [Pi.mulSingle_eq_of_ne hb, h3]; simp) (by simp),
    Pi.mulSingle_eq_same, ha u hu] at h2
  rw [(mul_eq_right₀ hv).1 h2.symm]
  simp [detRep]
end GenericityGL
end GlobalTheory.Published
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Det
variable {R : Type} [CommRing R]
end Det
end Local
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Det
variable {R : Type} [CommRing R]
end Det
end Local
end GlobalTheory.SmGL
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CuspDetBlocks
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep GlobalTheory.Whittaker
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (x x' : ℕ) (τ : GlobalTheory.CuspRep.CuspSub E (x + x'))
    (w : HeightOneSpectrum (𝓞 E)) (χ₁ χ₂ : (w.adicCompletion E)ˣ →* ℂˣ), GlobalTheory.Published.GenericityGL →
    GlobalTheory.SmGL.IsSmoothChar χ₁ → GlobalTheory.SmGL.IsSmoothChar χ₂ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (Q : Representation ℂ (GL (Fin (x + x')) (w.adicCompletion E)) V),
      GlobalTheory.SmGL.IsSubquotient Q (GlobalTheory.SmGL.prod₂ (GlobalTheory.SmGL.detRep (Fin x) χ₁) (GlobalTheory.SmGL.detRep (Fin x') χ₂)) →
      ∀ f : Q.IntertwiningMap (τ.locRep w), f ≠ 0 → x ≤ 1 ∧ x' ≤ 1 := by
  intro E _ _ _ x x' τ w χ₁ χ₂ H h₁ h₂ V _ _ Q hQ f hf
  let S : Subrepresentation (τ.locRep w) := ⟨LinearMap.range f.toLinearMap, by
    rintro g _ ⟨v, rfl⟩
    exact ⟨Q g v, f.isIntertwining _ _ g v⟩⟩
  have hS : S.toSubmodule ≠ ⊥ := fun h => hf (by
    have h' := LinearMap.range_eq_bot.1 h
    ext1
    first | exact h' | exact LinearMap.congr_fun h' _)
  obtain ⟨ψ, hc, h1, hg⟩ := exists_isGeneric_subrep τ w S hS
  have hSQ : IsSubquotient S.toRepresentation Q :=
    .of_surjective ⟨f.toLinearMap.rangeRestrict, fun g =>
      LinearMap.ext fun v => Subtype.ext (f.isIntertwining _ _ g v)⟩ (LinearMap.surjective_rangeRestrict _)
  let d : Fin 2 → ℕ := ![x, x']
  let χ : Fin 2 → (w.adicCompletion E)ˣ →* ℂˣ := ![χ₁, χ₂]
  let π : ∀ a : Fin 2, Representation ℂ (GL (Fin (d a)) (w.adicCompletion E)) ℂ :=
    fun a => detRep (Fin (d a)) (χ a)
  have hd : ∑ a, d a = d 0 + d 1 := Fin.sum_univ_two d
  obtain ⟨φ⟩ := GlobalTheory.LocGL.nonempty_prod₂_equiv_multiProd hd π
  have hs : IsSubquotient S.toRepresentation (parInd (stdBlocks d hd) (piTensor π)) :=
    (hSQ.trans hQ).trans (.of_injective φ.toIntertwiningMap φ.toLinearEquiv.injective)
  have hχ : ∀ a, IsSmoothChar (χ a) := fun a => by
    fin_cases a
    exacts [h₁, h₂]
  have hρ : IsSmooth (piTensor π) :=
    isSmooth_piTensor fun a => (isSmooth_ofChar_iff _).2 (hχ a).detChar
  have hb := fun a => H.block_le_one hc h1 (stdBlocks d hd) hρ hs hg a
    (fun u hu v => piTensor_detRep_mulSingle d χ a u hu v)
  exact ⟨hb 0, hb 1⟩
