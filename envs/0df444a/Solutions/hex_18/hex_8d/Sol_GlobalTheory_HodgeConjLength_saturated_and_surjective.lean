-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.saturated_and_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:14.736009+00:00
-- url     : https://prove2.me/submissions/5a3b2ef1-b851-49ed-ae94-06068727cc7e

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_HodgeConjLength_coe_torsMap
import Theorems.hex_93.hex_5f.Thm_GlobalTheory_HodgeConjLength_torsLen_le
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_HodgeConjLength_torsLen_eq
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_HodgeConjLength_mk_mem_torsion
import Theorems.hex_a4.hex_ec.Thm_GlobalTheory_HodgeConjLength_finrank_map_add
import Theorems.hex_55.hex_b5.Thm_GlobalTheory_HodgeConjLength_finrank_sup_add_inf
import Theorems.hex_8b.hex_63.Thm_GlobalTheory_HodgeConjLength_exists_smul_mem_of_finrank_le
import Theorems.hex_68.hex_f0.Thm_GlobalTheory_HodgeConjLength_finrank_eq_of_smul_mem
import Theorems.hex_b3.hex_32.Thm_GlobalTheory_HodgeConjLength_span_image_span
import Theorems.hex_4c.hex_f6.Thm_GlobalTheory_HodgeConjLength_twist
import Theorems.hex_6c.hex_7e.Thm_GlobalTheory_HodgeConjLength_span_image_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HodgeConjLength.coe_torsMap

set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (σ : R →+* R), (∀ r, σ r = r ^ p) → ∀ (D D₁ E E₁ : Type) [AddCommGroup D] [Module R D] [AddCommGroup D₁] [Module R D₁] [AddCommGroup E] [Module R E] [AddCommGroup E₁] [Module R E₁] [Module.Free R D] [Module.Finite R D] [Module.Free R E] [Module.Finite R E] (W : Submodule R D) (U : Submodule R E) (i : D →ₛₗ[σ] D₁) (j : E →ₛₗ[σ] E₁) (F : D₁ →ₗ[R] D) (V : D →ₗ[R] D₁) (F' : E₁ →ₗ[R] E) (V' : E →ₗ[R] E₁) (φ : E →ₗ[R] D) (φ₁ : E₁ →ₗ[R] D₁), (∀ (r : R) (x : D), r ≠ 0 → r • x ∈ W → x ∈ W) → (∀ (r : R) (x : E), r ≠ 0 → r • x ∈ U → x ∈ U) → (∀ (n : ℕ) (b : Module.Basis (Fin n) R D), LinearIndependent R (fun k => i (b k)) ∧ Submodule.span R (Set.range fun k => i (b k)) = ⊤) → (∀ (n : ℕ) (b : Module.Basis (Fin n) R E), LinearIndependent R (fun k => j (b k)) ∧ Submodule.span R (Set.range fun k => j (b k)) = ⊤) → LinearMap.ker F = Submodule.span R (i '' (W : Set D)) → LinearMap.range V = Submodule.span R (i '' (W : Set D)) → LinearMap.ker V = LinearMap.range F → LinearMap.ker F' = Submodule.span R (j '' (U : Set E)) → LinearMap.range V' = Submodule.span R (j '' (U : Set E)) → LinearMap.ker V' = LinearMap.range F' → (∀ x, φ₁ (j x) = i (φ x)) → (∀ x, φ (F' x) = F (φ₁ x)) → (∀ x, φ₁ (V' x) = V (φ x)) → (∀ x ∈ U, φ x ∈ W) → (∀ x ∈ U, φ x = 0 → x = 0) → (∀ x : D, ∃ r : R, r ≠ 0 ∧ r • x ∈ LinearMap.range φ ⊔ W) → (∀ (r : R) (w : D), r ≠ 0 → w ∈ W → r • w ∈ U.map φ → w ∈ U.map φ) ∧ LinearMap.range φ ⊔ W = ⊤ := by
  intro p hp R _ _ _ σ hσ D D₁ E E₁ _ _ _ _ _ _ _ _ _ _ _ _ W U i j F V F' V' φ φ₁ hW _ hi hj
    kF rV kV kF' rV' kV' hφ₁ hF hV hUW hinj htors
  obtain ⟨hiT, _, _, hD₁⟩ := span_image_top i hi
  obtain ⟨hjT, _, _, -⟩ := span_image_top j hj
  set W₁ := span R (i '' (W : Set D)) with hW₁
  set U₁ := span R (j '' (U : Set E)) with hU₁
  have hσ0 : ∀ r : R, r ≠ 0 → σ r ≠ 0 := fun r hr => by rw [hσ]; exact pow_ne_zero _ hr
  have hmap : ∀ P : Submodule R E, span R (i '' (P.map φ : Set D)) =
      (span R (j '' (P : Set E))).map φ₁ := by
    intro P
    rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    simp only [hφ₁]
  have e1 : span R (i '' (U.map φ : Set D)) = U₁.map φ₁ := hmap U
  have e2 : span R (i '' (LinearMap.range φ ⊔ W : Submodule R D)) =
      LinearMap.range φ₁ ⊔ W₁ := by
    have h1 : (LinearMap.range φ ⊔ W : Submodule R D) =
        span R ((LinearMap.range φ : Set D) ∪ (W : Set D)) := by
      rw [span_union, span_eq, span_eq]
    rw [h1, span_image_span, Set.image_union, span_union, LinearMap.range_eq_map, hmap ⊤,
      Submodule.top_coe, Set.image_univ, hjT, ← LinearMap.range_eq_map]
  obtain ⟨ra, la, fa⟩ := twist hσ i hi (U.map φ)
  obtain ⟨-, lb, fb⟩ := twist hσ i hi (LinearMap.range φ ⊔ W)
  have rW : finrank R W₁ = finrank R W := (twist hσ i hi W).1
  have rU : finrank R U₁ = finrank R U := (twist hσ j hj U).1
  rw [e1] at ra la
  rw [e2] at lb

  have rφU : finrank R (U.map φ) = finrank R U := by
    have h1 := finrank_map_add φ U
    have h2 : U ⊓ LinearMap.ker φ = ⊥ := eq_bot_iff.2 fun x hx => hinj x hx.1 hx.2
    rw [h2, finrank_bot] at h1
    exact h1
  have hinj₁ : ∀ x ∈ U₁, φ₁ x = 0 → x = 0 := by
    have h1 := finrank_map_add φ₁ U₁
    have h2 : finrank R (U₁ ⊓ LinearMap.ker φ₁ : Submodule R E₁) = 0 := by omega
    rw [Module.finrank_zero_iff] at h2
    intro x hx h0
    exact congrArg Subtype.val
      (h2.elim (⟨x, hx, h0⟩ : (U₁ ⊓ LinearMap.ker φ₁ : Submodule R E₁)) 0)
  have hVφ : ∀ x, V (φ x) ∈ U₁.map φ₁ := fun x =>
    ⟨V' x, rV' ▸ LinearMap.mem_range_self V' x, hV x⟩
  have rF : finrank R (LinearMap.range F) + finrank R W = finrank R D := by
    have h1 := finrank_map_add F ⊤
    rw [top_inf_eq, kF, finrank_top, ← LinearMap.range_eq_map] at h1
    omega
  have rφ : finrank R (LinearMap.range φ) ≤ finrank R U + finrank R (LinearMap.range F) := by
    have h1 := finrank_map_add V (LinearMap.range φ)
    have h2 : finrank R ((LinearMap.range φ).map V) ≤ finrank R (U₁.map φ₁) :=
      Submodule.finrank_mono (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact hVφ x)
    have h3 : finrank R (LinearMap.range φ ⊓ LinearMap.ker V : Submodule R D) ≤
        finrank R (LinearMap.range F) := Submodule.finrank_mono (kV ▸ inf_le_right)
    omega
  have hkt : ∀ x ∈ LinearMap.range φ ⊓ W, ∃ r : R, r ≠ 0 ∧ r • x ∈ U.map φ := by
    refine exists_smul_mem_of_finrank_le ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, hUW x hx⟩
    · have h1 := finrank_sup_add_inf (LinearMap.range φ) W
      have h2 := finrank_eq_of_smul_mem _ htors
      omega

  have hup := torsLen_le (R := R)
    (Submodule.factor (LinearMap.map_le_range : U.map φ ≤ LinearMap.range φ))
    (Submodule.factor (le_sup_left : LinearMap.range φ ≤ LinearMap.range φ ⊔ W)) (by
      intro b hb hb0
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨r, hr, hrx⟩ := (mk_mem_torsion _ _).1 hb
      have hx : x ∈ LinearMap.range φ ⊔ W := (Submodule.Quotient.mk_eq_zero _).1 hb0
      obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
      have h1 : r • w ∈ LinearMap.range φ ⊓ W := by
        refine ⟨?_, W.smul_mem r hw⟩
        rw [smul_add] at hrx
        exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ r hy)).1 hrx
      obtain ⟨s, hs, hsw⟩ := hkt _ h1
      refine ⟨Submodule.Quotient.mk w, (mk_mem_torsion _ _).2 ⟨s * r, mul_ne_zero hs hr, ?_⟩, ?_⟩
      · rwa [mul_smul]
      · refine (Submodule.Quotient.eq _).2 ?_
        simpa using hy)

  have hle1 : LinearMap.range φ₁ ⊔ W₁ ≤ (LinearMap.range φ).comap F := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨F' x, hF x⟩
    · intro x hx
      have : F x = 0 := by rw [← LinearMap.mem_ker, kF]; exact hx
      rw [Submodule.mem_comap, this]
      exact zero_mem _
  have hle2 : LinearMap.range φ ≤ (U₁.map φ₁).comap V := by
    rintro _ ⟨x, rfl⟩
    exact hVφ x
  have hVF : ∀ x, V (F x) = 0 := fun x => by
    rw [← LinearMap.mem_ker, kV]; exact ⟨x, rfl⟩
  have hlo := torsLen_eq (R := R) (Submodule.mapQ _ _ F hle1) (Submodule.mapQ _ _ V hle2)
    (by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro a ha
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨e, he⟩ : F x ∈ LinearMap.range φ := (Submodule.Quotient.mk_eq_zero _).1 ha
      have h1 : V' e = 0 := hinj₁ _ (rV' ▸ LinearMap.mem_range_self V' e) (by rw [hV, he, hVF])
      obtain ⟨e', rfl⟩ : e ∈ LinearMap.range F' := kV' ▸ h1
      refine (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_sup.2 ⟨φ₁ e', ⟨e', rfl⟩, x - φ₁ e', ?_, by abel⟩)
      rw [← kF, LinearMap.mem_ker, map_sub, ← hF, he, sub_self])
    (by
      ext b
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      constructor
      · intro hb
        obtain ⟨u, hu, hux⟩ : V x ∈ U₁.map φ₁ := (Submodule.Quotient.mk_eq_zero _).1 hb
        obtain ⟨e, rfl⟩ : u ∈ LinearMap.range V' := rV' ▸ hu
        obtain ⟨y, hy⟩ : x - φ e ∈ LinearMap.range F := by
          rw [← kV, LinearMap.mem_ker, map_sub, ← hV, hux, sub_self]
        refine ⟨Submodule.Quotient.mk y, (Submodule.Quotient.eq _).2 ?_⟩
        rw [hy]
        simp
      · rintro ⟨a, ha⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        rw [← ha]
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        rw [hVF]
        exact zero_mem _)
    (by
      intro a
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      have hx : x ∈ span R (Set.range i) := hiT ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        obtain ⟨r, hr, hry⟩ := htors y
        refine (mk_mem_torsion _ _).2 ⟨σ r, hσ0 r hr, ?_⟩
        rw [← e2, ← LinearMap.map_smulₛₗ]
        exact subset_span ⟨_, hry, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [Submodule.Quotient.mk_add]; exact add_mem hx hy
      | smul r x _ hx => rw [Submodule.Quotient.mk_smul]; exact smul_mem _ _ hx)
    (by
      intro c hc
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨r, hr, hrx⟩ := (mk_mem_torsion _ _).1 hc
      have h1 : U₁.map φ₁ ≤ W₁ := by
        rw [← e1]
        refine span_mono (Set.image_mono ?_)
        rintro _ ⟨u, hu, rfl⟩
        exact hUW u hu
      have h2 : r • F x = 0 := by
        rw [← map_smul, ← LinearMap.mem_ker, kF]; exact h1 hrx
      have h3 : x ∈ LinearMap.range V := by
        rw [rV, ← kF]; exact (smul_eq_zero.1 h2).resolve_left hr
      obtain ⟨y, rfl⟩ := h3
      exact ⟨Submodule.Quotient.mk y, rfl⟩)
  rw [hlo, la, lb] at hup
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 fa
  obtain ⟨c', hc'⟩ := ENat.ne_top_iff_exists.1 fb
  rw [← hc, ← hc', nsmul_eq_mul, nsmul_eq_mul] at hup
  have hup' : p * c' + p * c ≤ c + c' := by exact_mod_cast hup
  have h2 := hp.out.two_le
  have hc0 : c = 0 := by nlinarith
  have hc0' : c' = 0 := by nlinarith
  rw [hc0, Nat.cast_zero, eq_comm, Module.length_eq_zero_iff] at hc
  rw [hc0', Nat.cast_zero, eq_comm, Module.length_eq_zero_iff] at hc'
  refine ⟨fun r w hr _ hrw => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val
      (hc.elim ⟨_, (mk_mem_torsion _ w).2 ⟨r, hr, hrw⟩⟩ 0))
  · exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val
      (hc'.elim ⟨_, (mk_mem_torsion _ x).2 (htors x)⟩ 0))
end GlobalTheory.HodgeConjLength
