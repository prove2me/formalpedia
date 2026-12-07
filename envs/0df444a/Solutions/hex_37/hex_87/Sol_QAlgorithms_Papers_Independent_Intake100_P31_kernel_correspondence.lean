-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P31.kernel_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:52:35.555714+00:00
-- url     : https://prove2.me/submissions/a737cc5d-f8f6-4598-acbd-4111fc49b075

import Definitions.hex_7f.hex_1e.Def_QAlgorithms_Papers_Independent_Intake100_P31

open QAlgorithms QAlgorithms.Papers.Independent.Intake100.P31

theorem hashdual_seedProbability_congr {I : Type*} [Fintype I] {P Q : I → Prop}
    (h : ∀ r, P r ↔ Q r) : seedProbability P = seedProbability Q := by
  rw [show P = Q from funext fun r => propext (h r)]

/-- Zero-padding `F₂^k → F₂^m` for `k ≤ m`. -/
def hashdual_pad {k m : ℕ} (hk : k ≤ m) : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun v j := if h : j.val < k then v ⟨j.val, h⟩ else 0
  map_add' v w := by
    funext j
    by_cases h : j.val < k <;> simp [h]
  map_smul' c v := by
    funext j
    by_cases h : j.val < k <;> simp [h]

theorem hashdual_pad_injective {k m : ℕ} (hk : k ≤ m) :
    Function.Injective (hashdual_pad hk) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext i
  have := congrFun hv ⟨i.val, lt_of_lt_of_le i.2 hk⟩
  simpa [hashdual_pad, i.2] using this

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hmn : m ≤ n)
    {I : Type*} [Fintype I] [Nonempty I]
    (f : I → BinaryBlock n →ₗ[ZMod 2] BinaryBlock m) (eps : ℝ) (heps : 0 ≤ eps) :
    (HashUniversal f eps ↔ ∀ x : BinaryBlock n, x ≠ 0 →
      seedProbability (fun r => x ∈ LinearMap.ker (f r)) ≤ eps / (2 : ℝ) ^ m) ∧
    (∀ C : BinaryLinearCode n, n - Module.finrank (ZMod 2) C ≤ m →
      ∃ g : BinaryBlock n →ₗ[ZMod 2] BinaryBlock m, LinearMap.ker g = C) ∧
    (∀ C : I → BinaryLinearCode n,
      (∀ a b : BinaryBlock n, a ≠ b → seedProbability (fun r => (C r).mkQ a = (C r).mkQ b) ≤
        eps * (2 : ℝ) ^ ((minDim C : ℝ) - n)) ↔ UniversalAt C (minDim C) eps) := by
  refine ⟨⟨fun h x hx => ?_, fun h a b hab => ?_⟩, fun C hC => ?_, fun C => ⟨fun h x hx => ?_,
    fun h a b hab => ?_⟩⟩
  · have := h x 0 hx
    rwa [hashdual_seedProbability_congr (Q := fun r => x ∈ LinearMap.ker (f r))
      (fun r => by simp [LinearMap.mem_ker])] at this
  · have := h (a - b) (sub_ne_zero.mpr hab)
    rwa [hashdual_seedProbability_congr (Q := fun r => f r a = f r b)
      (fun r => by simp [LinearMap.mem_ker, sub_eq_zero])] at this
  · have hq : Module.finrank (ZMod 2) (BinaryBlock n ⧸ C) = n - Module.finrank (ZMod 2) C := by
      rw [Submodule.finrank_quotient, Module.finrank_fin_fun]
    set k := Module.finrank (ZMod 2) (BinaryBlock n ⧸ C)
    have hk : k ≤ m := hq ▸ hC
    let e : (BinaryBlock n ⧸ C) ≃ₗ[ZMod 2] (Fin k → ZMod 2) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [k])
    refine ⟨(hashdual_pad hk).comp (e.toLinearMap.comp C.mkQ), ?_⟩
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (hashdual_pad_injective hk)),
      LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  · have := h x 0 hx
    rwa [hashdual_seedProbability_congr (Q := fun r => x ∈ C r)
      (fun r => by simp)] at this
  · have := h (a - b) (sub_ne_zero.mpr hab)
    rwa [hashdual_seedProbability_congr (Q := fun r => (C r).mkQ a = (C r).mkQ b)
      (fun r => by simp [Submodule.Quotient.eq])] at this
