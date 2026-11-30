-- Prove2me | Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:12.690581+00:00
-- url     : https://prove2.me/theorems/3bb01ca7-c357-5188-b8aa-cbf4da59a221
-- title:
--   Split Weil Equivariant Functional Unique
-- statement:
--   Definitions and structural lemmas for Split Weil Equivariant Functional Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalUnique.lean

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
theorem mem_SB_of_subset {X : Type} [TopologicalSpace X] {f : X → ℂ} (hl : IsLocallyConstant f)
    {K : Set X} (hK : IsCompact K) (h : ∀ x, f x ≠ 0 → x ∈ K) : f ∈ SB X := by
  refine ⟨hl, ?_⟩
  have hcl : IsClosed (Function.support f) := (hl.isClopen_fiber 0).compl.isClosed
  refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
  rw [tsupport, hcl.closure_eq]
  exact h
section Ext
variable {W X T : Type} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace T] [T2Space T]
theorem extend_mem_SB {ι : W → X} (hι : IsOpenEmbedding ι) {π : X → T} (hπ : Continuous π) (t₀ : T)
    (hr : ∀ x, x ∈ range ι ↔ π x ≠ t₀) {F : W → ℂ} (hF : F ∈ SB W) :
    Function.extend ι F 0 ∈ SB X := by
  have hK : IsCompact (ι '' tsupport F) := hF.2.isCompact.image hι.continuous
  have hs : ∀ x, Function.extend ι F 0 x ≠ 0 → x ∈ ι '' tsupport F := by
    intro x hx
    by_cases h : ∃ w, ι w = x
    · obtain ⟨w, rfl⟩ := h
      rw [hι.injective.extend_apply] at hx
      exact ⟨w, subset_tsupport _ hx, rfl⟩
    · rw [Function.extend_apply' _ _ _ h] at hx
      exact absurd rfl hx
  refine mem_SB_of_subset ?_ hK hs
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : ∃ w, ι w = x
  · obtain ⟨w, rfl⟩ := h
    rw [← hι.map_nhds_eq, eventually_map]
    filter_upwards [hF.1.eventually_eq w] with v hv
    rw [hι.injective.extend_apply, hι.injective.extend_apply, hv]
  · have hx : π x = t₀ := by
      by_contra hne
      exact h ((hr x).2 hne)
    have hc : IsClosed (π '' (ι '' tsupport F)) := (hK.image hπ).isClosed
    have hn : π x ∈ (π '' (ι '' tsupport F))ᶜ := by
      rintro ⟨_, ⟨w, -, rfl⟩, h2⟩
      exact (hr _).1 ⟨w, rfl⟩ (h2.trans hx)
    filter_upwards [hπ.continuousAt.eventually (hc.isOpen_compl.mem_nhds hn)] with y hy
    rw [Function.extend_apply' _ _ _ h]
    by_contra hne
    exact hy ⟨y, hs y hne, rfl⟩
def extZero {ι : W → X} (hι : IsOpenEmbedding ι) {π : X → T} (hπ : Continuous π) (t₀ : T)
    (hr : ∀ x, x ∈ range ι ↔ π x ≠ t₀) : SB W →ₗ[ℂ] SB X where
  toFun F := ⟨Function.extend ι (F : W → ℂ) 0, extend_mem_SB hι hπ t₀ hr F.2⟩
  map_add' F G := by
    apply Subtype.ext
    funext x
    by_cases h : ∃ w, ι w = x
    · obtain ⟨w, rfl⟩ := h
      simp [hι.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' c F := by
    apply Subtype.ext
    funext x
    by_cases h : ∃ w, ι w = x
    · obtain ⟨w, rfl⟩ := h
      simp [hι.injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
end Ext
section Tens
variable {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
def tens (χ : SB A) : SB Z →ₗ[ℂ] SB (A × Z) where
  toFun G := ⟨fun p => (χ : A → ℂ) p.1 * (G : Z → ℂ) p.2,
    mem_SB_of_subset ((χ.2.1.comp_continuous continuous_fst).mul (G.2.1.comp_continuous continuous_snd))
      (χ.2.2.isCompact.prod G.2.2.isCompact) fun p hp =>
        ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩⟩
  map_add' F G := by
    apply Subtype.ext
    funext x
    simp [mul_add]
  map_smul' c F := by
    apply Subtype.ext
    funext x
    simp [mul_left_comm]
end Tens
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Local
section Descent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Descent
section Chart
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n m : ℕ} {Y : Type} [TopologicalSpace Y]
def chartMat {K : Type} [CommRing K] (u : Fin m → K) (s : K) (a : Fin n → K) (R : Matrix (Fin n) (Fin m) K) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) K :=
  Matrix.of (vecCons (vecCons s fun j => s * u j) fun l => vecCons (a l) fun j => R l j + a l * u j)
def blockMat {K : Type} [CommRing K] (c : Fin m → K) (g : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of (vecCons (vecCons 1 c) fun i => vecCons 0 (g i))
def chart (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (Y : Type) [TopologicalSpace Y] :
    ((Fin m → k) × ((Y × {s : k // s ≠ 0} × (Fin n → k)) × Matrix (Fin n) (Fin m) k)) ≃ₜ
      {x : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k | x.2 0 0 ≠ 0} where
  toFun w := ⟨(w.2.1.1, chartMat w.1 w.2.1.2.1.1 w.2.1.2.2 w.2.2), w.2.1.2.1.2⟩
  invFun x := (fun j => x.1.2 0 j.succ / x.1.2 0 0, (x.1.1, ⟨x.1.2 0 0, x.2⟩, fun l => x.1.2 l.succ 0),
    Matrix.of fun l j => x.1.2 l.succ j.succ - x.1.2 l.succ 0 * (x.1.2 0 j.succ / x.1.2 0 0))
  left_inv := by
    rintro ⟨u, ⟨y, ⟨s, hs⟩, a⟩, R⟩
    have h : ∀ j, s * u j / s = u j := fun j => mul_div_cancel_left₀ _ hs
    refine Prod.ext (funext fun j => h j) (Prod.ext rfl ?_)
    ext l j
    simp [chartMat, h]
  right_inv := by
    rintro ⟨⟨y, X⟩, hX⟩
    have hX' : X 0 0 ≠ 0 := hX
    refine Subtype.ext (Prod.ext rfl ?_)
    ext i j
    refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [chartMat, mul_div_cancel₀ _ hX']
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    refine continuous_matrix fun i j => ?_
    refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp only [chartMat, of_apply, cons_val_zero, cons_val_succ] <;> fun_prop
  continuous_invFun := by
    have h : ∀ i j, Continuous fun x : {x : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k | x.2 0 0 ≠ 0} =>
        x.1.2 i j := fun i j => by fun_prop
    have hd : ∀ j : Fin m, Continuous fun x : {x : Y × Matrix (Fin (n + 1)) (Fin (m + 1)) k | x.2 0 0 ≠ 0} =>
        x.1.2 0 j.succ / x.1.2 0 0 := fun j => (h _ _).div (h _ _) fun x => x.2
    refine (continuous_pi hd).prodMk (Continuous.prodMk (Continuous.prodMk (by fun_prop)
      (Continuous.prodMk ((h 0 0).subtype_mk _) (continuous_pi fun l => h _ _))) ?_)
    exact continuous_matrix fun l j => (h _ _).sub ((h _ _).mul (hd j))
end Chart
end GlobalTheory.DetEqv.OpenPart


