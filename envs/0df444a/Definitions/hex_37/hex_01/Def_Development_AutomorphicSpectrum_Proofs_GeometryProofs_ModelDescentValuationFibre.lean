-- Prove2me | Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:22.740291+00:00
-- url     : https://prove2.me/theorems/3701308f-fd0c-5c38-aab2-92a2926e0065
-- title:
--   Model Descent Valuation Fibre
-- statement:
--   Definitions and structural lemmas for Model Descent Valuation Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ModelDescentValuationFibre.lean

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Theorems.hex_27.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_isBaseChange_bcMap
import Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
section Frame
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {K : Type} [Fintype K] {J : K → Type}
  {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
theorem exists_ratio_pow_mul_mem {ι : Type} (x : ι → Ω) (i j : ι) (hi : x i ≠ 0) {a : Ω}
    (ha : a ∈ chartRing o x i) : ∃ n : ℕ, (x i / x j) ^ n * a ∈ chartRing o x j := by
  have hr : x i / x j ∈ chartRing o x j := Algebra.subset_adjoin ⟨i, rfl⟩
  induction ha using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨k, rfl⟩ := ht
    refine ⟨1, ?_⟩
    have e : (x i / x j) ^ 1 * (x k / x i) = x k / x j := by
      field_simp
    rw [e]
    exact Algebra.subset_adjoin ⟨k, rfl⟩
  | algebraMap r => exact ⟨0, by simpa using Subalgebra.algebraMap_mem _ r⟩
  | add s t _ _ hs ht =>
    obtain ⟨n, hn⟩ := hs
    obtain ⟨m, hm⟩ := ht
    refine ⟨n + m, ?_⟩
    have e : (x i / x j) ^ (n + m) * (s + t) =
        (x i / x j) ^ m * ((x i / x j) ^ n * s) + (x i / x j) ^ n * ((x i / x j) ^ m * t) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hr _) hn)
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hr _) hm)
  | mul s t _ _ hs ht =>
    obtain ⟨n, hn⟩ := hs
    obtain ⟨m, hm⟩ := ht
    refine ⟨n + m, ?_⟩
    have e : (x i / x j) ^ (n + m) * (s * t) = ((x i / x j) ^ n * s) * ((x i / x j) ^ m * t) := by
      ring
    rw [e]
    exact Subalgebra.mul_mem _ hn hm
end Frame
section Extension
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O'] [Algebra O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} [Fintype K] {J : K → Type}
variable (Ω') in

abbrev bcPt (y : (Σ k, J k) → Ω) : (Σ k, J k) → Ω' := fun v => algebraMap Ω Ω' (y v)
theorem segreVec_bcPt (y : (Σ k, J k) → Ω) (c : ∀ k, J k) :
    segreVec (bcPt Ω' y) c = algebraMap Ω Ω' (segreVec y c) := by
  simp [segreVec, map_prod]
theorem segreVec_ne_zero_of_bcPt {y : (Σ k, J k) → Ω} {c : ∀ k, J k}
    (h : segreVec (bcPt Ω' y) c ≠ 0) : segreVec y c ≠ 0 := by
  intro h0
  apply h
  rw [segreVec_bcPt, h0, map_zero]
theorem map_mem_chartRing (y : (Σ k, J k) → Ω) (c : ∀ k, J k) {a : Ω}
    (ha : a ∈ chartRing O (segreVec y) c) :
    algebraMap Ω Ω' a ∈ chartRing O' (segreVec (bcPt Ω' y)) c := by
  induction ha using Algebra.adjoin_induction with
  | mem t ht =>
    obtain ⟨j, rfl⟩ := ht
    rw [map_div₀, ← segreVec_bcPt, ← segreVec_bcPt]
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [← IsScalarTower.algebraMap_apply O Ω Ω', IsScalarTower.algebraMap_apply O O' Ω']
    exact Subalgebra.algebraMap_mem _ _
  | add s t _ _ hs ht => rw [map_add]; exact Subalgebra.add_mem _ hs ht
  | mul s t _ _ hs ht => rw [map_mul]; exact Subalgebra.mul_mem _ hs ht
variable {r : ℕ}
theorem bcMap_smul (t : Ω) (v : Fin r → Ω) :
    bcMap Ω Ω' (Fin r) (t • v) = algebraMap Ω Ω' t • bcMap Ω Ω' (Fin r) v := by
  rw [map_smul, algebraMap_smul]
theorem span_overlap {ι : Type} (x : ι → Ω) (x' : ι → Ω') (hx : ∀ i, x' i = algebraMap Ω Ω' (x i))
    (L : ι → AddSubgroup (Fin r → Ω)) (i j : ι) (hi : x' i ≠ 0)
    (hov : ∀ e ∈ L i, ∃ m : ℕ, (x i / x j) ^ m • e ∈ L j) (e : Fin r → Ω')
    (he : e ∈ spanOver (chartRing O' x' i) (bcMap Ω Ω' (Fin r) '' (L i : Set (Fin r → Ω)))) :
    ∃ m : ℕ, (x' i / x' j) ^ m • e ∈
      spanOver (chartRing O' x' j) (bcMap Ω Ω' (Fin r) '' (L j : Set (Fin r → Ω))) := by
  have hρ : x' i / x' j = algebraMap Ω Ω' (x i / x j) := by rw [map_div₀, hx, hx]
  have hr : x' i / x' j ∈ chartRing O' x' j := Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = x' i / x' j := ⟨_, rfl⟩
  rw [← hρd] at hρ hr ⊢
  unfold spanOver at he ⊢
  induction he using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩ := hz
    obtain ⟨n, hn⟩ := exists_ratio_pow_mul_mem x' i j hi ha
    rw [← hρd] at hn
    obtain ⟨m, hm⟩ := hov v hv
    refine ⟨n + m, ?_⟩
    have e1 : ρ ^ (n + m) • a • bcMap Ω Ω' (Fin r) v =
        (ρ ^ n * a) • bcMap Ω Ω' (Fin r) ((x i / x j) ^ m • v) := by
      rw [bcMap_smul, map_pow, ← hρ, pow_add, smul_smul, smul_smul]
      congr 1
      ring
    rw [e1]
    exact AddSubgroup.subset_closure ⟨_, hn, _, ⟨_, hm, rfl⟩, rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add z t _ _ hz ht =>
    obtain ⟨n, hn⟩ := hz
    obtain ⟨m, hm⟩ := ht
    refine ⟨n + m, ?_⟩
    have e1 : ρ ^ (n + m) • (z + t) = ρ ^ m • (ρ ^ n • z) + ρ ^ n • (ρ ^ m • t) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm m n]
    rw [e1]
    exact add_mem (LocFreeBC.smul_mem_spanOver _ _ (Subalgebra.pow_mem _ hr _) hn)
      (LocFreeBC.smul_mem_spanOver _ _ (Subalgebra.pow_mem _ hr _) hm)
  | neg z _ hz =>
    obtain ⟨n, hn⟩ := hz
    exact ⟨n, by simpa using neg_mem hn⟩
theorem locFree_ext {y : (Σ k, J k) → Ω} (B : ChartBundle O (segreVec y) r (Fin r → Ω))
    (c : ∀ k, J k) (hc : segreVec y c ≠ 0) :
    LocFree ((chartRing O' (segreVec (bcPt Ω' y)) c).restrictScalars O) r
      (spanOver ((chartRing O' (segreVec (bcPt Ω' y)) c).restrictScalars O)
        (bcMap Ω Ω' (Fin r) '' (B.lat c : Set (Fin r → Ω)))) := by
  have hR : ∀ a ∈ chartRing O (segreVec y) c, algebraMap Ω Ω' a ∈
      (chartRing O' (segreVec (bcPt Ω' y)) c).restrictScalars O := fun a ha =>
    (Subalgebra.mem_restrictScalars O).mpr (map_mem_chartRing (O' := O') y c ha)
  exact LocFreeBC.locFree_baseChange (chartRing O (segreVec y) c) _ hR (bcMap Ω Ω' (Fin r))
    (LatticeGoodness.isBaseChange_bcMap Ω Ω' _) r (B.lat c) ⟨B.stable c, B.frame c hc⟩
def extBundle (O' : Type) [CommRing O'] [Algebra O O'] {Ω' : Type} [Field Ω'] [Algebra Ω Ω']
    [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
    {y : (Σ k, J k) → Ω} (B : ChartBundle O (segreVec y) r (Fin r → Ω)) :
    ChartBundle O' (segreVec (bcPt Ω' y)) r (Fin r → Ω') where
  lat c := spanOver (chartRing O' (segreVec (bcPt Ω' y)) c)
    (bcMap Ω Ω' (Fin r) '' (B.lat c : Set (Fin r → Ω)))
  stable c a ha e he := LocFreeBC.smul_mem_spanOver _ _ ha he
  frame c hc := (locFree_ext (O' := O') B c (segreVec_ne_zero_of_bcPt hc)).2
  overlap i j hi hj e he := span_overlap (segreVec y) (segreVec (bcPt Ω' y))
    (fun c => segreVec_bcPt y c) B.lat i j hi (B.overlap i j (segreVec_ne_zero_of_bcPt hi)
      (segreVec_ne_zero_of_bcPt hj)) e he
def extBasis (Ω' : Type) [Field Ω'] [Algebra Ω Ω'] (w : Module.Basis (Fin r) Ω (Fin r → Ω)) :
    Module.Basis (Fin r) Ω' (Fin r → Ω') :=
  IsBaseChange.basis w (LatticeGoodness.isBaseChange_bcMap Ω Ω' (Fin r))
end Extension
section Vertical
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O'] [Algebra O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} {J : K → Type}
variable [DecidableEq K]
end Vertical
end
end GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt


