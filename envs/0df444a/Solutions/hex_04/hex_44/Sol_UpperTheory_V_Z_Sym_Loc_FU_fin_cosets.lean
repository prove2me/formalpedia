-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.FU.fin_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:25:25.882676+00:00
-- url     : https://prove2.me/submissions/d2ff1701-7a53-4a48-ac66-3797c7d7df39

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Definitions.hex_7a.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_SqrtO
import Definitions.hex_11.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ScalingExistence_ExistsScale
import Theorems.hex_d3.hex_67.Thm_UpperTheory_V_Z_Sym_Loc_descent
import Theorems.hex_80.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_finite_quot_span
import Theorems.hex_2a.hex_e4.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star_quad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open QuadraticAlgebra UpperTheory.V.Z.Sym
namespace UpperTheory.V.Z.Sym.Loc.FU
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
private theorem intL_fg (h : IsLoc O Δ) : (Subalgebra.toSubmodule (integralClosure O (Lsq K Δ))).FG := by
  classical
  obtain ⟨u, t, ht, hΔ⟩ := h.even
  have hd : Δ * t⁻¹ ^ 2 = algebraMap O K u := by
    rw [hΔ]
    field_simp
  refine ⟨({(⟨1, 0⟩ : Lsq K Δ), (⟨0, t⁻¹⟩ : Lsq K Δ)} : Finset (Lsq K Δ)), ?_⟩
  ext x
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair, Subalgebra.mem_toSubmodule,
    mem_integralClosure_iff]
  have key := (descent O K Δ h t⁻¹ u hd x).1
  change _ ↔ IsInt O x
  rw [key]
  constructor
  · rintro ⟨c, d, rfl⟩
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.im_smul]
    refine ⟨⟨c, by simp [Algebra.smul_def]⟩, d, by simp [Algebra.smul_def]; ring⟩
  · rintro ⟨⟨c, hc⟩, d, hd'⟩
    refine ⟨c, d, ?_⟩
    ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul]
      simp [Algebra.smul_def, hc]
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul]
      simp [Algebra.smul_def, hd']
      ring
private theorem star_smul_lsq (c : O) (y : Lsq K Δ) : star (c • y) = c • star y := by
  ext <;> simp [smul_neg]
private theorem eq_of_smul_eq_smul_of_ne_zero (h : IsLoc O Δ) {N : O} (hN : N ≠ 0) {v w : Lsq K Δ}
    (hvw : N • v = N • w) : v = w := by
  haveI := h.frac
  have hNK : algebraMap O K N ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective O K)]
    exact hN
  rw [← algebraMap_smul K N v, ← algebraMap_smul K N w] at hvw
  exact smul_right_injective (Lsq K Δ) hNK hvw
end UpperTheory.V.Z.Sym.Loc.FU
end

set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.FU
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.FU
theorem _root_.solution (h : IsLoc O Δ) {N : O} (hN : N ≠ 0) :
    ∃ s : Finset (U3 Δ), ∀ x : U3 Δ, (∀ i j, IsIntegral O (N • (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j)) →
      ∃ x' ∈ s, ∃ k ∈ KU O Δ, x = x' * k := by
  classical
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (intL_fg h)
  have hmem : ∀ v : Lsq K Δ, v ∈ Submodule.span O (Set.range g) ↔ IsIntegral O v := by
    intro v
    rw [hg, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
  have hgi : ∀ k, IsIntegral O (g k) := fun k => (hmem _).1 (Submodule.subset_span ⟨k, rfl⟩)
  have hrep : ∀ v : Lsq K Δ, IsIntegral O v → ∃ c : Fin r → O, ∑ k, c k • g k = v := by
    intro v hv
    exact (Submodule.mem_span_range_iff_exists_fun O).1 ((hmem v).2 hv)
  choose! coef hcoef using hrep
  haveI : Finite (O ⧸ Ideal.span {N ^ 2}) := finite_quot_span h (pow_ne_zero 2 hN)
  let code : U3 Δ → Fin 3 → Fin 3 → Fin r → O ⧸ Ideal.span {N ^ 2} := fun x i j k =>
    Ideal.Quotient.mk _ (coef (N • (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j) k)
  let P : U3 Δ → Prop := fun x =>
    ∀ i j, IsIntegral O (N • (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j)
  have hC : (code '' {x | P x}).Finite := Set.toFinite _
  have hex : ∀ c ∈ code '' {x | P x}, ∃ x, P x ∧ code x = c := fun c hc => hc
  choose! rep hrep' using hex
  refine ⟨(hC.image rep).toFinset, ?_⟩
  intro x hx
  have hcx : code x ∈ code '' {x | P x} := ⟨x, hx, rfl⟩
  obtain ⟨hPx', hcode⟩ := hrep' (code x) hcx
  refine ⟨rep (code x), (Set.Finite.mem_toFinset _).2 ⟨code x, hcx, rfl⟩, (rep (code x))⁻¹ * x, ?_,
    (mul_inv_cancel_left _ _).symm⟩
  set x' := rep (code x) with hx'
  have hdiff : ∀ l j, ∃ w : Lsq K Δ, IsIntegral O w ∧
      (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l j
        = (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l j + N • w := by
    intro l j
    have hc1 := hcoef _ (hx l j)
    have hc2 := hcoef _ (hPx' l j)
    have hd : ∀ k, ∃ d : O, coef (N • (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l j) k
        - coef (N • (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l j) k = N ^ 2 * d := by
      intro k
      have e1 := congrFun (congrFun (congrFun hcode l) j) k
      have e2 : coef (N • (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l j) k
          - coef (N • (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l j) k ∈ Ideal.span {N ^ 2} := by
        rw [← Ideal.Quotient.eq]
        exact e1.symm
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 e2
      exact ⟨d, by rw [← hd, mul_comm]⟩
    choose d hd using hd
    refine ⟨∑ k, d k • g k, ?_, ?_⟩
    · rw [← mem_integralClosure_iff]
      exact Subalgebra.sum_mem _ fun k _ =>
        Subalgebra.smul_mem _ ((mem_integralClosure_iff _ _).2 (hgi k)) _
    · rw [← sub_eq_iff_eq_add']
      apply eq_of_smul_eq_smul_of_ne_zero h hN
      rw [smul_sub, ← hc1, ← hc2, ← Finset.sum_sub_distrib, Finset.smul_sum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul, hd k, smul_smul, smul_smul, pow_two]
  choose W hWi hW using hdiff
  have hstar : star (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ))
      = 1 := congrArg Subtype.val (inv_mul_cancel x')
  have hent : ∀ i j, IsIntegral O
      (((x'⁻¹ * x : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j) := by
    intro i j
    have e : ((x'⁻¹ * x : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j
        = (1 : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) i j
          + ∑ l, star (N • (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) l i) * W l j := by
      rw [← hstar]
      change (star (x' : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) * (x : Matrix (Fin 3) (Fin 3) (Lsq K Δ))) i j = _
      simp only [Matrix.mul_apply, Matrix.star_apply, hW, mul_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_smul_lsq, smul_mul_assoc, mul_smul_comm]
    rw [e, ← mem_integralClosure_iff]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_)
    · rw [Matrix.one_apply]
      split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · exact (mem_integralClosure_iff _ _).2 (isIntegral_star_quad (hPx' l i))
    · exact (mem_integralClosure_iff _ _).2 (hWi l j)
  intro i j
  exact ⟨hent i j, isIntegral_star_quad (hent i j)⟩
end UpperTheory.V.Z.Sym.Loc.FU
