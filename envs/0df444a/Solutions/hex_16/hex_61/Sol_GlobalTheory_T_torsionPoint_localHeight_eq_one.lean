-- Prove2me | solution 1 for GlobalTheory.T.torsionPoint_localHeight_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:08:51.089382+00:00
-- url     : https://prove2.me/submissions/411d3401-f3b0-4f6d-a69d-98136fe1c06c

import Mathlib
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOne
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_91.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOneStatement
import Theorems.hex_1e.hex_ba.Thm_GlobalTheory_EvenTheta_DatumBasic_datum_basic
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_EvenTheta_IsLat_sg_eq_zero
import Theorems.hex_41.hex_50.Thm_GlobalTheory_EvenTheta_IsLat_sg_law
import Theorems.hex_8b.hex_c7.Thm_GlobalTheory_EvenTheta_IsLat_wpF_add_of_mem
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_PadicComplexIso_exists_ringEquiv_extending
import Theorems.hex_ee.hex_f7.Thm_GlobalTheory_T_duplicationFormula_maxNorm_eq_cp_unitDiscriminant
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_T_latticeTranslate_halfPeriod_sigmaStar_pow_eight_mul_eq_one
import Theorems.hex_e4.hex_9e.Thm_GlobalTheory_T_translate_modifiedSigma_two_mul_at_zero
import Theorems.hex_17.hex_3c.Thm_GlobalTheory_ThetaPar_ModelPoint_lamC_neg_div_four
import Theorems.hex_79.hex_45.Thm_GlobalTheory_ThetaPar_ModelPoint_wpD_sq
import Theorems.hex_83.hex_b6.Thm_GlobalTheory_ThetaTransl_cval_norm_periodic
import Theorems.hex_19.hex_59.Thm_GlobalTheory_TorsionHeight_dbl_complex
import Theorems.hex_31.hex_ae.Thm_GlobalTheory_TorsionHeight_lamC_eq
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_TorsionHeight_lattice_torsion_two_mul
import Theorems.hex_b4.hex_54.Thm_GlobalTheory_TorsionHeight_model_polys
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_TorsionHeight_mu_pos
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_TorsionHeight_setup
import Theorems.hex_8a.hex_d1.Thm_GlobalTheory_TorsionHeight_sigmaStarTranslate_zero_ne_zero_off_lattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem eq_one_of_pow_eq {a : ℝ} (ha : 0 < a) {m n : ℕ} (hmn : m < n) (h : a ^ m = a ^ n) : a = 1 := by
  by_contra hne
  exact hmn.ne (pow_right_injective₀ ha hne h)
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_add (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v ω : ℂ) (hv : InRationalLattice g.abelian₂ v) (hω : ω ∈ g.abelian₂) : mu g (v + ω) = mu g v := by
  obtain ⟨hlat, -⟩ := setup D p cc δ g hg
  by_cases hv0 : v ∈ g.abelian₂
  · rw [mu, mu, if_pos (add_mem hv0 hω), if_pos hv0]
  · have h1 : v + ω ∉ g.abelian₂ := fun h => hv0 (by simpa using sub_mem h hω)
    rw [mu, mu, if_neg h1, if_neg hv0, GlobalTheory.ThetaTransl.cval_norm_periodic D p cc δ g hg v ω hv hω]
    congr 3
    rw [xAt, xAt, hlat.wpF_add_of_mem hω]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_double (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (hv0 : v ∉ g.abelian₂) (h2v : 2 * v ∉ g.abelian₂) :
    ‖GlobalTheory.ThetaTransl.cval g (2 * v)‖ ^ 2 * max 1 ‖xAt g (2 * v)‖ =
      (‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖) ^ 4 := by
  obtain ⟨hlat, h2, h3, hdisc, hwp, hU, hok⟩ := setup D p cc δ g hg
  obtain ⟨ι, hι⟩ := GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p g.lam
  have hv2 := lattice_torsion_two_mul hv
  obtain ⟨hP, hD⟩ := hwp v hv hv0
  obtain ⟨hP2, -⟩ := hwp (2 * v) hv2 h2v
  have hdup := GlobalTheory.T.translate_modifiedSigma_two_mul_at_zero g.abelian₂ hlat v hv0
  have hsq := GlobalTheory.ThetaPar.ModelPoint.wpD_sq hlat hv0
  have hdbl := dbl_complex hlat hv0 h2v
  obtain ⟨hε, -⟩ := GlobalTheory.EvenTheta.DatumBasic.datum_basic p g hok hlat h2 h3 hdisc
  obtain ⟨⟨ha1, ha2, ha3, ha4, ha6, hΔ⟩, -⟩ := hok
  have key := GlobalTheory.T.duplicationFormula_maxNorm_eq_cp_unitDiscriminant p g.W ha1 ha2 ha3 ha4 ha6 hΔ (xAt g v)
  set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hεdef
  have hA : lamC g.lam (-(g2 g.abelian₂) / 4) = -(ι (g2 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h2, lamC_eq hι h2]
  have hB : lamC g.lam (-(g3 g.abelian₂) / 4) = -(ι (g3 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h3, lamC_eq hι h3]
  obtain ⟨hψ, hφ⟩ := model_polys g (ι (g2 g.abelian₂)) (ι (g3 g.abelian₂)) (ι (wpF g.abelian₂ v)) hA hB
  have hx : xAt g v = ε ^ 2 * (ι (wpF g.abelian₂ v) - g.C.r) := by
    rw [xAt, lamC_eq hι hP]
  have hx2 : xAt g (2 * v) = ε ^ 2 * (ι (wpF g.abelian₂ (2 * v)) - g.C.r) := by
    rw [xAt, lamC_eq hι hP2]
  have hc : GlobalTheory.ThetaTransl.cval g v = ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0) := by
    rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU v hv)]
  have hc2 : GlobalTheory.ThetaTransl.cval g (2 * v) = -(ι (wpD g.abelian₂ v)) * ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0) ^ 4 := by
    rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU _ hv2), hdup, map_mul, map_neg, map_pow]
  have hsqι := congrArg ι hsq
  have hdblι := congrArg ι hdbl
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_div₀] at hsqι hdblι
  rw [← hx] at hψ hφ
  set P := ι (wpF g.abelian₂ v)
  set P₂ := ι (wpF g.abelian₂ (2 * v))
  set Q := ι (wpD g.abelian₂ v)
  set c := ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0)
  set A := ι (g2 g.abelian₂)
  set B := ι (g3 g.abelian₂)
  set x := xAt g v
  set ψ := 4 * x ^ 3 + g.W.b₂ * x ^ 2 + 2 * g.W.b₄ * x + g.W.b₆
  set φ := x ^ 4 - g.W.b₄ * x ^ 2 - 2 * g.W.b₆ * x - g.W.b₈
  have hxψ : xAt g (2 * v) * ψ = φ := by
    rw [hx2, hψ, hφ]
    linear_combination ε ^ 8 * hdblι
  have hQ : ‖Q‖ ^ 2 = ‖ψ‖ := by
    rw [hψ, norm_mul, norm_pow, hε, one_pow, one_mul, ← norm_pow, hsqι]
  rw [hc2, hc, norm_mul, norm_neg, norm_pow, mul_pow, ← pow_mul, hQ, mul_pow (‖c‖ ^ 2), ← pow_mul, ← key]
  have e1 : ‖ψ‖ * max 1 ‖xAt g (2 * v)‖ = max ‖φ‖ ‖ψ‖ := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, ← norm_mul, mul_comm ψ, hxψ, max_comm]
  calc ‖ψ‖ * ‖c‖ ^ (4 * 2) * max 1 ‖xAt g (2 * v)‖ = ‖c‖ ^ (4 * 2) * (‖ψ‖ * max 1 ‖xAt g (2 * v)‖) := by ring
    _ = _ := by rw [e1]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_two_tors (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (hv0 : v ∉ g.abelian₂) (h2v : 2 * v ∈ g.abelian₂) :
    (‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖) ^ 4 = 1 := by
  obtain ⟨hlat, h2, h3, hdisc, hwp, hU, hok⟩ := setup D p cc δ g hg
  obtain ⟨ι, hι⟩ := GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p g.lam
  obtain ⟨hP, hD⟩ := hwp v hv hv0
  have hdup := GlobalTheory.T.translate_modifiedSigma_two_mul_at_zero g.abelian₂ hlat v hv0
  have hsq := GlobalTheory.ThetaPar.ModelPoint.wpD_sq hlat hv0
  have h8 := GlobalTheory.T.latticeTranslate_halfPeriod_sigmaStar_pow_eight_mul_eq_one g.abelian₂ hlat v hv0 h2v
  have h0 : U1 g.abelian₂ (2 * v) (sgStar g.abelian₂) 0 = 0 := by
    rw [hlat.sg_law h2v 0, (hlat.sg_eq_zero 0).2 (zero_mem _), mul_zero]
  have hD0 : wpD g.abelian₂ v = 0 := by
    rw [h0] at hdup
    have hne := pow_ne_zero 4 (sigmaStarTranslate_zero_ne_zero_off_lattice hlat hv0)
    have : wpD g.abelian₂ v * U1 g.abelian₂ v (sgStar g.abelian₂) 0 ^ 4 = 0 := by linear_combination hdup
    exact (mul_eq_zero.1 this).resolve_right hne
  have hf : 4 * wpF g.abelian₂ v ^ 3 - g2 g.abelian₂ * wpF g.abelian₂ v - g3 g.abelian₂ = 0 := by
    rw [← hsq, hD0]; ring
  obtain ⟨hε, -⟩ := GlobalTheory.EvenTheta.DatumBasic.datum_basic p g hok hlat h2 h3 hdisc
  obtain ⟨⟨ha1, ha2, ha3, ha4, ha6, hΔ⟩, -⟩ := hok
  have key := GlobalTheory.T.duplicationFormula_maxNorm_eq_cp_unitDiscriminant p g.W ha1 ha2 ha3 ha4 ha6 hΔ (xAt g v)
  set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hεdef
  have hA : lamC g.lam (-(g2 g.abelian₂) / 4) = -(ι (g2 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h2, lamC_eq hι h2]
  have hB : lamC g.lam (-(g3 g.abelian₂) / 4) = -(ι (g3 g.abelian₂)) / 4 := by
    rw [GlobalTheory.ThetaPar.ModelPoint.lamC_neg_div_four _ h3, lamC_eq hι h3]
  obtain ⟨hψ, hφ⟩ := model_polys g (ι (g2 g.abelian₂)) (ι (g3 g.abelian₂)) (ι (wpF g.abelian₂ v)) hA hB
  have hx : xAt g v = ε ^ 2 * (ι (wpF g.abelian₂ v) - g.C.r) := by
    rw [xAt, lamC_eq hι hP]
  have hc : GlobalTheory.ThetaTransl.cval g v = ι (U1 g.abelian₂ v (sgStar g.abelian₂) 0) := by
    rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU v hv)]
  have hfι := congrArg ι hf
  have h8ι := congrArg ι h8
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_div₀, map_zero, map_one] at hfι h8ι
  rw [← hx] at hψ hφ
  rw [hfι, mul_zero] at hψ
  rw [hfι, mul_zero, sub_zero] at hφ
  rw [hψ, norm_zero, max_eq_left (norm_nonneg _), hφ] at key
  rw [hc, mul_pow, ← pow_mul, ← key, norm_mul, norm_pow, hε, one_pow, one_mul, ← norm_pow, ← norm_mul, h8ι,
    norm_one]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_two (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) : mu g (2 * v) = mu g v ^ 4 := by
  by_cases hv0 : v ∈ g.abelian₂
  · have h2 : 2 * v ∈ g.abelian₂ := by rw [two_mul]; exact add_mem hv0 hv0
    rw [mu, mu, if_pos h2, if_pos hv0, one_pow]
  by_cases h2v : 2 * v ∈ g.abelian₂
  · rw [mu, mu, if_pos h2v, if_neg hv0, mu_two_tors D p cc δ g hg v hv hv0 h2v]
  · rw [mu, mu, if_neg h2v, if_neg hv0, mu_double D p cc δ g hg v hv hv0 h2v]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem mu_pow_two (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) (k : ℕ) :
    mu g ((2 : ℂ) ^ k * v) = mu g v ^ (4 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : InRationalLattice g.abelian₂ ((2 : ℂ) ^ k * v) := by
      obtain ⟨m, hm, hmv⟩ := hv
      refine ⟨m, hm, ?_⟩
      rw [show (m : ℂ) * ((2 : ℂ) ^ k * v) = ((2 ^ k : ℕ) : ℤ) • ((m : ℂ) * v) by push_cast; ring]
      exact zsmul_mem hmv _
    rw [pow_succ, mul_comm ((2 : ℂ) ^ k) 2, mul_assoc, mu_two D p cc δ g hg _ hk, ih, ← pow_mul, pow_succ]
end GlobalTheory.TorsionHeight
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionHeight
theorem height_one : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p),
    GL3Theta.At D cc δ g → ∀ v : ℂ, InRationalLattice g.abelian₂ v → v ∉ g.abelian₂ →
      ‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖ = 1 := by
  intro D p _ cc δ g hg v hv hv0
  obtain ⟨m, hm, hmv⟩ := hv
  have hv' : InRationalLattice g.abelian₂ v := ⟨m, hm, hmv⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (2 : ZMod m) ^ k)
  have step : ∀ a b : ℕ, a < b → (2 : ZMod m) ^ a = (2 : ZMod m) ^ b → mu g v = 1 := by
    intro a b hlt hpow
    have hdvd : (m : ℤ) ∣ 2 ^ b - 2 ^ a := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have hmem : (2 : ℂ) ^ b * v = (2 : ℂ) ^ a * v + c • ((m : ℂ) * v) := by
      have hc' : ((2 : ℂ) ^ b - 2 ^ a) = (m : ℂ) * c := by exact_mod_cast hc
      rw [zsmul_eq_mul]
      linear_combination v * hc'
    have hva : InRationalLattice g.abelian₂ ((2 : ℂ) ^ a * v) := by
      refine ⟨m, hm, ?_⟩
      rw [show (m : ℂ) * ((2 : ℂ) ^ a * v) = ((2 ^ a : ℕ) : ℤ) • ((m : ℂ) * v) by push_cast; ring]
      exact zsmul_mem hmv _
    have h1 := mu_add D p cc δ g hg _ _ hva (zsmul_mem hmv c)
    rw [← hmem, mu_pow_two D p cc δ g hg v hv', mu_pow_two D p cc δ g hg v hv'] at h1
    exact eq_one_of_pow_eq (mu_pos D p cc δ g hg v hv')
      (Nat.pow_lt_pow_right (by norm_num) hlt) h1.symm
  have h : mu g v = 1 := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact step a b hlt he
    · exact step b a hlt he.symm
  rwa [mu, if_neg hv0] at h
end GlobalTheory.TorsionHeight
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p), GL3Theta.At D cc δ g → ∀ v : ℂ, InRationalLattice g.abelian₂ v → v ∉ g.abelian₂ → ‖GlobalTheory.ThetaTransl.cval g v‖ ^ 2 * max 1 ‖xAt g v‖ = 1 := by
  first | exact @GlobalTheory.TorsionHeight.height_one | exact GlobalTheory.TorsionHeight.height_one | (intros; apply GlobalTheory.TorsionHeight.height_one <;> assumption)
