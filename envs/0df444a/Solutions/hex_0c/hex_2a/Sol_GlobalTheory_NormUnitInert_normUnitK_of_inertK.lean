-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.normUnitK_of_inertK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:57:34.416051+00:00
-- url     : https://prove2.me/submissions/fecfa121-bf48-4de7-9603-a943393787fe

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_54.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_lam_int
import Theorems.hex_dc.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_norm_nat_coprime
import Theorems.hex_c0.hex_15.Thm_GlobalTheory_NormUnitInert_Arith_goal_of_cnd
import Theorems.hex_09.hex_a6.Thm_GlobalTheory_NormUnitInert_Arith_mem_comap_integers_fractionalIdeal_iff
import Theorems.hex_4a.hex_bb.Thm_GlobalTheory_NormUnitInert_conj_sigmaOf
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_NormUnitInert_frobOut_of_inertK
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_NormUnitInert_lamC_of_mem
import Theorems.hex_2c.hex_7c.Thm_GlobalTheory_NormUnitInert_nPsi_conj
import Theorems.hex_0a.hex_0b.Thm_GlobalTheory_NormUnitInert_nPsi_inv
import Theorems.hex_a4.hex_82.Thm_GlobalTheory_NormUnitInert_prod_embT
import Theorems.hex_b0.hex_d6.Thm_P2M_GlobalTheory_NormUnitInert_conj_eq__d979b0e7bdf6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
end
end
section
noncomputable section
section arith
open NumberField IsLocalization
open scoped nonZeroDivisors
namespace GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
section main
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
theorem idealDescent_conjInvariant_of_inverse (hb : ∀ x, x ∈ 𝔟 ↔ c x ∈ 𝔞) (hab : 𝔞 * 𝔟 = 1) :
    Cnd c 𝔞 (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) := by
  have hba : 𝔟 * 𝔞 = 1 := by rw [mul_comm]; exact hab

  have hint : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b ∈ (1 : Submodule (𝓞 K) K) := fun a ha b hb' => by
    rw [← hab]; exact Submodule.mul_mem_mul ha hb'
  refine ⟨?_, le_antisymm ?_ ?_⟩
  ·
    have hb0 : 𝔟 ≠ ⊥ := by
      rintro rfl
      rw [Submodule.mul_bot] at hab
      have h1 : (1 : K) ∈ (1 : Submodule (𝓞 K) K) := Submodule.one_le.mp le_rfl
      rw [← hab, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    obtain ⟨b, hbm, hb0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
    obtain ⟨⟨z, d⟩, hz⟩ := IsLocalization.surj (𝓞 K)⁰ b
    simp only at hz
    intro hbot
    have hzmem : z ∈ Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟 := by
      rw [mem_comap_integers_fractionalIdeal_iff]
      have : (z : K) = (d : 𝓞 K) • b := by
        rw [Algebra.smul_def, mul_comm]; exact hz.symm
      rw [this]; exact 𝔟.smul_mem _ hbm
    rw [hbot, Ideal.mem_bot] at hzmem
    subst hzmem
    have hd0 : algebraMap (𝓞 K) K (d : 𝓞 K) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    rw [map_zero] at hz
    exact hb0' ((mul_eq_zero.mp hz).resolve_right hd0)
  · rw [Submodule.mul_le]
    intro m hm n hn
    obtain ⟨y, hy, rfl⟩ := (mem_coeSubmodule _ _).1 hm
    have hyn : algebraMap (𝓞 K) K y * n ∈ (1 : Submodule (𝓞 K) K) := by
      rw [mul_comm]; exact hint n hn _ hy
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp hyn
    refine (mem_coeSubmodule _ _).2 ⟨z, ?_, hz⟩
    refine (Ideal.mem_map_of_equiv (RingOfIntegers.mapRingEquiv c) z).2
      ⟨(RingOfIntegers.mapRingEquiv c).symm z, ?_, (RingOfIntegers.mapRingEquiv c).apply_symm_apply z⟩
    rw [mem_comap_integers_fractionalIdeal_iff, hb, RingOfIntegers.mapRingEquiv_symm_apply, RingEquiv.apply_symm_apply]
    change algebraMap (𝓞 K) K z ∈ 𝔞
    rw [hz, ← Algebra.smul_def]
    exact 𝔞.smul_mem y hn
  · intro m hm
    obtain ⟨z, hz, rfl⟩ := (mem_coeSubmodule _ _).1 hm
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_of_equiv (RingOfIntegers.mapRingEquiv c) z).1 hz
    have hwa : c (w : K) ∈ 𝔞 := (hb _).1 ((mem_comap_integers_fractionalIdeal_iff w).1 hw)
    have hzK : algebraMap (𝓞 K) K (RingOfIntegers.mapRingEquiv c w) = c (w : K) := rfl
    rw [hzK]
    set z' : 𝓞 K := RingOfIntegers.mapRingEquiv c w with hz'
    have hz'K : (z' : K) = c (w : K) := rfl

    have hsp : Submodule.span (𝓞 K) {(z' : K)} * 𝔟 ≤ coeSubmodule K (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) := by
      rw [Submodule.mul_le]
      intro u hu n hn
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ r ?_
      obtain ⟨q, hq⟩ := Submodule.mem_one.mp (hint _ (hz'K ▸ hwa) n hn)
      refine (mem_coeSubmodule _ _).2 ⟨q, ?_, hq⟩
      rw [mem_comap_integers_fractionalIdeal_iff]
      change algebraMap (𝓞 K) K q ∈ 𝔟
      rw [hq, ← Algebra.smul_def]
      exact 𝔟.smul_mem z' hn
    have h1 : (1 : K) ∈ 𝔟 * 𝔞 := by rw [hba]; exact Submodule.one_le.mp le_rfl
    have hmem : (z' : K) * 1 ∈ Submodule.span (𝓞 K) {(z' : K)} * (𝔟 * 𝔞) :=
      Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) h1
    rw [mul_one, ← mul_assoc] at hmem
    rw [← hz'K]
    have hle : Submodule.span (𝓞 K) {(z' : K)} * 𝔟 * 𝔞 ≤
        coeSubmodule K (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) * 𝔞 := by
      rw [Submodule.mul_le]
      intro u hu a ha
      exact Submodule.mul_mem_mul (hsp hu) ha
    exact hle hmem
end main
end GlobalTheory.NormUnitInert.Arith
end arith
end
end
section
noncomputable section
section arith
open NumberField IsLocalization
open scoped nonZeroDivisors
namespace GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
section main
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
theorem fractionalIdealUnitAtPrime_of_conj_inverse (hst : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → ((p : ℕ) : 𝓞 K) ∈ P →
      P.map (RingOfIntegers.mapRingEquiv c) = P)
    (hb : ∀ x, x ∈ 𝔟 ↔ c x ∈ 𝔞) (hab : 𝔞 * 𝔟 = 1) : Goal p 𝔞 :=
  goal_of_cnd hst _ _ rfl (idealDescent_conjInvariant_of_inverse hb hab)
end main
end GlobalTheory.NormUnitInert.Arith
end arith
end
end
section
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section nu
variable {D : D7}
theorem sigmaOf_mul' (g h : D.R.GG) : D.host.sigmaOf (g * h) = D.host.sigmaOf g * D.host.sigmaOf h :=
  map_mul (D.host.gal).symm g h
end nu
end GlobalTheory.NormUnitInert
end
end
section
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section nu
variable {D : D7}
theorem conj_conj' (x : D.host.E) : D.host.conj (D.host.conj x) = x := by
  rw [conj_eq']
  change (D.host.sigmaOf (D.R.cc) * D.host.sigmaOf (D.R.cc)) x = x
  rw [← sigmaOf_mul']
  have : D.R.cc * D.R.cc = 1 := by
    exact Prod.ext (by change c0 * c0 = 1; decide) (mul_one _)
  rw [this, show D.host.sigmaOf 1 = 1 from map_one (D.host.gal).symm]
  rfl
end nu
end GlobalTheory.NormUnitInert
end
end
section
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section nu
variable {D : D7}
theorem normUnitK_of_frobOut {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (hF : FrobOut D p) :
    NormUnitK D p lam := by
  intro z hz
  obtain ⟨g, hg, hst⟩ := hF
  set y := nPsi D z with hy
  have hyc : y * D.host.conj y = 1 := nPsi_conj hz
  have hy0 : y ≠ 0 := by rintro h; rw [h, zero_mul] at hyc; exact zero_ne_one hyc

  have hρ : (D.R.cc)⁻¹ * g ∈ D.R.Psi := by
    rw [Formalism.HC.Frame.mem_Psi_iff] at hg ⊢
    have h1 : ((D.R.cc)⁻¹ * g).1.2 = (D.R.cc).1.2⁻¹ * g.1.2 := rfl
    have h2 : (D.R.cc).1.2 = -1 := rfl
    rw [h1, h2]
    rcases Int.units_eq_one_or g.1.2 with h | h
    · exact absurd h hg
    · rw [h]; decide
  have hgy : D.host.sigmaOf g y = D.host.conj y := by
    have : g = D.R.cc * ((D.R.cc)⁻¹ * g) := by rw [mul_inv_cancel_left]
    rw [this, sigmaOf_mul', AlgEquiv.mul_apply, nPsi_inv hρ, ← conj_eq']
  have hgcy : D.host.sigmaOf g (D.host.conj y) = y := by
    rw [← conj_sigmaOf, hgy, conj_conj']

  set c : D.host.E ≃+* D.host.E := (D.host.sigmaOf g : D.host.E ≃+* D.host.E) with hc
  have hcx : ∀ x, c x = D.host.sigmaOf g x := fun x => rfl
  have hb : ∀ x, x ∈ Submodule.span (𝓞 D.host.E) {D.host.conj y} ↔ c x ∈ Submodule.span (𝓞 D.host.E) {y} := by
    intro x
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨RingOfIntegers.mapRingEquiv c r, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcx (D.host.conj y), hgcy]
      rfl
    · rintro ⟨r, hr⟩
      refine ⟨(RingOfIntegers.mapRingEquiv c).symm r, c.injective ?_⟩
      rw [Algebra.smul_def, map_mul, hcx (D.host.conj y), hgcy, ← hr, Algebra.smul_def]
      congr 1
      change c (c.symm (r : D.host.E)) = (r : D.host.E)
      exact c.apply_symm_apply _
  have hab : Submodule.span (𝓞 D.host.E) {y} * Submodule.span (𝓞 D.host.E) {D.host.conj y} = 1 := by
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, hyc, ← Submodule.one_eq_span]
  obtain ⟨s, hs, h1, h2⟩ := Arith.fractionalIdealUnitAtPrime_of_conj_inverse (c := c) (p := p) hst hb hab
  have hA : (s : D.host.E) * y ∈ (1 : TaylorLogMetric.IdE D) := h1 y (Submodule.mem_span_singleton_self y)
  have hB : (s : D.host.E) * D.host.conj y ∈ (1 : TaylorLogMetric.IdE D) := by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h2
    rw [← hr, Algebra.smul_def, mul_assoc, hyc, mul_one]
    exact Submodule.mem_one.mpr ⟨r, rfl⟩
  let τ₁ : D.what₂.Tau := D.eTau.symm 1
  have hemb : ∀ x, TaylorLogMetric.embT D τ₁ x = D.host.φ₀ (D.host.sigmaOf (D.eTau τ₁ : D.R.GG) x) := fun x => rfl
  have hτ₁ : (D.eTau τ₁ : D.R.GG) = 1 := by simp [τ₁]
  have hn : ‖(s : ℂ_[p])‖ = 1 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_nat_coprime p hs
  have hprod : lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y)) *
      lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * D.host.conj y)) = (s : ℂ_[p]) ^ 2 := by
    rw [← map_mul, ← map_mul]
    have e : (s : D.host.E) * y * ((s : D.host.E) * D.host.conj y) = (s : D.host.E) ^ 2 := by
      rw [show (s : D.host.E) * y * ((s : D.host.E) * D.host.conj y) = (s : D.host.E) ^ 2 * (y * D.host.conj y) by ring,
        hyc, mul_one]
    rw [e, map_pow, map_pow, map_natCast, map_natCast]
  have a1 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_lam_int lam τ₁ hA
  have b1 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.norm_lam_int lam τ₁ hB
  have hnorm : ‖lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y))‖ *
      ‖lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * D.host.conj y))‖ = 1 := by
    rw [← norm_mul, hprod, norm_pow, hn, one_pow]
  have hA1 : ‖lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y))‖ = 1 := by
    have n0 := norm_nonneg (lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * y)))
    have n1 := norm_nonneg (lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.embQ τ₁ ((s : D.host.E) * D.host.conj y)))
    nlinarith
  simp only [map_mul, map_natCast, norm_mul, hn, one_mul] at hA1

  have hP : ∏ τ : D.what₂.Tau, TaylorLogMetric.embT D τ z = TaylorLogMetric.embT D τ₁ y := by
    rw [prod_embT, hemb, nPsi_inv (D.eTau τ₁).2]
  rw [hP, lamC_of_mem lam (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.emb_mem τ₁ y)]
  exact hA1
end nu
end GlobalTheory.NormUnitInert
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
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
variable {D : D7}
theorem solution {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (hp2 : p ≠ 2)
    (hI : Formalism.MainNotions.GL3Theta.InertK D p) : NormUnitK D p lam := by
  exact normUnitK_of_frobOut lam (frobOut_of_inertK hp2 hI)
