-- Prove2me | solution 1 for ResPCDegreeSize.Main.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:49.753654+00:00
-- url     : https://prove2.me/submissions/ce9aa6a7-b7e9-498d-8435-0e49a64deb00

import Mathlib
import Definitions.hex_db.hex_60.Def_ResPCDegreeSize_Main_PolynomialCalculus
import Definitions.hex_15.hex_34.Def_ResPCDegreeSize_Main_RankMaps
import Theorems.hex_64.hex_16.Thm_ResPCDegreeSize_Main_corollary_3_5
import Theorems.hex_1c.hex_72.Thm_ResPCDegreeSize_Main_equation_13
import Theorems.hex_c3.hex_c8.Thm_ResPCDegreeSize_Main_fact_2_1
open MvPolynomial
open ResPCDegreeSize.Main

namespace ResPCDegreeSize.AuxL42

theorem deriv_mono {n p : ℕ} {Q Q' : Set (Poly n p)} {D D' : ℕ} (hQ : Q ⊆ Q') (hD : D ≤ D')
    {f : Poly n p} (h : PCDerivable Q D f) : PCDerivable Q' D' f := by
  induction h with
  | ax hf hd => exact .ax (hQ hf) (hd.trans hD)
  | zero => exact .zero
  | lin a b _ _ ih1 ih2 => exact .lin a b ih1 ih2
  | mulX i _ hd ih => exact .mulX i ih (hd.trans hD)

theorem mul_mem' {n p : ℕ} [Fact p.Prime] {Q : Set (Poly n p)} {D : ℕ} {f : Poly n p}
    (g : Poly n p) (hf : f ∈ CD Q D) (h : f.totalDegree + g.totalDegree ≤ D) :
    f * g ∈ CD Q D :=
  (fact_2_1 Q D).2 f g hf h

theorem frob_mem {n p d D : ℕ} [Fact p.Prime] {Q : Set (Poly n p)} (hQ : boolAxioms n p ⊆ Q)
    (g : Poly n p) (hg : g.totalDegree ≤ d) (hD : p * d ≤ D) : g ^ p - g ∈ CD Q D :=
  deriv_mono hQ hD (equation_13 g hg)

theorem deg_frob {n p d : ℕ} [Fact p.Prime] (g : Poly n p) (hg : g.totalDegree ≤ d) :
    (g ^ p - g).totalDegree ≤ p * d := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans ?_) ?_)
  · exact Nat.mul_le_mul_left _ hg
  · calc g.totalDegree ≤ d := hg
      _ = 1 * d := (one_mul d).symm
      _ ≤ p * d := Nat.mul_le_mul_right _ hp1

theorem mem_ker_errorMap {n p s : ℕ} (Q : Set (Poly n p)) (D : ℕ) (g : Fin s → Poly n p)
    (P : Poly n p) (k : ℕ) (f : V n p k) :
    f ∈ LinearMap.ker (errorMap Q D g P k) ↔ ∀ i, P * g i * (f : Poly n p) ∈ CD Q D := by
  simp [errorMap, mulMap, LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero, mul_assoc]

theorem mem_ker_pi {n p s t : ℕ} (Q : Set (Poly n p)) (D : ℕ) (g : Fin s → Poly n p)
    (h : Fin t → Poly n p) (k : ℕ) (f : V n p k) :
    f ∈ LinearMap.ker (LinearMap.pi (multMaps Q D g h k)) ↔
      ∀ i α, g i * h α * (f : Poly n p) ∈ CD Q D := by
  simp [multMaps, mulMap, LinearMap.mem_ker, funext_iff, Submodule.Quotient.mk_eq_zero, mul_assoc]

theorem finrank_range_eq_of_ker_eq {R M N₁ N₂ : Type*} [Field R] [AddCommGroup M] [Module R M]
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (f₁ : M →ₗ[R] N₁) (f₂ : M →ₗ[R] N₂) (h : LinearMap.ker f₁ = LinearMap.ker f₂) :
    Module.finrank R (LinearMap.range f₁) = Module.finrank R (LinearMap.range f₂) :=
  LinearEquiv.finrank_eq ((f₁.quotKerEquivRange.symm.trans
    (Submodule.quotEquivOfEq _ _ h)).trans f₂.quotKerEquivRange)

/-- Rank inequality: if `ker T ≤ ker T'` and the image of `μ` lies in `ker T'`, then
`rank T' + rank (T ∘ μ) ≤ rank T`; stated with `N` having range inside `range (T ∘ (ker T').subtype)`. -/
theorem rank_ineq {R M U W W' : Type*} [Field R] [AddCommGroup M] [Module R M]
    [FiniteDimensional R M] [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    (T : M →ₗ[R] W) (T' : M →ₗ[R] W') (N : U →ₗ[R] W)
    (hle : LinearMap.ker T ≤ LinearMap.ker T')
    (hN : LinearMap.range N ≤ LinearMap.range (T ∘ₗ (LinearMap.ker T').subtype)) :
    Module.finrank R (LinearMap.range T') + Module.finrank R (LinearMap.range N) ≤
      Module.finrank R (LinearMap.range T) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker T
  have e2 := LinearMap.finrank_range_add_finrank_ker T'
  have e3 := LinearMap.finrank_range_add_finrank_ker (T ∘ₗ (LinearMap.ker T').subtype)
  have e4 : Module.finrank R (LinearMap.ker (T ∘ₗ (LinearMap.ker T').subtype)) =
      Module.finrank R (LinearMap.ker T) := by
    rw [LinearMap.ker_comp]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
  have e5 := Submodule.finrank_mono hN
  omega

end ResPCDegreeSize.AuxL42

open ResPCDegreeSize.AuxL42

theorem solution {n p s d a D K : ℕ} [Fact p.Prime]
    (Q : Set (Poly n p)) (hQ : boolAxioms n p ⊆ Q)
    (g : Fin s → Poly n p) (hg : ∀ i, (g i).totalDegree ≤ d)
    (P : Poly n p) (hP : P.totalDegree ≤ a) (hK : d ≤ K) (hD : a + K + p * d ≤ D) :
    ∃ q ∈ Submodule.span (ZMod p) (Set.range g),
      (cRank Q D g (P * (1 - q ^ (p - 1))) K : ℝ) ≤
        (cRank Q D g P K : ℝ) - (1 - 1 / (p : ℝ)) * (cRank Q D g P (K - d) : ℝ) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨p1, hp1'⟩ : ∃ p1, p = p1 + 1 := ⟨p - 1, by omega⟩
  have hpd : (p - 1) * d + d = p * d := by
    rw [hp1', Nat.add_sub_cancel, add_mul, one_mul]
  obtain ⟨pd, hpdv⟩ : ∃ pd, pd = p * d := ⟨_, rfl⟩
  rw [← hpdv] at hD hpd
  have hdpd : d ≤ pd := by omega
  -- the maps of Corollary 3.5
  let h : Fin s → Poly n p := fun α => P * g α
  have hh : ∀ α, (h α).totalDegree ≤ a + d := fun α =>
    (totalDegree_mul _ _).trans (add_le_add hP (hg α))
  obtain ⟨-, c, hc⟩ := corollary_3_5 (a := d) (b := a + d) (k := K - d) (D := D) Q hQ g h hg hh
    (by rw [← hpdv]; omega)
  let q : Poly n p := ∑ i, c i • g i
  have hqspan : q ∈ Submodule.span (ZMod p) (Set.range g) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hqdeg : q.totalDegree ≤ d := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_smul_le _ _).trans (hg i)
  refine ⟨q, hqspan, ?_⟩
  -- Step A: rank of the stacked map is c_P(K-d)
  have hkerA : LinearMap.ker (LinearMap.pi (multMaps Q D g h (K - d))) =
      LinearMap.ker (errorMap Q D g P (K - d)) := by
    ext f
    rw [mem_ker_pi, mem_ker_errorMap]
    have hfdeg : (f : Poly n p).totalDegree ≤ K - d := (mem_restrictTotalDegree _ _ _).mp f.2
    constructor
    · intro H i
      have h2 := H i i
      -- P g_i^2 f ∈ CD  ⇒  P g_i^p f ∈ CD
      have hPgf : (P * (f : Poly n p)).totalDegree ≤ a + (K - d) :=
        (totalDegree_mul _ _).trans (add_le_add hP hfdeg)
      have h3 : P * g i ^ p * (f : Poly n p) ∈ CD Q D := by
        have := mul_mem' (g i ^ (p - 1 - 1)) h2 (by
          refine le_trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_mul _ _).trans (add_le_add (hg i) (hh i))) hfdeg))
            (totalDegree_pow _ _)) ?_
          have : (p - 1 - 1) * (g i).totalDegree ≤ (p - 1 - 1) * d :=
            Nat.mul_le_mul_left _ (hg i)
          have h' : (p - 1 - 1) * d + d ≤ pd := by
            rw [← hpd]
            have : p - 1 - 1 ≤ p - 1 := Nat.sub_le _ _
            have := Nat.mul_le_mul_right d this
            omega
          omega)
        have heq : g i * h i * (f : Poly n p) * g i ^ (p - 1 - 1) =
            P * g i ^ p * (f : Poly n p) := by
          rcases p1 with _ | p2
          · exfalso; have := (Fact.out : p.Prime).two_le; omega
          · subst hp1'
            simp only [h, Nat.add_sub_cancel]
            ring
        rwa [heq] at this
      have h4 : (g i ^ p - g i) * (P * (f : Poly n p)) ∈ CD Q D :=
        mul_mem' _ (frob_mem hQ (g i) (hg i) (by rw [← hpdv]; omega))
          (by have := deg_frob (g i) (hg i); rw [← hpdv] at this; omega)
      have := Submodule.sub_mem _ h3 h4
      convert this using 1
      ring
    · intro H i α
      have := mul_mem' (g i) (H α) (by
        refine le_trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add
          ((totalDegree_mul _ _).trans (add_le_add hP (hg α))) hfdeg)) (hg i)) ?_
        omega)
      convert this using 1
      simp only [h]; ring
  have hA : Module.finrank (ZMod p) (LinearMap.range (LinearMap.pi (multMaps Q D g h (K - d)))) =
      cRank Q D g P (K - d) :=
    finrank_range_eq_of_ker_eq _ _ hkerA
  -- Step B: the rank inequality
  set T := errorMap Q D g P K with hT
  set T' := errorMap Q D g (P * (1 - q ^ (p - 1))) K with hT'
  set N := ∑ i, c i • multMaps Q D g h (K - d) i with hNdef
  have hdeg1 : (1 - q ^ (p - 1)).totalDegree ≤ (p - 1) * d := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hqdeg)
  have hle : LinearMap.ker T ≤ LinearMap.ker T' := by
    intro f hf
    rw [hT, mem_ker_errorMap] at hf
    rw [hT', mem_ker_errorMap]
    intro i
    have hfdeg : (f : Poly n p).totalDegree ≤ K := (mem_restrictTotalDegree _ _ _).mp f.2
    have := mul_mem' (1 - q ^ (p - 1)) (hf i) (by
      refine le_trans (add_le_add ((totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_mul _ _).trans (add_le_add hP (hg i))) hfdeg)) hdeg1) ?_
      omega)
    convert this using 1
    ring
  have hqf : ∀ f : V n p (K - d), q * (f : Poly n p) ∈ V n p K := by
    intro f
    rw [mem_restrictTotalDegree]
    have hfdeg : (f : Poly n p).totalDegree ≤ K - d := (mem_restrictTotalDegree _ _ _).mp f.2
    exact (totalDegree_mul _ _).trans (by omega)
  have hqfK : ∀ f : V n p (K - d), (⟨q * (f : Poly n p), hqf f⟩ : V n p K) ∈ LinearMap.ker T' := by
    intro f
    rw [hT', mem_ker_errorMap]
    intro i
    have hfdeg : (f : Poly n p).totalDegree ≤ K - d := (mem_restrictTotalDegree _ _ _).mp f.2
    have h4 : (q ^ p - q) * (P * g i * (f : Poly n p)) ∈ CD Q D :=
      mul_mem' _ (frob_mem hQ q hqdeg (by rw [← hpdv]; omega))
        (by
          have h5 := deg_frob q hqdeg
          rw [← hpdv] at h5
          refine le_trans (add_le_add h5 ((totalDegree_mul _ _).trans (add_le_add
            ((totalDegree_mul _ _).trans (add_le_add hP (hg i))) hfdeg))) ?_
          omega)
    have hqp : q ^ p = q ^ (p - 1) * q := by rw [← pow_succ]; congr 1; omega
    have := Submodule.neg_mem _ h4
    convert this using 1
    simp only []
    rw [hqp]; ring
  have hN : LinearMap.range N ≤ LinearMap.range (T ∘ₗ (LinearMap.ker T').subtype) := by
    rintro y ⟨f, rfl⟩
    refine ⟨⟨⟨q * (f : Poly n p), hqf f⟩, hqfK f⟩, ?_⟩
    funext α
    simp only [N, hT, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, errorMap, mulMap, multMaps,
      LinearMap.pi_apply, Pi.smul_apply, Submodule.mkQ_apply,
      LinearMap.mulLeft_apply]
    simp_rw [← Submodule.Quotient.mk_smul, ← Submodule.mkQ_apply, ← map_sum]
    congr 1
    simp only [q, h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_C_mul, smul_eq_C_mul]
    ring
  have hR := rank_ineq T T' N hle hN
  have hR' : (Module.finrank (ZMod p) (LinearMap.range T') : ℝ) +
      Module.finrank (ZMod p) (LinearMap.range N) ≤
      Module.finrank (ZMod p) (LinearMap.range T) := by exact_mod_cast hR
  rw [hA] at hc
  show (Module.finrank (ZMod p) (LinearMap.range T') : ℝ) ≤
    (Module.finrank (ZMod p) (LinearMap.range T) : ℝ) - (1 - 1 / (p : ℝ)) * (cRank Q D g P (K - d) : ℝ)
  linarith
