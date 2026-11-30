-- Prove2me | Definitions.hex_16.hex_83.Def_RLT136_LibC
-- name    : RLT136_LibC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T05:58:30.003134+00:00
-- url     : https://prove2.me/theorems/16837799-9f4b-59ae-9418-3ac0f42ba232
-- title:
--   Eichler level order library (RLT136 part C)
-- statement:
--   Supporting library proving that the level-$n$ order
--
--   $$
--   \mathcal O_n=\{x\in\mathcal O:\ \psi(x)_{01}\in2^{n+1}\mathbb Z_2,\ \psi(x)_{10}\in2\mathbb Z_2\}
--   $$
--
--   is an Eichler order of level $\mathfrak Q^{n+2}$.
--
--   It contains the following results:
--
--   1. The membership criterion $x\in\mathcal O \iff \big(\eta^jx\in\mathcal O \text{ for some } j\big)\wedge \psi(x)\in M_2(\mathbb Z_2)$.
--   2. The orders $M_k=\{x\in\mathcal O[\eta^{-1}]:\ \psi(x)\in\operatorname{diag}(2^k,1)M_2(\mathbb Z_2)\operatorname{diag}(2^k,1)^{-1}\}$ and their maximality, proved by trace duality and density of $\psi(\mathcal O)$ in $M_2(\mathbb Z_2)$.
--   3. The identity $\mathcal O_n=M_{n+1}\cap M_{-1}$.
--   4. The local structure of $\mathcal O_n$ at $\mathfrak Q$ and away from $\mathfrak Q$.
--
--   **Formalization Note** This is a sorry-free bundle of lemmas used as an import by later proofs of the mission. It builds on the library `RLT136_LibB`.
-- source:
--   Ramanujan 2-lift towers via Hilbert modular forms (mission paper 136), Sections 3-4; supporting library for the formalization

import Definitions.hex_52.hex_44.Def_RLT136_LibB

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology
open scoped Quaternion

lemma psi_eq_lift (x : D) : psi x = basisQ2.liftHom (qmap edHom x) := by
  simp [psi, qmap, QuaternionAlgebra.Basis.lift, basisQ2, Algebra.algebraMap_eq_smul_one, edHom_apply]

lemma psi_mul (x y : D) : psi (x * y) = psi x * psi y := by
  rw [psi_eq_lift, psi_eq_lift, psi_eq_lift, map_mul, map_mul]

lemma psi_one : psi 1 = 1 := by rw [psi_eq_lift, map_one, map_one]

lemma trace_psi (x : D) : Matrix.trace (psi x) = embedDyadic (trd x) := by
  rw [psi, trace_formula, trd, ← edHom_apply (2 * x.re), map_mul, map_ofNat, edHom_apply]

lemma trd_comm (x y : D) : trd (x * y) = trd (y * x) := by
  simp [trd, QuaternionAlgebra.re_mul]; ring

lemma trd_smul (c : F) (x : D) : trd (c • x) = c * trd x := by
  simp [trd]; ring

lemma order_trd {B : Set D} (hB : isOrder B) {x : D} (hx : x ∈ B) : ∃ w : OF, (w : F) = trd x := by
  obtain ⟨⟨L, hL, hfg, -⟩, hone, hmul⟩ := hB
  have hLne : L ≠ ⊥ := by
    intro h; have : (1 : D) ∈ L := by rw [← SetLike.mem_coe, hL]; exact hone
    rw [h, Submodule.mem_bot] at this; exact one_ne_zero this
  apply (trd_nrd_integral _ (isIntegral_of_stable L hfg hLne _ ?_)).1
  intro y hy
  rw [← SetLike.mem_coe, hL] at hy ⊢; exact hmul _ hx _ hy

def IntN (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) : Prop := ∀ i j, ‖M i j‖ ≤ 1

lemma psi_O_int {x : D} (hx : x ∈ orderLattice) : IntN (psi x) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun OF).1 hx
  intro i j
  have hk : ∀ k, psi (c k • orderBasis k) = embedDyadic (c k : F) • psiB k := by
    intro k; rw [← algebraMap_smul F (c k) (orderBasis k), psi_smul, psi_orderBasis]
  simp only [Fin.sum_univ_four, psi_add, hk]
  rw [← Fin.sum_univ_four (f := fun k => embedDyadic (c k : F) • psiB k), Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact norm_sum_mul_le _ _ _ (fun k => norm_ed_le (c k)) (fun k => psiB_int k i j)

noncomputable abbrev etaF : F := ((etaQ : OF) : F)

lemma etaF_ne : etaF ≠ 0 := by
  intro h; have := norm_ed_eta; rw [show ((etaQ : OF) : F) = etaF from rfl, h] at this
  simp [embedDyadic] at this

lemma norm_ed_etaF_pow (j : ℕ) : ‖embedDyadic (etaF ^ j)‖ = (1/2 : ℝ)^j := by
  rw [← edHom_apply, map_pow, norm_pow, edHom_apply, norm_ed_eta]

lemma trace_mul_norm_le (M N : Matrix (Fin 2) (Fin 2) ℚ_[2]) (hM : IntN M) (r : ℝ) (hr : 0 ≤ r)
    (hN : ∀ i j, ‖N i j‖ ≤ r) : ‖Matrix.trace (M * N)‖ ≤ r := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h : ∀ i j k, ‖M i j * N j k‖ ≤ r := fun i j k => by
    rw [norm_mul]; calc ‖M i j‖ * ‖N j k‖ ≤ 1 * r := mul_le_mul (hM i j) (hN j k) (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_) <;>
    exact (Padic.nonarchimedean _ _).trans (max_le (h _ _ _) (h _ _ _))

lemma div_eta_mem {y : D} (hy : y ∈ orderLattice) (h2 : ∀ i j, ‖psi y i j‖ ≤ 1/2) :
    etaF⁻¹ • y ∈ orderLattice := by
  apply mem_O_of_trd
  intro k
  obtain ⟨w, hw⟩ := O_trd_nrd _ (O_mul_mem _ _ (basis_mem k) hy) |>.1
  have hwQ : w ∈ Q := by
    by_contra hQ
    have h1 := norm_ed_unit w hQ
    rw [hw, ← trace_psi, psi_mul, psi_orderBasis] at h1
    have h2' := trace_mul_norm_le (psiB k) (psi y) (fun i j => psiB_int k i j) (1/2) (by norm_num) h2
    rw [h1] at h2'; norm_num at h2'
  rw [Q_eq_span, Ideal.mem_span_singleton'] at hwQ
  obtain ⟨s, hs⟩ := hwQ
  refine ⟨s, ?_⟩
  rw [mul_smul_comm, trd_smul, ← hw, ← hs]
  push_cast
  field_simp [etaF_ne]
  exact (mul_div_cancel_right₀ _ etaF_ne).symm

lemma mem_O_of_psi (j : ℕ) : ∀ x : D, etaF ^ j • x ∈ orderLattice → IntN (psi x) → x ∈ orderLattice := by
  induction j with
  | zero => intro x hx _; simpa using hx
  | succ j ih =>
    intro x hx hint
    apply ih x _ hint
    have h := div_eta_mem hx (fun i k => by
      rw [psi_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_ed_etaF_pow]
      calc (1/2 : ℝ)^(j+1) * ‖psi x i k‖ ≤ (1/2)^(j+1) * 1 :=
            mul_le_mul_of_nonneg_left (hint i k) (by positivity)
        _ ≤ 1/2 := by rw [mul_one, pow_succ]; nlinarith [pow_le_one₀ (n := j) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)])
    rwa [smul_smul, pow_succ, mul_comm, mul_assoc, mul_inv_cancel₀ etaF_ne, mul_one] at h

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology
open scoped Quaternion

lemma eta_pow_smul_mem (j : ℕ) {y : D} (hy : y ∈ orderLattice) : etaF ^ j • y ∈ orderLattice := by
  have : etaF ^ j = (((etaQ ^ j : OF)) : F) := by push_cast; rfl
  rw [this, ← smul_OF_D'']; exact Submodule.smul_mem _ _ hy

lemma eta_pow_mono {i j : ℕ} (hij : i ≤ j) {x : D} (h : etaF ^ i • x ∈ orderLattice) :
    etaF ^ j • x ∈ orderLattice := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, mul_comm, ← smul_smul]; exact eta_pow_smul_mem d h

lemma psi_zero : psi 0 = 0 := by
  rw [show (0:D) = (0:F) • (0:D) from (zero_smul _ _).symm, psi_smul, ← edHom_apply, map_zero, zero_smul]

def Xk (k : ℤ) (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) : Prop :=
  ‖M 0 0‖ ≤ 1 ∧ ‖M 1 1‖ ≤ 1 ∧ ‖M 0 1‖ ≤ (2:ℝ)^(-k) ∧ ‖M 1 0‖ ≤ (2:ℝ)^k

lemma na_le {a b : ℚ_[2]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

lemma Xk_add {k : ℤ} {M N : Matrix (Fin 2) (Fin 2) ℚ_[2]} (hM : Xk k M) (hN : Xk k N) : Xk k (M + N) :=
  ⟨na_le hM.1 hN.1, na_le hM.2.1 hN.2.1, na_le hM.2.2.1 hN.2.2.1, na_le hM.2.2.2 hN.2.2.2⟩

lemma smul_le {a b : ℚ_[2]} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ r) : ‖a * b‖ ≤ r := by
  rw [norm_mul]; calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ r := by rw [one_mul]; exact hb

lemma Xk_smul {k : ℤ} {a : ℚ_[2]} (ha : ‖a‖ ≤ 1) {M : Matrix (Fin 2) (Fin 2) ℚ_[2]} (hM : Xk k M) :
    Xk k (a • M) := by
  simp only [Xk, Matrix.smul_apply, smul_eq_mul]
  exact ⟨smul_le ha hM.1, smul_le ha hM.2.1, smul_le ha hM.2.2.1, smul_le ha hM.2.2.2⟩

lemma mul_le' {a b : ℚ_[2]} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) (hr : 0 ≤ r) : ‖a * b‖ ≤ r * s := by
  rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hr

lemma Xk_mul {k : ℤ} {M N : Matrix (Fin 2) (Fin 2) ℚ_[2]} (hM : Xk k M) (hN : Xk k N) : Xk k (M * N) := by
  obtain ⟨a1, a2, a3, a4⟩ := hM
  obtain ⟨b1, b2, b3, b4⟩ := hN
  have h2 : (0:ℝ) ≤ 2 ^ k := by positivity
  have h2' : (0:ℝ) ≤ 2 ^ (-k) := by positivity
  have hc : (2:ℝ)^(-k) * 2^k = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
  have hc' : (2:ℝ)^k * 2^(-k) = 1 := by rw [mul_comm, hc]
  simp only [Xk, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨na_le (by simpa using mul_le' a1 b1 zero_le_one) (by simpa [inv_mul_cancel₀ (zpow_ne_zero k (two_ne_zero (α := ℝ)))] using mul_le' a3 b4 h2'),
    na_le (by simpa [mul_inv_cancel₀ (zpow_ne_zero k (two_ne_zero (α := ℝ)))] using mul_le' a4 b3 h2) (by simpa using mul_le' a2 b2 zero_le_one),
    na_le (by simpa using mul_le' a1 b3 zero_le_one) (by simpa using mul_le' a3 b2 h2'),
    na_le (by simpa using mul_le' a4 b1 h2) (by simpa using mul_le' a2 b4 zero_le_one)⟩

noncomputable def Mset (k : ℤ) : Submodule OF D where
  carrier := {x | (∃ j : ℕ, etaF ^ j • x ∈ orderLattice) ∧ Xk k (psi x)}
  add_mem' := by
    rintro x y ⟨⟨i, hi⟩, hx⟩ ⟨⟨j, hj⟩, hy⟩
    refine ⟨⟨i + j, ?_⟩, by rw [psi_add]; exact Xk_add hx hy⟩
    rw [smul_add]
    exact Submodule.add_mem _ (eta_pow_mono (Nat.le_add_right i j) hi)
      (eta_pow_mono (Nat.le_add_left j i) hj)
  zero_mem' := ⟨⟨0, by simp⟩, by
    rw [psi_zero]; simp [Xk] <;> positivity⟩
  smul_mem' := by
    rintro c x ⟨⟨j, hj⟩, hx⟩
    refine ⟨⟨j, ?_⟩, ?_⟩
    · rw [smul_comm]; exact Submodule.smul_mem _ _ hj
    · show Xk k (psi (c • x))
      rw [smul_OF_D'', psi_smul]; exact Xk_smul (norm_ed_le c) hx

lemma mem_Mset {k : ℤ} {x : D} : x ∈ Mset k ↔ (∃ j : ℕ, etaF ^ j • x ∈ orderLattice) ∧ Xk k (psi x) :=
  Iff.rfl

lemma two_zpow_le_natAbs (k : ℤ) : (2:ℝ)^k ≤ 2 ^ k.natAbs ∧ (2:ℝ)^(-k) ≤ 2 ^ k.natAbs := by
  rw [← zpow_natCast, Int.natCast_natAbs]
  exact ⟨zpow_le_zpow_right₀ (by norm_num) (le_abs_self k),
    zpow_le_zpow_right₀ (by norm_num) (neg_le_abs k)⟩

lemma half_pow_le (k : ℤ) : (1/2:ℝ) ^ k.natAbs ≤ 2 ^ k ∧ (1/2:ℝ) ^ k.natAbs ≤ 2 ^ (-k) ∧
    (1/2:ℝ) ^ k.natAbs ≤ 1 := by
  have h : (1/2:ℝ) ^ k.natAbs = 2 ^ (-(k.natAbs : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h, Int.natCast_natAbs]
  refine ⟨zpow_le_zpow_right₀ (by norm_num) (by linarith [neg_abs_le k]),
    zpow_le_zpow_right₀ (by norm_num) (by linarith [le_abs_self k]),
    zpow_le_one_of_nonpos₀ (by norm_num) (by linarith [abs_nonneg k])⟩

lemma psi_eta_smul (a : ℕ) (y : D) (i j : Fin 2) :
    ‖psi (etaF ^ a • y) i j‖ = (1/2:ℝ) ^ a * ‖psi y i j‖ := by
  rw [psi_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_ed_etaF_pow]

lemma eta_smul_O_le (k : ℤ) {y : D} (hy : y ∈ orderLattice) : etaF ^ k.natAbs • y ∈ Mset k := by
  refine ⟨⟨0, by rw [pow_zero, one_smul]; exact eta_pow_smul_mem _ hy⟩, ?_⟩
  have hb := psi_O_int hy
  have hle : ∀ i j, ‖psi (etaF ^ k.natAbs • y) i j‖ ≤ (1/2:ℝ) ^ k.natAbs := fun i j => by
    rw [psi_eta_smul]
    calc (1/2:ℝ) ^ k.natAbs * ‖psi y i j‖ ≤ (1/2) ^ k.natAbs * 1 :=
          mul_le_mul_of_nonneg_left (hb i j) (by positivity)
      _ = _ := mul_one _
  obtain ⟨h1, h2, h3⟩ := half_pow_le k
  exact ⟨(hle 0 0).trans h3, (hle 1 1).trans h3, (hle 0 1).trans h2, (hle 1 0).trans h1⟩

lemma Mset_eta_mem (k : ℤ) {x : D} (hx : x ∈ Mset k) : etaF ^ k.natAbs • x ∈ orderLattice := by
  obtain ⟨⟨j, hj⟩, h1, h2, h3, h4⟩ := hx
  apply mem_O_of_psi j
  · rw [smul_comm]; exact eta_pow_smul_mem _ hj
  · obtain ⟨b1, b2⟩ := two_zpow_le_natAbs k
    have key : ∀ r : ℝ, ∀ i j, ‖psi x i j‖ ≤ r → r ≤ 2 ^ k.natAbs →
        ‖psi (etaF ^ k.natAbs • x) i j‖ ≤ 1 := by
      intro r i j h hr
      rw [psi_eta_smul]
      calc (1/2:ℝ) ^ k.natAbs * ‖psi x i j‖ ≤ (1/2) ^ k.natAbs * 2 ^ k.natAbs :=
            mul_le_mul_of_nonneg_left (h.trans hr) (by positivity)
        _ = 1 := by rw [← mul_pow]; norm_num
    have one_le : (1:ℝ) ≤ 2 ^ k.natAbs := one_le_pow₀ (by norm_num)
    intro i j
    fin_cases i <;> fin_cases j
    · exact key 1 0 0 h1 one_le
    · exact key _ 0 1 h3 b2
    · exact key _ 1 0 h4 b1
    · exact key 1 1 1 h2 one_le

lemma isOrder_of_sandwich (L : Submodule OF D) (a b : ℕ)
    (h1 : ∀ y ∈ orderLattice, etaF ^ a • y ∈ L) (h2 : ∀ x ∈ L, etaF ^ b • x ∈ orderLattice)
    (hone : (1 : D) ∈ L) (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) : isOrder (L : Set D) := by
  refine ⟨⟨L, rfl, ?_, ?_⟩, hone, hmul⟩
  · let f : D →ₗ[OF] D := (LinearMap.lsmul F D (etaF ^ b)⁻¹).restrictScalars OF
    have hfg : (orderLattice.map f).FG := (Submodule.fg_span (Set.finite_range _)).map f
    refine hfg.of_le ?_
    intro x hx
    refine ⟨etaF ^ b • x, h2 x hx, ?_⟩
    simp [f, smul_smul, mul_inv_cancel₀ (pow_ne_zero b etaF_ne)]
  · rw [eq_top_iff, ← O_span_top]
    apply Submodule.span_le.2
    intro y hy
    have : y = (etaF ^ a)⁻¹ • (etaF ^ a • y) := by
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero a etaF_ne), one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 y hy))

lemma one_mem_Mset (k : ℤ) : (1 : D) ∈ Mset k := by
  refine ⟨⟨0, by simpa using O_one_mem⟩, ?_⟩
  rw [psi_one]; simp [Xk, Matrix.one_apply] <;> positivity

lemma mul_mem_Mset (k : ℤ) {x y : D} (hx : x ∈ Mset k) (hy : y ∈ Mset k) : x * y ∈ Mset k := by
  obtain ⟨⟨i, hi⟩, hx⟩ := hx
  obtain ⟨⟨j, hj⟩, hy⟩ := hy
  refine ⟨⟨i + j, ?_⟩, by rw [psi_mul]; exact Xk_mul hx hy⟩
  rw [pow_add, ← smul_mul_smul_comm]
  exact O_mul_mem _ _ hi hj

theorem Mset_isOrder (k : ℤ) : isOrder (Mset k : Set D) :=
  isOrder_of_sandwich _ k.natAbs k.natAbs (fun y hy => eta_smul_O_le k hy)
    (fun x hx => Mset_eta_mem k hx) (one_mem_Mset k) (fun x hx y hy => mul_mem_Mset k hx hy)

lemma psi_approx (T : Matrix (Fin 2) (Fin 2) ℚ_[2]) (hT : IntN T) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ orderLattice, ∀ i j, ‖psi y i j - T i j‖ < ε := by
  let m : Matrix (Fin 2) (Fin 2) ℤ_[2] := fun i j => ⟨T i j, hT i j⟩
  have hdec := decomp_Z2 m
  have hd := Metric.denseRange_iff.1 (PadicInt.denseRange_intCast (p := 2))
  choose n hn using fun k => hd (Ck m k) ε hε
  refine ⟨∑ k, (n k : F) • orderBasis k, ?_, ?_⟩
  · refine Submodule.sum_mem _ (fun k _ => ?_)
    rw [show (n k : F) • orderBasis k = (n k : OF) • orderBasis k by
      rw [← algebraMap_smul F (n k : OF) (orderBasis k)]; simp]
    exact Submodule.smul_mem _ _ (basis_mem k)
  · intro i j
    have hTij : T i j = ∑ k, ((Ck m k : ℤ_[2]) : ℚ_[2]) * psiB k i j := by
      have := congrFun (congrFun hdec i) j
      change T i j = _ at this
      rw [this, Matrix.sum_apply]; simp [Matrix.smul_apply]
    have hpsi : psi (∑ k, (n k : F) • orderBasis k) i j = ∑ k, ((n k : ℚ_[2])) * psiB k i j := by
      simp only [Fin.sum_univ_four, psi_add, psi_smul, psi_orderBasis, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      simp [← edHom_apply, map_intCast]
    rw [hpsi, hTij, ← Finset.sum_sub_distrib]
    have hk : ∀ k, ‖(n k : ℚ_[2]) * psiB k i j - (Ck m k : ℚ_[2]) * psiB k i j‖ < ε := by
      intro k
      rw [← sub_mul, norm_mul]
      have h1 : ‖(n k : ℚ_[2]) - (Ck m k : ℚ_[2])‖ < ε := by
        have := hn k; rw [dist_comm, dist_eq_norm] at this
        rw [PadicInt.norm_def] at this; push_cast at this; exact this
      calc _ ≤ ‖(n k : ℚ_[2]) - (Ck m k : ℚ_[2])‖ * 1 :=
            mul_le_mul_of_nonneg_left (psiB_int k i j) (norm_nonneg _)
        _ < ε := by rw [mul_one]; exact h1
    rw [Fin.sum_univ_four]
    refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ (hk 3))
    refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ (hk 2))
    exact lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt (hk 0) (hk 1))

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology
open scoped Quaternion

def cexp (k : ℤ) : Fin 2 → Fin 2 → ℤ := ![![0, -k], ![k, 0]]

lemma Xk_iff {k : ℤ} {M : Matrix (Fin 2) (Fin 2) ℚ_[2]} :
    Xk k M ↔ ∀ i j, ‖M i j‖ ≤ (2:ℝ) ^ cexp k i j := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ i j
    fin_cases i <;> fin_cases j
    · simpa [cexp] using h1
    · simpa [cexp] using h3
    · simpa [cexp] using h4
    · simpa [cexp] using h2
  · intro h
    exact ⟨by simpa [cexp] using h 0 0, by simpa [cexp] using h 1 1, by simpa [cexp] using h 0 1,
      by simpa [cexp] using h 1 0⟩

lemma cexp_swap (k : ℤ) (i j : Fin 2) : -cexp k i j = cexp k j i := by
  fin_cases i <;> fin_cases j <;> simp [cexp]

lemma cexp_le (k : ℤ) (i j : Fin 2) : cexp k i j ≤ k.natAbs := by
  have := le_abs_self k; have := neg_le_abs k
  fin_cases i <;> fin_cases j <;> simp [cexp] <;> omega

lemma half_le_bd (k : ℤ) (i j : Fin 2) : (1/2:ℝ) ^ k.natAbs ≤ 2 ^ cexp k i j := by
  obtain ⟨h1, h2, h3⟩ := half_pow_le k
  fin_cases i <;> fin_cases j
  · simpa [cexp] using h3
  · simpa [cexp] using h2
  · simpa [cexp] using h1
  · simpa [cexp] using h3

lemma norm_ed_eta_zpow (c : ℤ) : ‖embedDyadic (etaF ^ c)‖ = (2:ℝ) ^ (-c) := by
  rw [← edHom_apply, map_zpow₀, norm_zpow, edHom_apply, norm_ed_eta, one_div, inv_zpow']

lemma trace_bound (P N : Matrix (Fin 2) (Fin 2) ℚ_[2]) (C r : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ a b, ‖P a b‖ ≤ C) (hr : ∀ a b, ‖N a b‖ ≤ r) : ‖Matrix.trace (P * N)‖ ≤ C * r := by
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h : ∀ i j k, ‖P i j * N j k‖ ≤ C * r := fun i j k => by
    rw [norm_mul]; exact mul_le_mul (hC i j) (hr j k) (norm_nonneg _) hC0
  exact na_le (na_le (h _ _ _) (h _ _ _)) (na_le (h _ _ _) (h _ _ _))

lemma trace_single (P : Matrix (Fin 2) (Fin 2) ℚ_[2]) (i0 j0 : Fin 2) :
    Matrix.trace (P * Matrix.single i0 j0 1) = P j0 i0 := by
  fin_cases i0 <;> fin_cases j0 <;> simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.single_apply]

lemma int_single (i0 j0 : Fin 2) : IntN (Matrix.single i0 j0 (1 : ℚ_[2])) := by
  intro i j; rw [Matrix.single_apply]; split_ifs <;> simp

lemma test_elem (k : ℤ) (i0 j0 : Fin 2) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ (1/2:ℝ) ^ (2 * k.natAbs)) :
    ∃ y0 : D, etaF ^ (-cexp k i0 j0) • y0 ∈ Mset k ∧
      ∀ i j, ‖psi y0 i j - Matrix.single i0 j0 1 i j‖ < ε := by
  obtain ⟨y0, hy0, happ⟩ := psi_approx _ (int_single i0 j0) ε hε0
  refine ⟨y0, ⟨⟨(cexp k i0 j0).toNat, ?_⟩, ?_⟩, happ⟩
  · rw [smul_smul, ← zpow_natCast, ← zpow_add₀ etaF_ne,
      show ((cexp k i0 j0).toNat : ℤ) + -cexp k i0 j0 = ((-cexp k i0 j0).toNat : ℕ) by omega,
      zpow_natCast]
    exact eta_pow_smul_mem _ hy0
  · rw [Xk_iff]
    intro i j
    rw [psi_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_ed_eta_zpow, neg_neg]
    have hε1 : ε ≤ 1 := hε.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hpow : (2:ℝ) ^ cexp k i0 j0 ≤ 2 ^ k.natAbs := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (cexp_le k i0 j0)
    by_cases hij : i0 = i ∧ j0 = j
    · obtain ⟨rfl, rfl⟩ := hij
      have h1 : ‖psi y0 i0 j0‖ ≤ 1 := by
        have := happ i0 j0
        rw [Matrix.single_apply_same] at this
        have h2 := Padic.nonarchimedean (psi y0 i0 j0 - 1) 1
        rw [sub_add_cancel] at h2; exact h2.trans (max_le (this.le.trans hε1) (by simp))
      calc (2:ℝ) ^ cexp k i0 j0 * ‖psi y0 i0 j0‖ ≤ 2 ^ cexp k i0 j0 * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := mul_one _
    · have h1 : ‖psi y0 i j‖ < ε := by
        have := happ i j
        rwa [Matrix.single_apply, if_neg hij, sub_zero] at this
      calc (2:ℝ) ^ cexp k i0 j0 * ‖psi y0 i j‖ ≤ 2 ^ k.natAbs * (1/2) ^ (2 * k.natAbs) :=
            mul_le_mul hpow (h1.le.trans hε) (norm_nonneg _) (by positivity)
        _ = (1/2) ^ k.natAbs := by
            rw [pow_mul, show ((1/2:ℝ)^2) ^ k.natAbs = (1/2)^k.natAbs * (1/2)^k.natAbs by
              rw [← mul_pow]; norm_num, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ _ := half_le_bd k i j

theorem Mset_maximal (k : ℤ) : maximalOrder (Mset k : Set D) := by
  refine ⟨Mset_isOrder k, fun B hB hMB => ?_⟩
  refine Set.Subset.antisymm (fun x hx => ?_) hMB
  have hmul := hB.2.2

  have ha : etaF ^ k.natAbs • x ∈ orderLattice := by
    apply mem_O_of_trd
    intro m
    have hy : etaF ^ k.natAbs • orderBasis m ∈ B := hMB (eta_smul_O_le k (basis_mem m))
    obtain ⟨w, hw⟩ := order_trd hB (hmul _ hy _ hx)
    exact ⟨w, by rw [hw, smul_mul_assoc, mul_smul_comm]⟩
  refine ⟨⟨k.natAbs, ha⟩, ?_⟩

  set P := psi x
  have htr : ∀ y ∈ Mset k, ‖Matrix.trace (P * psi y)‖ ≤ 1 := by
    intro y hy
    obtain ⟨w, hw⟩ := order_trd hB (hmul _ hx _ (hMB hy))
    rw [← psi_mul, trace_psi, ← hw]; exact norm_ed_le w
  set C : ℝ := ‖P 0 0‖ + ‖P 0 1‖ + ‖P 1 0‖ + ‖P 1 1‖ + 1
  have hC0 : 0 < C := by
    show 0 < ‖P 0 0‖ + ‖P 0 1‖ + ‖P 1 0‖ + ‖P 1 1‖ + 1; positivity
  have hC : ∀ a b, ‖P a b‖ ≤ C := by
    intro a b
    have := norm_nonneg (P 0 0); have := norm_nonneg (P 0 1)
    have := norm_nonneg (P 1 0); have := norm_nonneg (P 1 1)
    fin_cases a <;> fin_cases b <;> simp only [C] <;> dsimp <;> linarith
  rw [Xk_iff]
  intro j0 i0
  set c := cexp k i0 j0
  set ε : ℝ := min ((1/2:ℝ) ^ (2 * k.natAbs)) ((2:ℝ) ^ (-c) / C)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨y0, hy, happ⟩ := test_elem k i0 j0 ε hε0 (min_le_left _ _)
  have h1 := htr _ hy
  rw [psi_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_ed_eta_zpow,
    neg_neg] at h1
  have hsplit : psi y0 = Matrix.single i0 j0 1 + (psi y0 - Matrix.single i0 j0 1) := by abel
  rw [hsplit, Matrix.mul_add, Matrix.trace_add, trace_single] at h1
  have herr : ‖Matrix.trace (P * (psi y0 - Matrix.single i0 j0 1))‖ ≤ C * ε :=
    trace_bound _ _ C ε hC0.le hC (fun a b => (happ a b).le)
  have hCε : C * ε ≤ 2 ^ (-c) := by
    calc C * ε ≤ C * ((2:ℝ) ^ (-c) / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
      _ = _ := by field_simp
  have h2 : ‖P j0 i0 + Matrix.trace (P * (psi y0 - Matrix.single i0 j0 1))‖ ≤ 2 ^ (-c) := by
    have hpos : (0:ℝ) < 2 ^ c := by positivity
    rw [zpow_neg, ← one_div, le_div_iff₀ hpos, mul_comm]; exact h1
  have h3 : ‖P j0 i0‖ ≤ 2 ^ (-c) := by
    have := na_le h2 (show ‖-Matrix.trace (P * (psi y0 - Matrix.single i0 j0 1))‖ ≤ 2 ^ (-c) by
      rw [norm_neg]; exact herr.trans hCε)
    rwa [add_neg_cancel_right] at this
  rwa [show -c = cexp k j0 i0 from cexp_swap k i0 j0] at h3

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology
open scoped Quaternion

lemma norm_two_Q2K : ‖(2 : ℚ_[2])‖ = 1/2 := by
  have := Padic.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma norm_two_pow_Q2 (m : ℕ) : ‖(2 : ℚ_[2]) ^ m‖ = (2:ℝ) ^ (-(m:ℤ)) := by
  rw [norm_pow, norm_two_Q2K, zpow_neg, zpow_natCast, one_div, inv_pow]

lemma norm_Z2_le (b : ℤ_[2]) : ‖(b : ℚ_[2])‖ ≤ 1 := by
  rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one b

lemma levelOrder_eq (n : ℕ) :
    levelOrder n = (Mset ((n:ℤ)+1) : Set D) ∩ (Mset (-1) : Set D) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨b, hb⟩, ⟨c, hc⟩⟩
    have hI := psi_O_int hx
    have h01 : ‖psi x 0 1‖ ≤ (2:ℝ) ^ (-((n:ℤ)+1)) := by
      rw [hb, norm_mul, ← Nat.cast_succ, norm_two_pow_Q2]
      calc (2:ℝ) ^ (-((n+1 : ℕ) : ℤ)) * ‖(b : ℚ_[2])‖ ≤ 2 ^ (-((n+1 : ℕ) : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (norm_Z2_le b) (by positivity)
        _ = _ := by push_cast; ring
    have h10 : ‖psi x 1 0‖ ≤ 1/2 := by
      rw [hc, norm_mul, norm_two_Q2K]
      calc (1/2:ℝ) * ‖(c : ℚ_[2])‖ ≤ 1/2 * 1 := mul_le_mul_of_nonneg_left (norm_Z2_le c) (by norm_num)
        _ = 1/2 := mul_one _
    have hj : ∃ j : ℕ, etaF ^ j • x ∈ orderLattice := ⟨0, by rw [pow_zero, one_smul]; exact hx⟩
    refine ⟨⟨hj, hI 0 0, hI 1 1, h01, h10.trans ?_⟩, ⟨hj, hI 0 0, hI 1 1, h01.trans ?_, ?_⟩⟩
    · have : (1:ℝ) ≤ 2 ^ ((n:ℤ)+1) := one_le_zpow₀ (by norm_num) (by positivity)
      linarith
    · exact (zpow_le_one_of_nonpos₀ (by norm_num) (by linarith)).trans (by norm_num)
    · simpa using h10
  · rintro ⟨⟨⟨j, hj⟩, h1, h2, h3, h4⟩, ⟨-, -, -, h3', h4'⟩⟩
    have h01 : ‖psi x 0 1‖ ≤ 1 := h3.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by linarith))
    have h10 : ‖psi x 1 0‖ ≤ 1/2 := by simpa using h4'
    have hint : IntN (psi x) := by
      intro i k; fin_cases i <;> fin_cases k
      · exact h1
      · exact h01
      · exact h10.trans (by norm_num)
      · exact h2
    refine ⟨mem_O_of_psi j x hj hint, ?_, ?_⟩
    · have hpow : (2 : ℚ_[2]) ^ (n+1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hn : ‖psi x 0 1 / 2 ^ (n+1)‖ ≤ 1 := by
        rw [norm_div, norm_two_pow_Q2, div_le_one (by positivity)]
        push_cast; exact h3
      refine ⟨⟨psi x 0 1 / 2 ^ (n+1), hn⟩, ?_⟩
      show psi x 0 1 = 2 ^ (n+1) * (psi x 0 1 / 2 ^ (n+1))
      rw [mul_div_cancel₀ _ hpow]
    · have hn : ‖psi x 1 0 / 2‖ ≤ 1 := by
        rw [norm_div, norm_two_Q2K, div_le_one (by norm_num)]; exact h10
      refine ⟨⟨psi x 1 0 / 2, hn⟩, ?_⟩
      show psi x 1 0 = 2 * (psi x 1 0 / 2)
      rw [mul_div_cancel₀ _ two_ne_zero]

theorem levelOrder_isOrder (n : ℕ) : isOrder (levelOrder n) := by
  rw [levelOrder_eq]
  have hcoe : (Mset ((n:ℤ)+1) : Set D) ∩ (Mset (-1) : Set D) =
      ((Mset ((n:ℤ)+1) ⊓ Mset (-1) : Submodule OF D) : Set D) := rfl
  rw [hcoe]
  refine isOrder_of_sandwich _ (n+1) (n+1) (fun y hy => ⟨?_, ?_⟩) (fun x hx => ?_)
    ⟨one_mem_Mset _, one_mem_Mset _⟩ (fun x hx y hy => ⟨mul_mem_Mset _ hx.1 hy.1, mul_mem_Mset _ hx.2 hy.2⟩)
  · have := eta_smul_O_le ((n:ℤ)+1) hy
    rwa [show ((n:ℤ)+1).natAbs = n+1 by omega] at this
  · have := eta_smul_O_le (-1) hy
    rw [show (-1 : ℤ).natAbs = 1 by rfl] at this
    have h2 := (Mset (-1)).smul_mem (etaQ ^ n) this
    rwa [smul_OF_D'', smul_smul, show (((etaQ ^ n : OF)) : F) = etaF ^ n by push_cast; rfl,
      pow_one, ← pow_succ] at h2
  · have := Mset_eta_mem ((n:ℤ)+1) hx.1
    rwa [show ((n:ℤ)+1).natAbs = n+1 by omega] at this

theorem levelOrder_inter (n : ℕ) : ∃ M N, maximalOrder M ∧ maximalOrder N ∧ levelOrder n = M ∩ N :=
  ⟨_, _, Mset_maximal ((n:ℤ)+1), Mset_maximal (-1), levelOrder_eq n⟩

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero
open scoped Quaternion

lemma levelOrder_sub_O (n : ℕ) : levelOrder n ⊆ (orderLattice : Set D) := fun _ h => h.1

lemma eta_pow_smul_mem_level (n : ℕ) (y : D) (hy : y ∈ orderLattice) :
    etaF ^ (n+1) • y ∈ levelOrder n := by
  have hint := psi_O_int hy
  have hO : etaF ^ (n+1) • y ∈ orderLattice := by
    have : etaF ^ (n+1) • y = (etaQ ^ (n+1) : OF) • y := by
      rw [smul_OF_D'']; push_cast; rfl
    rw [this]; exact Submodule.smul_mem _ _ hy
  have hp : ∀ i j, psi (etaF ^ (n+1) • y) i j = embedDyadic (etaF ^ (n+1)) * psi y i j := by
    intro i j; rw [psi_smul, Matrix.smul_apply, smul_eq_mul]
  have hnorm : ∀ i j, ‖psi (etaF ^ (n+1) • y) i j‖ ≤ (1/2 : ℝ)^(n+1) := by
    intro i j; rw [hp, norm_mul, norm_ed_etaF_pow]
    calc (1/2 : ℝ)^(n+1) * ‖psi y i j‖ ≤ (1/2)^(n+1) * 1 :=
          mul_le_mul_of_nonneg_left (hint i j) (by positivity)
      _ = _ := mul_one _
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hn2 : ‖(2:ℚ_[2])‖ = 2⁻¹ := by have := Padic.norm_p (p := 2); push_cast at this; exact this
  refine ⟨hO, ?_, ?_⟩
  · set p := psi (etaF ^ (n+1) • y) 0 1
    have hb : ‖p / 2^(n+1)‖ ≤ 1 := by
      rw [norm_div, norm_pow, hn2, div_le_one (by positivity)]
      calc ‖p‖ ≤ (1/2 : ℝ)^(n+1) := hnorm 0 1
        _ = (2⁻¹ : ℝ)^(n+1) := by norm_num
    refine ⟨⟨p / 2^(n+1), hb⟩, ?_⟩
    show p = 2^(n+1) * (p / 2^(n+1))
    field_simp
  · set p := psi (etaF ^ (n+1) • y) 1 0
    have hb : ‖p / 2‖ ≤ 1 := by
      rw [norm_div, hn2, div_le_one (by positivity)]
      calc ‖p‖ ≤ (1/2 : ℝ)^(n+1) := hnorm 1 0
        _ ≤ (1/2 : ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 2⁻¹ := by norm_num
    refine ⟨⟨p / 2, hb⟩, ?_⟩
    show p = 2 * (p / 2)
    field_simp

lemma exists_approx_one (n : ℕ) (R : Place) (hR : R.asIdeal ≠ Q) (m : ℕ) :
    ∃ t : OF, R.intValuation (1 - etaQ ^ (n+1) * t) ≤ exp (-(m:ℤ)) := by
  obtain ⟨R', hR'⟩ := exists_placeQ
  have hcop : IsCoprime R.asIdeal Q := by
    have := R'.isMaximal; rw [hR'] at this
    exact Ideal.isCoprime_of_isMaximal (I := R.asIdeal) (J := Q) hR
  have hc := (hcop.pow (m := m) (n := n+1))
  rw [Ideal.isCoprime_iff_sup_eq, Q_eq_span, Ideal.span_singleton_pow, Ideal.eq_top_iff_one,
    Submodule.mem_sup] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  refine ⟨t, ?_⟩
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem]
  have : 1 - etaQ ^ (n+1) * t = a := by rw [← hab]; ring
  rw [this]; exact ha

lemma continuous_smul_local (R : Place) (q : LocalD R) :
    Continuous (fun t : LocalField R => t • q) := by
  apply continuous_induced_rng.2
  have : (fun t : LocalField R => (QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3)).toFun (t • q)) =
      fun t => t • QuaternionAlgebra.equivTuple (-1 : LocalField R) 0 (-3) q := by
    funext t
    show QuaternionAlgebra.linearEquivTuple (-1 : LocalField R) 0 (-3) (t • q) = _
    rw [map_smul]; rfl
  rw [Function.comp_def, this]
  exact continuous_id.smul continuous_const

lemma v_alg_OF (R : Place) (z : OF) :
    Valued.v (algebraMap F (LocalField R) (z : F)) = R.intValuation z := by
  have h1 : Valued.v (algebraMap F (LocalField R) (z : F)) = R.valuation F (z : F) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R _
  rw [h1, show ((z : F)) = algebraMap OF F z from rfl, HeightOneSpectrum.valuation_of_algebraMap]

lemma completed_level_eq (n : ℕ) (R : Place) (hR : R.asIdeal ≠ Q) :
    completed (levelOrder n) R = completed (orderLattice : Set D) R := by
  apply Set.Subset.antisymm (closure_mono (Set.image_mono (levelOrder_sub_O n)))
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨y, hy, rfl⟩
  choose t ht using exists_approx_one n R hR
  let s : ℕ → F := fun m => ((etaQ ^ (n+1) * t m : OF) : F)
  have hlim : Filter.Tendsto (fun m => algebraMap F (LocalField R) (s m)) Filter.atTop
      (𝓝 (1 : LocalField R)) := by
    rw [← tendsto_sub_nhds_zero_iff, (Valued.hasBasis_nhds_zero (LocalField R) ℤᵐ⁰).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := zm_eventually_lt 1 _ (emb_unit_ne_zero_H γ)
    filter_upwards [Filter.Ici_mem_atTop N] with m hm
    show _ < _
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have he : algebraMap F (LocalField R) (s m) - 1 = algebraMap F (LocalField R) (((-(1 - etaQ ^ (n+1) * t m)) : OF) : F) := by
      simp only [s, map_neg, map_sub, map_one]; push_cast; ring
    rw [he, v_alg_OF, Valuation.map_neg]
    exact lt_of_le_of_lt (ht m) (by simpa using hN m hm)
  have hmem : ∀ m, localize R (s m • y) ∈ localize R '' levelOrder n := by
    intro m
    refine ⟨s m • y, ?_, rfl⟩
    have : s m • y = etaF ^ (n+1) • ((t m : OF) • y) := by
      rw [smul_OF_D'', smul_smul]; simp [s]
    rw [this]
    exact eta_pow_smul_mem_level n _ (Submodule.smul_mem _ _ hy)
  have hc : Filter.Tendsto (fun m => localize R (s m • y)) Filter.atTop (𝓝 (localize R y)) := by
    have := ((continuous_smul_local R (localize R y)).tendsto 1).comp hlim
    simp only [one_smul] at this
    refine this.congr (fun m => ?_)
    simp [localize_smul_H]
  exact mem_closure_of_tendsto hc (Filter.Eventually.of_forall hmem)

theorem level_away_Q (n : ℕ) (R : Place) (hR : R.asIdeal ≠ Q) :
    localConjugate R (completed (levelOrder n) R) (completed (orderLattice : Set D) R) := by
  refine ⟨1, ?_⟩
  rw [completed_level_eq n R hR]
  simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain Topology WithZero
open scoped Quaternion

lemma norm_two_Q2 : ‖(2:ℚ_[2])‖ = 2⁻¹ := by
  have := Padic.norm_p (p := 2); push_cast at this; exact this

lemma norm_le_pow_iff (p : ℚ_[2]) (k : ℕ) :
    ‖p‖ ≤ (1/2 : ℝ)^k ↔ ∃ b : ℤ_[2], p = 2^k * (b : ℚ_[2]) := by
  constructor
  · intro h
    have hb : ‖p / 2^k‖ ≤ 1 := by
      rw [norm_div, norm_pow, norm_two_Q2, div_le_one (by positivity)]
      calc ‖p‖ ≤ (1/2 : ℝ)^k := h
        _ = (2⁻¹ : ℝ)^k := by norm_num
    refine ⟨⟨p / 2^k, hb⟩, ?_⟩
    show p = 2^k * (p / 2^k)
    field_simp
  · rintro ⟨b, rfl⟩
    rw [norm_mul, norm_pow, norm_two_Q2]
    calc (2⁻¹ : ℝ)^k * ‖(b : ℚ_[2])‖ ≤ (2⁻¹)^k * 1 :=
          mul_le_mul_of_nonneg_left b.2 (by positivity)
      _ = (1/2)^k := by norm_num

lemma zm_lt_one_le (a : ℤᵐ⁰) (h : a < 1) : a ≤ exp (-1) := by
  by_cases ha : a = 0
  · rw [ha]; exact zero_le
  rw [← exp_log ha] at h ⊢
  rw [← exp_zero, exp_lt_exp] at h
  rw [exp_le_exp]; omega

variable {R : Place}

lemma v_coe_K5 (k : F) : Valued.v (algebraMap F (LocalField R) k) = R.valuation F k := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R k

lemma v_etaL (hR : R.asIdeal = Q) : Valued.v (algebraMap F (LocalField R) etaF) = exp (-1) := by
  rw [v_coe_K5]
  have h0 : R.valuation F etaF ≠ 0 := (Valuation.ne_zero_iff _).2 etaF_ne
  have h := norm_ed hR etaF etaF_ne
  rw [norm_ed_eta] at h
  have hl : log (R.valuation F etaF) = -1 := by
    apply zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    simp only; rw [← h]; norm_num
  rw [← exp_log h0, hl]

lemma mem_int_iff (hR : R.asIdeal = Q) (t : LocalField R) :
    t ∈ R.adicCompletionIntegers F ↔ ‖sigma1 hR t‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  constructor
  · exact ringHom_bounded hR (sigma1 hR : LocalField R →+* ℚ_[2]) t
  · intro h
    by_contra hv
    rw [not_le] at hv
    have ht0 : t ≠ 0 := by rintro rfl; simp at hv
    set ηL := algebraMap F (LocalField R) etaF with hηL
    have hη := v_etaL hR
    rw [← hηL] at hη
    have hη0 : ηL ≠ 0 := by
      intro h0; rw [h0, map_zero] at hη; exact exp_ne_zero hη.symm
    have hx : Valued.v t⁻¹ ≤ exp (-1) :=
      zm_lt_one_le _ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv)
    have hu : Valued.v (t⁻¹ * ηL⁻¹) ≤ 1 := by
      rw [map_mul, map_inv₀ _ ηL, hη]
      calc Valued.v t⁻¹ * (exp (-1))⁻¹ ≤ exp (-1) * (exp (-1))⁻¹ := mul_le_mul' hx le_rfl
        _ = 1 := mul_inv_cancel₀ exp_ne_zero
    have h1 := ringHom_bounded hR (sigma1 hR : LocalField R →+* ℚ_[2]) _ hu
    have hσ : sigma1 hR ηL = embedDyadic etaF := sigma1_alg hR etaF
    have hprod : sigma1 hR t * (sigma1 hR (t⁻¹ * ηL⁻¹) * sigma1 hR ηL) = 1 := by
      rw [← map_mul, ← map_mul]
      rw [show t * (t⁻¹ * ηL⁻¹ * ηL) = 1 by field_simp]
      exact map_one _
    have hn := congrArg norm hprod
    rw [norm_mul, norm_mul, hσ, norm_ed_eta, norm_one] at hn
    change ‖sigma1 hR (t⁻¹ * ηL⁻¹)‖ ≤ 1 at h1
    nlinarith [norm_nonneg (sigma1 hR t), norm_nonneg (sigma1 hR (t⁻¹ * ηL⁻¹)),
      mul_le_mul h h1 (norm_nonneg _) zero_le_one]

def LamN (n : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℚ_[2]) :=
  {a | (∀ i j, ‖a i j‖ ≤ 1) ∧ ‖a 0 1‖ ≤ (1/2 : ℝ)^(n+1) ∧ ‖a 1 0‖ ≤ 1/2}

lemma isClopen_normLe (i j : Fin 2) (r : ℝ) (hr : 0 < r) :
    IsClopen {a : Matrix (Fin 2) (Fin 2) ℚ_[2] | ‖a i j‖ ≤ r} := by
  have hc : Continuous (fun a : Matrix (Fin 2) (Fin 2) ℚ_[2] => a i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have : {a : Matrix (Fin 2) (Fin 2) ℚ_[2] | ‖a i j‖ ≤ r} =
      (fun a : Matrix (Fin 2) (Fin 2) ℚ_[2] => a i j) ⁻¹' Metric.closedBall 0 r := by
    ext a; simp
  rw [this]
  exact ⟨Metric.isClosed_closedBall.preimage hc,
    (IsUltrametricDist.isOpen_closedBall (0:ℚ_[2]) hr.ne').preimage hc⟩

lemma isClopen_LamN (n : ℕ) : IsClopen (LamN n) := by
  have h1 : {a : Matrix (Fin 2) (Fin 2) ℚ_[2] | ∀ i j, ‖a i j‖ ≤ 1} =
      ⋂ i, ⋂ j, {a | ‖a i j‖ ≤ 1} := by ext; simp
  have hA : IsClopen {a : Matrix (Fin 2) (Fin 2) ℚ_[2] | ∀ i j, ‖a i j‖ ≤ 1} := by
    rw [h1]; exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
      isClopen_normLe i j 1 one_pos
  have : LamN n = {a : Matrix (Fin 2) (Fin 2) ℚ_[2] | ∀ i j, ‖a i j‖ ≤ 1} ∩
      ({a | ‖a 0 1‖ ≤ (1/2 : ℝ)^(n+1)} ∩ {a | ‖a 1 0‖ ≤ 1/2}) := rfl
  rw [this]
  exact hA.inter ((isClopen_normLe 0 1 _ (by positivity)).inter (isClopen_normLe 1 0 _ (by norm_num)))

lemma mem_level_iff (n : ℕ) (x : D) (hx : x ∈ orderLattice) :
    x ∈ levelOrder n ↔ psi x ∈ LamN n := by
  constructor
  · rintro ⟨-, h01, h10⟩
    refine ⟨psi_O_int hx, (norm_le_pow_iff _ _).2 h01, ?_⟩
    have := (norm_le_pow_iff _ 1).2 (by simpa using h10)
    simpa using this
  · rintro ⟨-, h01, h10⟩
    refine ⟨hx, (norm_le_pow_iff _ _).1 h01, ?_⟩
    simpa using (norm_le_pow_iff _ 1).1 (by simpa using h10)

theorem e1_image_level (hR : R.asIdeal = Q) (n : ℕ) :
    e1 hR '' completed (levelOrder n) R = LamN n := by
  apply Set.Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    have h1 := image_closure_subset_closure_image (continuous_e1 hR) ⟨q, hq, rfl⟩
    refine closure_minimal ?_ (isClopen_LamN n).isClosed h1
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [e1_localize]
    exact (mem_level_iff n x hx.1).1 hx
  · intro a ha
    let m : Matrix (Fin 2) (Fin 2) ℤ_[2] := fun i j => ⟨a i j, ha.1 i j⟩
    have hdec := decomp_Z2 m
    have hea : e1 hR (fLoc hR (Ck m)) = a := by rw [e1_fLoc, ← hdec]
    refine ⟨fLoc hR (Ck m), ?_, hea⟩
    let U : Set (Fin 4 → ℤ_[2]) := (fun c => e1 hR (fLoc hR c)) ⁻¹' LamN n
    have hU : IsOpen U := (isClopen_LamN n).isOpen.preimage ((continuous_e1 hR).comp (continuous_fLoc hR))
    have hd : DenseRange (Pi.map (fun (_ : Fin 4) (n : ℤ) => (n : ℤ_[2]))) :=
      DenseRange.piMap (fun _ => PadicInt.denseRange_intCast)
    have hcU : Ck m ∈ U := by show e1 hR (fLoc hR (Ck m)) ∈ LamN n; rw [hea]; exact ha
    have h0 := hU.inter_closure ⟨hcU, hd (Ck m)⟩
    have h1 := image_closure_subset_closure_image (continuous_fLoc hR) ⟨Ck m, h0, rfl⟩
    refine closure_mono ?_ h1
    rintro _ ⟨c, ⟨hcU', ⟨k, rfl⟩⟩, rfl⟩
    obtain ⟨x, hxO, hx⟩ := fLoc_int hR k
    refine ⟨x, (mem_level_iff n x hxO).2 ?_, hx⟩
    rw [← e1_localize hR, hx]
    exact hcU'

noncomputable def conjQ (n : ℕ) : Matrix (Fin 2) (Fin 2) ℚ_[2] ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2] where
  toFun a := !![a 0 0, a 0 1 / 2^(n+1); 2^(n+1) * a 1 0, a 1 1]
  invFun a := !![a 0 0, 2^(n+1) * a 0 1; a 1 0 / 2^(n+1), a 1 1]
  left_inv a := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  right_inv a := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

lemma norm_two_pow_mul (k : ℕ) (p : ℚ_[2]) : ‖(2:ℚ_[2])^k * p‖ = (1/2 : ℝ)^k * ‖p‖ := by
  rw [norm_mul, norm_pow, norm_two_Q2]; norm_num

lemma norm_div_two_pow (k : ℕ) (p : ℚ_[2]) : ‖p / (2:ℚ_[2])^k‖ = 2^k * ‖p‖ := by
  rw [norm_div, norm_pow, norm_two_Q2, inv_pow, div_inv_eq_mul, mul_comm]

theorem level_at_Q (n : ℕ) (R : Place) (hR : R.asIdeal = Q) :
    ∃ e : LocalD R ≃ₐ[LocalField R] Matrix (Fin 2) (Fin 2) (LocalField R),
      e '' completed (levelOrder n) R = localStandard R (n+2) := by
  set σ := sigma1 hR with hσ
  let Φ : Matrix (Fin 2) (Fin 2) ℚ_[2] ≃+* Matrix (Fin 2) (Fin 2) (LocalField R) :=
    (conjQ n).trans σ.symm.mapMatrix
  have hΦ : ∀ b i j, Φ b i j = σ.symm (conjQ n b i j) := fun _ _ _ => rfl
  let E := (e1 hR).trans Φ
  have hcomm : ∀ t, E (algebraMap (LocalField R) (LocalD R) t) =
      algebraMap (LocalField R) (Matrix (Fin 2) (Fin 2) (LocalField R)) t := by
    intro t
    show Φ (e1 hR (algebraMap _ _ t)) = _
    rw [e1_alg]
    ext i j; rw [hΦ]
    have hss : ∀ t, σ.symm (sigma1 hR t) = t := fun t => σ.symm_apply_apply t
    fin_cases i <;> fin_cases j <;> simp [conjQ, Matrix.algebraMap_matrix_apply, hss]
  refine ⟨AlgEquiv.ofRingEquiv hcomm, ?_⟩
  have himg : (AlgEquiv.ofRingEquiv hcomm) '' completed (levelOrder n) R =
      Φ '' (e1 hR '' completed (levelOrder n) R) := by
    rw [Set.image_image]; rfl
  rw [himg, e1_image_level hR n]
  have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
  ext a; constructor
  · rintro ⟨b, ⟨hb, h01, h10⟩, rfl⟩
    refine ⟨fun i j => (mem_int_iff hR _).2 ?_, ?_⟩
    · rw [hΦ, RingEquiv.apply_symm_apply]
      fin_cases i <;> fin_cases j
      · simpa [conjQ] using hb 0 0
      · show ‖b 0 1 / 2^(n+1)‖ ≤ 1
        rw [norm_div_two_pow]
        calc (2:ℝ)^(n+1) * ‖b 0 1‖ ≤ 2^(n+1) * (1/2)^(n+1) :=
              mul_le_mul_of_nonneg_left h01 (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      · show ‖2^(n+1) * b 1 0‖ ≤ 1
        rw [norm_two_pow_mul]
        exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _) (hb 1 0)
      · simpa [conjQ] using hb 1 1
    · refine ⟨⟨σ.symm (b 1 0 / 2), (mem_int_iff hR _).2 ?_⟩, ?_⟩
      · rw [RingEquiv.apply_symm_apply, show b 1 0 / 2 = b 1 0 / 2^1 by ring, norm_div_two_pow]
        linarith
      · show Φ b 1 0 = 2^(n+2) * σ.symm (b 1 0 / 2)
        rw [hΦ]
        apply σ.injective
        rw [RingEquiv.apply_symm_apply, map_mul, map_pow, map_ofNat, RingEquiv.apply_symm_apply]
        show 2^(n+1) * b 1 0 = _
        field_simp; ring
  · rintro ⟨hint, c, hc⟩
    have hn : ∀ i j, ‖σ (a i j)‖ ≤ 1 := fun i j => (mem_int_iff hR _).1 (hint i j)
    have hcn : ‖σ (c : LocalField R)‖ ≤ 1 := (mem_int_iff hR _).1 c.2
    refine ⟨!![σ (a 0 0), 2^(n+1) * σ (a 0 1); 2 * σ c, σ (a 1 1)], ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · simpa using hn 0 0
      · show ‖2^(n+1) * σ (a 0 1)‖ ≤ 1
        rw [norm_two_pow_mul]
        exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (norm_nonneg _) (hn 0 1)
      · show ‖2 * σ c‖ ≤ 1
        rw [norm_mul, norm_two_Q2]; linarith [norm_nonneg (σ (c : LocalField R))]
      · simpa using hn 1 1
    · show ‖2^(n+1) * σ (a 0 1)‖ ≤ _
      rw [norm_two_pow_mul]
      calc (1/2 : ℝ)^(n+1) * ‖σ (a 0 1)‖ ≤ (1/2)^(n+1) * 1 :=
            mul_le_mul_of_nonneg_left (hn 0 1) (by positivity)
        _ = _ := mul_one _
    · show ‖2 * σ c‖ ≤ _
      rw [norm_mul, norm_two_Q2]; linarith [norm_nonneg (σ (c : LocalField R))]
    · refine Matrix.ext fun i j => ?_
      rw [hΦ]
      apply σ.injective
      rw [RingEquiv.apply_symm_apply]
      fin_cases i <;> fin_cases j <;> simp [conjQ]
      rw [hc, map_mul, map_pow, map_ofNat]; ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower

theorem level_order_is_eichler_K (n : ℕ) : eichlerLevel (levelOrder n) (n+2) :=
  ⟨levelOrder_isOrder n, levelOrder_inter n, fun R hR => level_at_Q n R hR,
    fun R hR => level_away_Q n R hR⟩

end RamanujanLiftTower136.Tower


