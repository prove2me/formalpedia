-- Prove2me | solution 1 for LoPopescuCC.Dilution.degenerate_eq_singlets_tensor
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:02:06.609939+00:00
-- url     : https://prove2.me/submissions/cf0fb404-8845-47d8-bdd5-14a5436ed138

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_a5.hex_25.Def_LoPopescuCC_Dilution_singletPow
import Definitions.hex_3b.hex_98.Def_LoPopescuCC_Dilution_schmidtRank
import Definitions.hex_53.hex_ec.Def_LoPopescuCC_Dilution_IsSchmidtDegenerate
import Definitions.hex_4a.hex_89.Def_LoPopescuCC_Dilution_pairTensor
import Definitions.hex_4a.hex_3a.Def_LoPopescuCC_Dilution_bilocal

open scoped Matrix ComplexConjugate ComplexOrder


open LoPopescuCC.Dilution

lemma blocks {a Q : Type} [Fintype a] [DecidableEq a] [Fintype Q] (S : Finset a) (ev : a → ℝ)
    (hdiv : ∀ μ : ℝ, Fintype.card Q ∣ (S.filter (fun s => ev s = μ)).card) :
    ∃ (m : ℕ) (E : S ≃ Fin m × Q) (σ : Fin m → ℝ), ∀ s : S, ev s = σ (E s).1 := by
  classical
  let V := S.image ev
  let f : S → V := fun s => ⟨ev s, Finset.mem_image_of_mem ev s.2⟩
  let k : V → ℕ := fun μ => (S.filter (fun s => ev s = μ.1)).card / Fintype.card Q
  have hfib : ∀ μ : V, Fintype.card {s : S // f s = μ} = Fintype.card (Fin (k μ) × Q) := by
    intro μ
    rw [Fintype.card_prod, Fintype.card_fin, Nat.div_mul_cancel (hdiv μ.1)]
    rw [Fintype.card_subtype]
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      have := congrArg Subtype.val hy
      simpa [f] using this
    · rintro ⟨hx, hμ⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      apply Subtype.ext
      simpa [f] using hμ
  let e1 : S ≃ Σ μ : V, {s : S // f s = μ} := (Equiv.sigmaFiberEquiv f).symm
  let e2 : (Σ μ : V, {s : S // f s = μ}) ≃ Σ μ : V, Fin (k μ) × Q :=
    Equiv.sigmaCongrRight fun μ => Fintype.equivOfCardEq (hfib μ)
  let e3 : (Σ μ : V, Fin (k μ) × Q) ≃ (Σ μ : V, Fin (k μ)) × Q :=
    (Equiv.sigmaProdDistrib (fun μ : V => Fin (k μ)) Q).symm
  let e4 : (Σ μ : V, Fin (k μ)) ≃ Fin (Fintype.card (Σ μ : V, Fin (k μ))) := Fintype.equivFin _
  refine ⟨_, e1.trans (e2.trans (e3.trans (Equiv.prodCongr e4 (Equiv.refl Q)))),
    fun l => ((e4.symm l).1 : ℝ), fun s => ?_⟩
  simp [e1, e2, e3, e4, Equiv.sigmaProdDistrib, f]

lemma iso_ext {a κ : Type} [Fintype a] [DecidableEq a] [Fintype κ] [DecidableEq κ]
    (hcard : Fintype.card κ ≤ Fintype.card a) (P : κ → Prop) [DecidablePred P]
    (f : κ → EuclideanSpace ℂ a)
    (hf : ∀ k k', P k → P k' → inner ℂ (f k) (f k') = if k = k' then 1 else 0) :
    ∃ V : Matrix a κ ℂ, Vᴴ * V = 1 ∧ ∀ k, P k → ∀ x, V x k = f k x := by
  classical
  let ι := κ ⊕ Fin (Fintype.card a - Fintype.card κ)
  have hι : Module.finrank ℂ (EuclideanSpace ℂ a) = Fintype.card ι := by
    simp only [finrank_euclideanSpace, ι, Fintype.card_sum, Fintype.card_fin]
    omega
  let v : ι → EuclideanSpace ℂ a := Sum.elim f 0
  let s : Set ι := {i | ∃ k, i = Sum.inl k ∧ P k}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, k, rfl, hk⟩ ⟨j, k', rfl, hk'⟩
    simp only [Set.domRestrict_apply, v, Sum.elim_inl, Subtype.mk.injEq, Sum.inl.injEq]
    rw [hf k k' hk hk']
    by_cases h : k = k'
    · simp [h]
    · simp [h]; exact fun e => h (Sum.inl_injective e)
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hι
  refine ⟨Matrix.of fun x k => b (Sum.inl k) x, ?_, fun k hk x => ?_⟩
  · ext k k'
    have := orthonormal_iff_ite.mp b.orthonormal (Sum.inl k) (Sum.inl k')
    simp only [PiLp.inner_apply, RCLike.inner_apply, Sum.inl.injEq] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 : (if (Sum.inl k : ι) = Sum.inl k' then (1:ℂ) else 0) = if k = k' then 1 else 0 := by
      by_cases h : k = k' <;> simp [h]
    rw [h2] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Matrix.conjTranspose_apply, mul_comm]
  · simp [hb (Sum.inl k) ⟨k, rfl, hk⟩, v]

lemma schmidt_core {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (v : EuclideanSpace ℂ (a × b)) :
    let hA := Matrix.isHermitian_mul_conjTranspose_self (coeffMatrix v)
    let u := hA.eigenvectorBasis
    let ev := hA.eigenvalues
    let w : a → b → ℂ := fun s y => ∑ x, conj (u s x) * v (x, y)
    (∀ s t, ∑ y, conj (w s y) * w t y = (ev s : ℂ) * (if t = s then 1 else 0)) ∧
    (∀ s, 0 ≤ ev s) ∧ (∀ s, ev s = 0 → ∀ y, w s y = 0) ∧
    (∀ x y, v (x, y) = ∑ s, u s x * w s y) := by
  intro hA u ev w
  set M := coeffMatrix v with hM
  have hAentry : ∀ x x', (M * Mᴴ) x x' = ∑ h, v (x, h) * conj (v (x', h)) := by
    intro x x'; simp [hM, coeffMatrix, Matrix.mul_apply]
  have hAu : ∀ s x, ∑ x', (M * Mᴴ) x x' * u s x' = (ev s : ℂ) * u s x := by
    intro s x
    have := congrFun (hA.mulVec_eigenvectorBasis s) x
    simpa [Matrix.mulVec, dotProduct, u, ev] using this
  have F1 : ∀ s t, ∑ y, conj (w s y) * w t y = (ev s : ℂ) * (if t = s then 1 else 0) := by
    intro s t
    have hon := orthonormal_iff_ite.mp u.orthonormal t s
    simp only [PiLp.inner_apply, RCLike.inner_apply] at hon
    have e1 : ∑ y, conj (w s y) * w t y =
        ∑ x', conj (u t x') * ∑ x, (M * Mᴴ) x' x * u s x := by
      simp only [w, hAentry, map_sum, map_mul, Complex.conj_conj,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [e1]
    simp only [hAu]
    rw [← hon, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have F2 : ∀ s, (ev s = ∑ y, Complex.normSq (w s y)) := by
    intro s
    have h := F1 s s
    simp only [if_true, mul_one] at h
    apply Complex.ofReal_injective
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
  have hev0 : ∀ s, 0 ≤ ev s := fun s => by
    rw [F2 s]; exact Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _
  have hw0 : ∀ s, ev s = 0 → ∀ y, w s y = 0 := by
    intro s hs y
    rw [F2 s] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (w s y))).mp hs y
      (Finset.mem_univ y)
    exact Complex.normSq_eq_zero.mp this
  have F3 : ∀ x y, v (x, y) = ∑ s, u s x * w s y := by
    intro x y
    have h := congrArg (fun z : EuclideanSpace ℂ a => z x)
      (u.sum_repr' (WithLp.toLp 2 (fun x => v (x, y))))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [w, Finset.sum_mul]
    rw [mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    ring
  exact ⟨F1, hev0, hw0, F3⟩

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (r L : ℕ) (v : EuclideanSpace ℂ (a × b)) (hdeg : IsSchmidtDegenerate (2 ^ r) v) (hrank : schmidtRank v ≤ 2 ^ r * L) (hLa : 2 ^ r * L ≤ Fintype.card a) (hLb : 2 ^ r * L ≤ Fintype.card b) : ∃ (VA : Matrix a (QAlgorithms.Qubits r × Fin L) ℂ) (VB : Matrix b (QAlgorithms.Qubits r × Fin L) ℂ) (Γ : EuclideanSpace ℂ (Fin L × Fin L)), VAᴴ * VA = 1 ∧ VBᴴ * VB = 1 ∧ v = bilocal VA VB (pairTensor (singletPow r) Γ) ∧ 2 ^ r * schmidtRank Γ = schmidtRank v := by
  classical
  obtain ⟨F1, hev0, hw0, F3⟩ := schmidt_core v
  set hA := Matrix.isHermitian_mul_conjTranspose_self (coeffMatrix v) with hhA
  set u := hA.eigenvectorBasis with hu
  set ev := hA.eigenvalues with hev
  set w : a → b → ℂ := fun s y => ∑ x, conj (u s x) * v (x, y) with hw
  set S := Finset.univ.filter (fun s => ev s ≠ 0) with hS
  have hdiv : ∀ μ : ℝ, Fintype.card (QAlgorithms.Qubits r) ∣
      (S.filter (fun s => ev s = μ)).card := by
    intro μ
    have hc : Fintype.card (QAlgorithms.Qubits r) = 2 ^ r := by simp
    rw [hc]
    by_cases hμ : μ = 0
    · have : S.filter (fun s => ev s = μ) = ∅ := by
        ext s; simp [hS, hμ]
      rw [this]; simp
    · have : S.filter (fun s => ev s = μ) = Finset.univ.filter (fun s => ev s = μ) := by
        ext s; simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by rw [h]; exact hμ, h⟩
      rw [this]
      exact hdeg μ hμ
  obtain ⟨m, E, σ, hσ⟩ := blocks S ev hdiv
  have hcardS : S.card = m * 2 ^ r := by
    have := Fintype.card_congr E
    simpa using this
  have hrankv : schmidtRank v = S.card := by
    unfold schmidtRank
    rw [← Matrix.rank_self_mul_conjTranspose, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hmL : m ≤ L := by
    have h1 : 2 ^ r * m ≤ 2 ^ r * L := by rw [mul_comm, ← hcardS, ← hrankv]; exact hrank
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmL
  -- notation
  let sidx : QAlgorithms.Qubits r → Fin m → a := fun x l => (E.symm (l, x)).1
  have hsinj : ∀ x x' l l', sidx x l = sidx x' l' → x = x' ∧ l = l' := by
    intro x x' l l' h
    have := E.symm.injective (Subtype.ext h)
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2, this.1⟩
  have hsσ : ∀ x l, ev (sidx x l) = σ l := by
    intro x l
    have := hσ (E.symm (l, x))
    simpa using this
  have hσpos : ∀ (x : QAlgorithms.Qubits r) (l : Fin m), 0 < σ l := by
    intro x l
    rw [← hsσ x l]
    have hmem := (E.symm (l, x)).2
    simp only [hS, Finset.mem_filter] at hmem
    exact lt_of_le_of_ne (hev0 _) (Ne.symm hmem.2)
  let neg : QAlgorithms.Qubits r → QAlgorithms.Qubits r := fun x i => !x i
  have hneg : ∀ x, neg (neg x) = x := fun x => by funext i; simp [neg]
  let sgn : QAlgorithms.Qubits r → ℝ := fun x => (-1) ^ (Finset.univ.filter fun i => x i = true).card
  have hsgn : ∀ x, sgn x * sgn x = 1 := fun x => by
    simp only [sgn, ← mul_pow]; norm_num
  let fA : QAlgorithms.Qubits r × Fin (m + d) → EuclideanSpace ℂ a := fun k =>
    if h : k.2.val < m then u (sidx k.1 ⟨k.2, h⟩) else 0
  let cB : QAlgorithms.Qubits r → Fin m → ℝ := fun x l => sgn (neg x) * (Real.sqrt (σ l))⁻¹
  let fB : QAlgorithms.Qubits r × Fin (m + d) → EuclideanSpace ℂ b := fun k =>
    if h : k.2.val < m then (cB k.1 ⟨k.2, h⟩ : ℂ) • WithLp.toLp 2 (w (sidx (neg k.1) ⟨k.2, h⟩))
    else 0
  have hcardκ : Fintype.card (QAlgorithms.Qubits r × Fin (m + d)) = 2 ^ r * (m + d) := by simp
  obtain ⟨VA, hVA, hVAf⟩ := iso_ext (hcardκ ▸ hLa) (fun k => k.2.val < m) fA (by
    rintro ⟨x, l⟩ ⟨x', l'⟩ hk hk'
    simp only at hk hk'
    simp only [fA, dif_pos hk, dif_pos hk']
    rw [orthonormal_iff_ite.mp u.orthonormal]
    by_cases h : (x, l) = (x', l')
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [if_neg h, if_neg]
      intro hs
      obtain ⟨h1, h2⟩ := hsinj _ _ _ _ hs
      apply h
      simp only [Fin.mk.injEq] at h2
      rw [h1, Fin.ext h2])
  obtain ⟨VB, hVB, hVBf⟩ := iso_ext (hcardκ ▸ hLb) (fun k => k.2.val < m) fB (by
    rintro ⟨x, l⟩ ⟨x', l'⟩ hk hk'
    simp only at hk hk'
    simp only [fB, dif_pos hk, dif_pos hk', inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [PiLp.inner_apply, RCLike.inner_apply, PiLp.toLp_apply]
    have hF := F1 (sidx (neg x) ⟨l, hk⟩) (sidx (neg x') ⟨l', hk'⟩)
    rw [Finset.sum_congr rfl (fun y _ => mul_comm _ _), hF]
    by_cases h : (x, l) = (x', l')
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [if_true, mul_one, hsσ]
      have hp := hσpos x ⟨l, hk⟩
      have hs := Real.sq_sqrt hp.le
      have hsp : 0 < Real.sqrt (σ ⟨l, hk⟩) := Real.sqrt_pos.mpr hp
      have : cB x ⟨l, hk⟩ * cB x ⟨l, hk⟩ * σ ⟨l, hk⟩ = 1 := by
        simp only [cB]
        have := hsgn (neg x)
        field_simp
        nlinarith
      rw [← mul_assoc]
      exact_mod_cast this
    · have hne : ¬ (sidx (neg x') ⟨l', hk'⟩ = sidx (neg x) ⟨l, hk⟩) := by
        intro hs
        obtain ⟨h1, h2⟩ := hsinj _ _ _ _ hs
        apply h
        simp only [Fin.mk.injEq] at h2
        rw [show x = x' by rw [← hneg x, ← hneg x', h1], Fin.ext h2]
      rw [if_neg h, if_neg hne]
      ring)
  let γ : Fin (m + d) → ℂ := fun l =>
    if h : l.val < m then ((Real.sqrt (2 ^ r) * Real.sqrt (σ ⟨l, h⟩) : ℝ) : ℂ) else 0
  let Γ : EuclideanSpace ℂ (Fin (m + d) × Fin (m + d)) :=
    WithLp.toLp 2 (fun z => if z.1 = z.2 then γ z.1 else 0)
  have hγ : ∀ l : Fin (m + d), γ l ≠ 0 ↔ l.val < m := by
    intro l
    by_cases h : l.val < m
    · simp only [γ, dif_pos h, h, iff_true, ne_eq, Complex.ofReal_eq_zero]
      have := hσpos (fun _ => false) ⟨l, h⟩
      positivity
    · simp [γ, h]
  refine ⟨VA, VB, Γ, hVA, hVB, ?_, ?_⟩
  · ext ⟨i, j⟩
    let T : QAlgorithms.Qubits r × Fin (m + d) → ℂ := fun p =>
      VA i p * VB j (neg p.1, p.2) *
        (((Real.sqrt (2 ^ r))⁻¹ : ℂ) * (-1) ^ (Finset.univ.filter fun t => p.1 t = true).card) *
        γ p.2
    have hin : ∀ p : QAlgorithms.Qubits r × Fin (m + d),
        ∑ q : QAlgorithms.Qubits r × Fin (m + d), VA i p * VB j q *
          (singletPow r (p.1, q.1) * Γ (p.2, q.2)) = T p := by
      intro p
      rw [Finset.sum_eq_single (neg p.1, p.2)]
      · have : ∀ t, (neg p.1) t = !p.1 t := fun t => rfl
        simp only [singletPow, Γ, PiLp.toLp_apply, this, implies_true, if_true, T]
        ring
      · rintro ⟨y, l'⟩ _ hq
        by_cases hy : y = neg p.1
        · have hl : ¬ p.2 = l' := by
            intro hl; apply hq; rw [hy, hl]
          simp [Γ, hl]
        · have : ¬ ∀ t, y t = !p.1 t := by
            intro h; apply hy; funext t; exact h t
          simp [singletPow, this]
      · simp
    have hR : (bilocal VA VB (pairTensor (singletPow r) Γ)) (i, j) = ∑ p, T p := by
      simp only [bilocal, pairTensor, PiLp.toLp_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hin p]
    rw [hR, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_add]
    have hz : ∀ x (l : Fin d), T (x, Fin.natAdd m l) = 0 := by
      intro x l
      have : ¬ (Fin.natAdd m l).val < m := by simp
      simp [T, γ, this]
    have hmain : ∀ x (l : Fin m), T (x, Fin.castAdd d l) = u (sidx x l) i * w (sidx x l) j := by
      intro x l
      have hl : (Fin.castAdd d l).val < m := by simp
      have hA' := hVAf (x, Fin.castAdd d l) hl i
      have hB' := hVBf (neg x, Fin.castAdd d l) hl j
      simp only [fA, fB, dif_pos hl, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul] at hA' hB'
      have hl' : (⟨(Fin.castAdd d l).val, hl⟩ : Fin m) = l := Fin.ext (by simp)
      simp only [hl', hneg] at hA' hB'
      simp only [T, hA', hB', γ, dif_pos hl, hl']
      have hp := hσpos x l
      have hsp : 0 < Real.sqrt (σ l) := Real.sqrt_pos.mpr hp
      have h2 : 0 < Real.sqrt ((2 : ℝ) ^ r) := Real.sqrt_pos.mpr (by positivity)
      have key : cB (neg x) l * ((Real.sqrt (2 ^ r))⁻¹ * sgn x) * (Real.sqrt (2 ^ r) * Real.sqrt (σ l)) = 1 := by
        simp only [cB, hneg]
        have := hsgn x
        field_simp
        linarith
      have key' : ((cB (neg x) l : ℝ) : ℂ) * (((Real.sqrt (2 ^ r))⁻¹ : ℂ) *
          (-1) ^ (Finset.univ.filter fun t => x t = true).card) *
          ((Real.sqrt (2 ^ r) * Real.sqrt (σ l) : ℝ) : ℂ) = 1 := by
        have := congrArg (fun z : ℝ => (z : ℂ)) key
        simp only [sgn] at this
        push_cast at this ⊢
        exact this
      linear_combination (u (sidx x l) i * w (sidx x l) j) * key'
    simp only [hz, hmain, Finset.sum_const_zero, add_zero]
    rw [F3 i j]
    symm
    let g : a → ℂ := fun s => u s i * w s j
    calc ∑ x, ∑ l, g (sidx x l) = ∑ q : Fin m × QAlgorithms.Qubits r, g (E.symm q).1 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = ∑ s : S, g s := Equiv.sum_comp E.symm (fun s => g s.1)
      _ = ∑ s ∈ S, g s := Finset.sum_coe_sort S g
      _ = ∑ s, g s := by
          rw [hS, Finset.sum_filter]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs with h
          · rfl
          · simp [g, hw0 s (not_not.mp h) j]
  · have hdiagΓ : coeffMatrix Γ = Matrix.diagonal γ := by
      ext l l'
      simp only [coeffMatrix, Γ, Matrix.of_apply, PiLp.toLp_apply, Matrix.diagonal_apply]
    unfold schmidtRank at hrankv ⊢
    rw [hdiagΓ, Matrix.rank_diagonal, Fintype.card_subtype, hrankv, hcardS]
    have : (Finset.univ.filter fun l : Fin (m + d) => γ l ≠ 0) =
        Finset.univ.filter fun l : Fin (m + d) => l.val < m := by
      ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hγ]
    rw [this, Fin.card_filter_val_lt]
    rw [min_eq_right (by omega)]
    ring
