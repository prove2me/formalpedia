-- Prove2me | solution 1 for BPQMLDPC.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:41:48.41674+00:00
-- url     : https://prove2.me/submissions/e567ba97-f3d8-48f8-8a43-43dc6ca90176

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Theorems.hex_a8.hex_82.Thm_QaryBPQM_lemma_25
import Theorems.hex_c3.hex_07.Thm_BPQMLDPC_lemma_16

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology MatrixOrder

namespace L24

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma herm_of_nonneg {A : Matrix ι ι ℂ} (h : 0 ≤ A) : Aᴴ = A :=
  (Matrix.nonneg_iff_posSemidef.1 h).1

lemma proj_sqrt (P ρ : Matrix ι ι ℂ) (hP : Pᴴ = P) (hPP : P * P = P) (hρ : 0 ≤ ρ)
    (hPρ : P * ρ = ρ) : P * CFC.sqrt ρ = CFC.sqrt ρ := by
  have hρH : ρᴴ = ρ := herm_of_nonneg hρ
  have hρP : ρ * P = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hP, hρH] at this
  have hcomm : Commute ρ P := by
    show ρ * P = P * ρ
    rw [hPρ, hρP]
  have hsc : Commute (CFC.sqrt ρ) P := hcomm.cfcₙ_nnreal NNReal.sqrt
  set s := CFC.sqrt ρ with hsdef
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg ρ
  have hsH : sᴴ = s := herm_of_nonneg hs0
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPP]; abel
  have hX : ((1 - P) * s)ᴴ * ((1 - P) * s) = 0 := by
    rw [Matrix.conjTranspose_mul, hsH, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
    have hsc' : s * (1 - P) = (1 - P) * s := by
      rw [mul_sub, sub_mul, mul_one, one_mul, hsc.eq]
    calc s * (1 - P) * ((1 - P) * s) = (1 - P) * s * ((1 - P) * s) := by rw [hsc']
      _ = (1 - P) * (s * (1 - P)) * s := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * ((1 - P) * s) * s := by rw [hsc']
      _ = ((1 - P) * (1 - P)) * (s * s) := by simp only [Matrix.mul_assoc]
      _ = (1 - P) * ρ := by rw [hQQ, hss]
      _ = 0 := by rw [sub_mul, one_mul, hPρ, sub_self]
  have hX0 := Matrix.conjTranspose_mul_self_eq_zero.1 hX
  have : s - P * s = 0 := by rw [← hX0, sub_mul, one_mul]
  exact (sub_eq_zero.1 this).symm

lemma sqrt_conj (V : Matrix ι' ι ℂ) (hV : V * Vᴴ * V = V) (ρ : Matrix ι ι ℂ) (hρ : 0 ≤ ρ)
    (hPρ : Vᴴ * V * ρ = ρ) : CFC.sqrt (V * ρ * Vᴴ) = V * CFC.sqrt ρ * Vᴴ := by
  have hP : (Vᴴ * V)ᴴ = Vᴴ * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    calc (Vᴴ * V) * (Vᴴ * V) = Vᴴ * (V * Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hV]
  have hPs := proj_sqrt (Vᴴ * V) ρ hP hPP hρ hPρ
  have hs0 : 0 ≤ CFC.sqrt ρ := CFC.sqrt_nonneg ρ
  have hpos : 0 ≤ V * CFC.sqrt ρ * Vᴴ :=
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hs0).mul_mul_conjTranspose_same V)
  apply CFC.sqrt_unique _ hpos
  calc V * CFC.sqrt ρ * Vᴴ * (V * CFC.sqrt ρ * Vᴴ)
      = V * (CFC.sqrt ρ * (Vᴴ * V * CFC.sqrt ρ)) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (CFC.sqrt ρ * CFC.sqrt ρ) * Vᴴ := by rw [hPs]
    _ = V * ρ * Vᴴ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ]

lemma rootFid_conj (V : Matrix ι' ι ℂ) (hV : V * Vᴴ * V = V) (ρ σ : Matrix ι ι ℂ) (hρ : 0 ≤ ρ)
    (hσ : 0 ≤ σ) (hPρ : Vᴴ * V * ρ = ρ) (hPσ : Vᴴ * V * σ = σ) :
    rootFid (V * ρ * Vᴴ) (V * σ * Vᴴ) = rootFid ρ σ := by
  have hP : (Vᴴ * V)ᴴ = Vᴴ * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP : (Vᴴ * V) * (Vᴴ * V) = Vᴴ * V := by
    calc (Vᴴ * V) * (Vᴴ * V) = Vᴴ * (V * Vᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * V := by rw [hV]
  unfold rootFid
  rw [sqrt_conj V hV ρ hρ hPρ]
  set s := CFC.sqrt ρ with hsdef
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg ρ
  have hsH : sᴴ = s := herm_of_nonneg hs0
  have hPs : Vᴴ * V * s = s := proj_sqrt (Vᴴ * V) ρ hP hPP hρ hPρ
  have hsP : s * (Vᴴ * V) = s := by
    have := congrArg Matrix.conjTranspose hPs
    rwa [Matrix.conjTranspose_mul, hP, hsH] at this
  have e : V * s * Vᴴ * (V * σ * Vᴴ) * (V * s * Vᴴ) = V * (s * σ * s) * Vᴴ := by
    calc V * s * Vᴴ * (V * σ * Vᴴ) * (V * s * Vᴴ)
        = V * ((s * (Vᴴ * V)) * σ * ((Vᴴ * V) * s)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (s * σ * s) * Vᴴ := by rw [hsP, hPs]
  rw [e]
  have hX0 : 0 ≤ s * σ * s := by
    have := (Matrix.nonneg_iff_posSemidef.1 hσ).conjTranspose_mul_mul_same s
    rw [hsH] at this
    exact Matrix.nonneg_iff_posSemidef.2 this
  have hPX : Vᴴ * V * (s * σ * s) = s * σ * s := by
    rw [← mul_assoc, ← mul_assoc, hPs]
  rw [sqrt_conj V hV _ hX0 hPX]
  have hPY := proj_sqrt (Vᴴ * V) (s * σ * s) hP hPP hX0 hPX
  congr 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPY]

/-- the channel fidelity is invariant under isometric equivalence -/
lemma chanFid_iso {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (W' : ZMod q → Matrix ι' ι' ℂ)
    (h : IsIsoEquiv W W') (hW0 : ∀ j, 0 ≤ W j) : chanFid W' = chanFid W := by
  obtain ⟨V, hV, hPW, hW'⟩ := h
  unfold chanFid
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro u' _
  rw [hW' u, hW' u']
  exact rootFid_conj V hV _ _ (hW0 u) (hW0 u') (hPW u) (hPW u')

/-- the channel fidelity is invariant under relabelling the inputs by a bijection -/
lemma chanFid_equiv {q : ℕ} [NeZero q] (W : ZMod q → Matrix ι ι ℂ) (e : ZMod q ≃ ZMod q) :
    chanFid (fun l => W (e l)) = chanFid W := by
  unfold chanFid
  congr 1
  have h1 : ∀ (F : ZMod q → ZMod q → ℝ), ∑ u : ZMod q, ∑ u' ∈ Finset.univ.erase u, F u u' =
      ∑ u : ZMod q, ∑ u' : ZMod q, F u u' - ∑ u : ZMod q, F u u := by
    intro F
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ u)]
  rw [h1 (fun u u' => rootFid (W (e u)) (W (e u'))), h1 (fun u u' => rootFid (W u) (W u'))]
  congr 1
  · rw [← e.sum_comp (fun v => ∑ u' : ZMod q, rootFid (W v) (W u'))]
    apply Finset.sum_congr rfl
    intro u _
    exact e.sum_comp (fun v' => rootFid (W (e u)) (W v'))
  · exact e.sum_comp (fun v => rootFid (W v) (W v))

lemma chanFid_mul {q : ℕ} [NeZero q] (hq : q.Prime) (W : ZMod q → Matrix ι ι ℂ) (a : ZMod q)
    (ha : a ≠ 0) : chanFid (mulChan W a) = chanFid W := by
  haveI := Fact.mk hq
  have ha' : a⁻¹ ≠ 0 := inv_ne_zero ha
  exact chanFid_equiv W (Equiv.mulLeft₀ a⁻¹ ha')

lemma iso_mul {q : ℕ} (H : ZMod q → Matrix ι ι ℂ) (W : ZMod q → Matrix ι' ι' ℂ)
    (h : IsIsoEquiv H W) (a : ZMod q) : IsIsoEquiv (mulChan H a) (mulChan W a) := by
  obtain ⟨V, hV, hP, hW⟩ := h
  exact ⟨V, hV, fun j => hP _, fun j => hW _⟩

variable {κ₁ κ₂ ι₁ ι₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

lemma kron_partial_iso (V₁ : Matrix ι₁ κ₁ ℂ) (V₂ : Matrix ι₂ κ₂ ℂ) (h₁ : V₁ * V₁ᴴ * V₁ = V₁)
    (h₂ : V₂ * V₂ᴴ * V₂ = V₂) : (V₁ ⊗ₖ V₂) * (V₁ ⊗ₖ V₂)ᴴ * (V₁ ⊗ₖ V₂) = V₁ ⊗ₖ V₂ := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁, h₂]

lemma iso_bit {q : ℕ} (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ)
    (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : IsIsoEquiv H₁ W₁) (h₂ : IsIsoEquiv H₂ W₂) :
    IsIsoEquiv (bitComb H₁ H₂) (bitComb W₁ W₂) := by
  obtain ⟨V₁, hV₁, hP₁, hW₁⟩ := h₁
  obtain ⟨V₂, hV₂, hP₂, hW₂⟩ := h₂
  refine ⟨V₁ ⊗ₖ V₂, kron_partial_iso V₁ V₂ hV₁ hV₂, fun j => ?_, fun j => ?_⟩
  · simp only [bitComb]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hP₁, hP₂]
  · simp only [bitComb]
    rw [hW₁, hW₂, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]

lemma iso_check {q : ℕ} [NeZero q] (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ)
    (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : IsIsoEquiv H₁ W₁) (h₂ : IsIsoEquiv H₂ W₂) :
    IsIsoEquiv (checkComb H₁ H₂) (checkComb W₁ W₂) := by
  obtain ⟨V₁, hV₁, hP₁, hW₁⟩ := h₁
  obtain ⟨V₂, hV₂, hP₂, hW₂⟩ := h₂
  refine ⟨V₁ ⊗ₖ V₂, kron_partial_iso V₁ V₂ hV₁ hV₂, fun j => ?_, fun j => ?_⟩
  · simp only [checkComb]
    rw [Matrix.mul_smul, Matrix.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hP₁, hP₂]
  · simp only [checkComb]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [hW₁, hW₂, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]

lemma pureDM_nonneg (v : EuclideanSpace ℂ ι) : 0 ≤ pureDM v := by
  apply Matrix.nonneg_iff_posSemidef.2
  have : pureDM v = Matrix.vecMulVec (fun a => v a) (star (fun a => v a)) := by
    ext a b; simp [pureDM, Matrix.vecMulVec_apply]
  rw [this]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma single_nonneg {X : Type} [Fintype X] [DecidableEq X] (x : X) :
    0 ≤ (Matrix.single x x (1 : ℂ)) := by
  apply Matrix.nonneg_iff_posSemidef.2
  have : Matrix.single x x (1 : ℂ) = Matrix.vecMulVec (Pi.single x 1) (star (Pi.single x 1)) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases ha : a = x
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · have hb' : ¬ a = b := fun h => hb h.symm
        simp [hb, hb']
    · have ha' : ¬ x = a := fun h => ha h.symm
      simp [ha, ha']
  rw [this]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma herald_nonneg {q : ℕ} {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ψ : X → ZMod q → EuclideanSpace ℂ κ₁) (j : ZMod q) :
    0 ≤ heraldOut p ψ j := by
  simp only [heraldOut]
  apply Matrix.nonneg_iff_posSemidef.2
  apply Matrix.posSemidef_sum
  intro x _
  have h1 := (Matrix.nonneg_iff_posSemidef.1 (pureDM_nonneg (ψ x j))).kronecker
    (Matrix.nonneg_iff_posSemidef.1 (single_nonneg x))
  have hpx : (0 : ℂ) ≤ ((p x : ℝ) : ℂ) := by exact_mod_cast hp x
  exact h1.smul hpx

lemma bit_nonneg {q : ℕ} (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ)
    (h₁ : ∀ j, 0 ≤ H₁ j) (h₂ : ∀ j, 0 ≤ H₂ j) (j : ZMod q) : 0 ≤ bitComb H₁ H₂ j := by
  simp only [bitComb]
  exact Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 (h₁ j)).kronecker
    (Matrix.nonneg_iff_posSemidef.1 (h₂ j)))

lemma check_nonneg {q : ℕ} [NeZero q] (H₁ : ZMod q → Matrix κ₁ κ₁ ℂ) (H₂ : ZMod q → Matrix κ₂ κ₂ ℂ)
    (h₁ : ∀ j, 0 ≤ H₁ j) (h₂ : ∀ j, 0 ≤ H₂ j) (j : ZMod q) : 0 ≤ checkComb H₁ H₂ j := by
  simp only [checkComb]
  apply Matrix.nonneg_iff_posSemidef.2
  have hq : (0 : ℂ) ≤ 1 / (q : ℂ) := by
    have e : (1 / (q : ℂ)) = ((1 / (q : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact Complex.zero_le_real.2 (by positivity)
  apply Matrix.PosSemidef.smul _ hq
  apply Matrix.posSemidef_sum
  intro u _
  exact (Matrix.nonneg_iff_posSemidef.1 (h₁ u)).kronecker (Matrix.nonneg_iff_posSemidef.1 (h₂ (u - j)))

end L24

/-- arXiv:2609.05857v2, Lemma 24, p. 23: for `W₁, W₂ ∈ M_q` and all `a, b ∈ [q] ∖ {0}`, with the
multiplication node applied to every PSC component of each heralded mixture,
`F(W₁^{(a)} ⊛ W₂^{(b)}) ≤ (q − 1)F(W₁)F(W₂)` and
`F(W₁^{(a)} ⊞ W₂^{(b)}) ≤ F(W₁) + F(W₂) + (q − 1)F(W₁)F(W₂)`. -/
theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (W₁ : ZMod q → Matrix ι₁ ι₁ ℂ) (W₂ : ZMod q → Matrix ι₂ ι₂ ℂ)
    (h₁ : InMq W₁) (h₂ : InMq W₂) (a b : ZMod q) (ha : a ≠ 0) (hb : b ≠ 0) :
    chanFid (bitComb (mulChan W₁ a) (mulChan W₂ b)) ≤
        ((q : ℝ) - 1) * chanFid W₁ * chanFid W₂ ∧
      chanFid (checkComb (mulChan W₁ a) (mulChan W₂ b)) ≤
        chanFid W₁ + chanFid W₂ + ((q : ℝ) - 1) * chanFid W₁ * chanFid W₂ := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨κ₁', X₁, _, _, _, _, p₁, ψ₁, hH₁, hiso₁⟩ := h₁
  obtain ⟨κ₂', X₂, _, _, _, _, p₂, ψ₂, hH₂, hiso₂⟩ := h₂
  -- the multiplied heralded mixtures
  let φ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁' := fun x => mulState (ψ₁ x) a
  let φ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂' := fun x => mulState (ψ₂ x) b
  have hφ₁ : IsHeraldedSymMix p₁ φ₁ := ⟨hH₁.1, fun x => (lemma_16 hq (ψ₁ x) (hH₁.2 x) a ha).1⟩
  have hφ₂ : IsHeraldedSymMix p₂ φ₂ := ⟨hH₂.1, fun x => (lemma_16 hq (ψ₂ x) (hH₂.2 x) b hb).1⟩
  have hm₁ : mulChan (heraldOut p₁ ψ₁) a = heraldOut p₁ φ₁ := rfl
  have hm₂ : mulChan (heraldOut p₂ ψ₂) b = heraldOut p₂ φ₂ := rfl
  have hpos₁ : ∀ j, 0 ≤ heraldOut p₁ φ₁ j := L24.herald_nonneg p₁ hH₁.1.1 φ₁
  have hpos₂ : ∀ j, 0 ≤ heraldOut p₂ φ₂ j := L24.herald_nonneg p₂ hH₂.1.1 φ₂
  have hiso₁' : IsIsoEquiv (heraldOut p₁ φ₁) (mulChan W₁ a) := by
    rw [← hm₁]; exact L24.iso_mul _ _ hiso₁ a
  have hiso₂' : IsIsoEquiv (heraldOut p₂ φ₂) (mulChan W₂ b) := by
    rw [← hm₂]; exact L24.iso_mul _ _ hiso₂ b
  -- fidelities of the inputs
  have hF₁ : chanFid (heraldOut p₁ φ₁) = chanFid W₁ := by
    rw [← hm₁, L24.chanFid_mul hq _ a ha,
      L24.chanFid_iso _ _ hiso₁ (L24.herald_nonneg p₁ hH₁.1.1 ψ₁)]
  have hF₂ : chanFid (heraldOut p₂ φ₂) = chanFid W₂ := by
    rw [← hm₂, L24.chanFid_mul hq _ b hb,
      L24.chanFid_iso _ _ hiso₂ (L24.herald_nonneg p₂ hH₂.1.1 ψ₂)]
  have key := QaryBPQM.lemma_25 hq2 p₁ φ₁ p₂ φ₂ hφ₁ hφ₂
  constructor
  · rw [L24.chanFid_iso _ _ (L24.iso_bit _ _ _ _ hiso₁' hiso₂')
      (L24.bit_nonneg _ _ hpos₁ hpos₂), ← hF₁, ← hF₂]
    exact key.1
  · rw [L24.chanFid_iso _ _ (L24.iso_check _ _ _ _ hiso₁' hiso₂')
      (L24.check_nonneg _ _ hpos₁ hpos₂), ← hF₁, ← hF₂]
    exact key.2
