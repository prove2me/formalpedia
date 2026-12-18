-- Prove2me | solution 1 for DCPSim.proposition_E_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:18:01.502356+00:00
-- url     : https://prove2.me/submissions/87407db2-4164-4821-bb8b-fdc17fbc8169

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1

open DCPSim

namespace P2M_propE1

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

/-- `π(U)` is the `X` part of a normal form of the DCP operator `U`. -/
lemma piX_spec {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃ (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)),
      IsSymZD M ∧ U = nfOp k s M (piX U) := by
  obtain ⟨p, hp, _⟩ := proposition_2 U hU
  have hex : ∃ x : Bits n, ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
      (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M x :=
    ⟨p.2.2.2, p.1, p.2.1, p.2.2.1, hp.1, hp.2⟩
  exact Classical.epsilon_spec hex

lemma piX_eq {n : ℕ} (U : Mat n) (hU : IsDCP U) (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Bits n) (hM : IsSymZD M)
    (h : U = nfOp k s M x) : piX U = x := by
  obtain ⟨k', s', M', hM', h'⟩ := piX_spec U hU
  obtain ⟨p, _, huniq⟩ := proposition_2 U hU
  have e1 := huniq (k', s', M', piX U) ⟨hM', h'⟩
  have e2 := huniq (k, s, M, x) ⟨hM, h⟩
  exact congrArg (fun p : ZMod 8 × (Fin n → ZMod 4) × Matrix (Fin n) (Fin n) (ZMod 2) × Bits n =>
    p.2.2.2) (e1.trans e2.symm)

lemma isSymZD_add {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) (ZMod 2)} (h₁ : IsSymZD M₁)
    (h₂ : IsSymZD M₂) : IsSymZD (M₁ + M₂) :=
  ⟨h₁.1.add h₂.1, fun i => by rw [Matrix.add_apply, h₁.2 i, h₂.2 i, add_zero]⟩

/-- `π` is additive on DCP operators (Proposition D.1). -/
lemma piX_mul {n : ℕ} (U V : Mat n) (hU : IsDCP U) (hV : IsDCP V) (hUV : IsDCP (U * V)) :
    piX (U * V) = piX U + piX V := by
  obtain ⟨k₁, s₁, M₁, hM₁, h₁⟩ := piX_spec U hU
  obtain ⟨k₂, s₂, M₂, hM₂, h₂⟩ := piX_spec V hV
  have hprod := ((proposition_D_1 (n := n)).2 k₁ k₂ s₁ s₂ M₁ M₂ (piX U) (piX V) hM₁ hM₂).1
  have e : U * V = nfOp (k₁ + k₂ + 2 * ((phiSM s₂ M₂ (piX U)).val : ZMod 8))
      (fun i => s₁ i + s₂ i * (1 - 2 * bitCast ((piX U) i)) + 2 * bitCast ((M₂.mulVec (piX U)) i))
      (M₁ + M₂) (piX U + piX V) := by
    conv_lhs => rw [h₁, h₂]
    exact hprod
  exact piX_eq (U * V) hUV _ _ _ _ (isSymZD_add hM₁ hM₂) e

lemma Dsm_mulVec {n : ℕ} (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (φ : Bits n → ℂ) (y : Bits n) :
    (Dsm s M).mulVec φ y = Complex.I ^ (phiSM s M y).val * φ y := by
  have hD := (proposition_D_1 (n := n)).1 s M hM
  have hentry : ∀ v, Dsm s M y v = if y = v then Complex.I ^ (phiSM s M v).val else 0 := by
    intro v
    have h1 := congrFun (hD v) y
    simp only [ket, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  simp only [Matrix.mulVec, dotProduct, hentry, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The action of a normal form on a vector. -/
lemma nfOp_mulVec {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (x : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (nfOp k s M x).mulVec ψ y = w8 k * (Complex.I ^ (phiSM s M y).val * ψ (y + x)) := by
  unfold nfOp
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Dsm_mulVec s M hM,
    Xs_mulVec]


lemma mulVec_ket_apply {n : ℕ} (A : Mat n) (z y : Bits n) : A.mulVec (ket z) y = A y z := by
  simp [ket, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A DCP operator with trivial `X` part is diagonal. -/
lemma isDiag_of_piX_zero {n : ℕ} (U : Mat n) (hU : IsDCP U) (h0 : piX U = 0) : U.IsDiag := by
  obtain ⟨k, s, M, hM, hform⟩ := piX_spec U hU
  intro y z hyz
  have h1 := nfOp_mulVec k s M hM (piX U) (ket z) y
  rw [← hform, mulVec_ket_apply, h0, add_zero] at h1
  rw [h1]
  simp [ket, Pi.single_apply, hyz]

/-- The image of a basis vector under a normal form. -/
lemma nfOp_ket {n : ℕ} (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hM : IsSymZD M) (w x : Bits n) :
    (nfOp k s M w).mulVec (ket x) =
      (w8 k * Complex.I ^ (phiSM s M (x + w)).val) • ket (x + w) := by
  funext y
  rw [nfOp_mulVec k s M hM, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y = x + w
  · subst hy
    simp [ket, Pi.single_apply, add_assoc, add_self_bits, mul_assoc]
  · have h1 : ¬ y + w = x := by
      intro h
      apply hy
      rw [← h, add_assoc, add_self_bits, add_zero]
    simp [ket, Pi.single_apply, h1, hy]


lemma vnorm_smul {n : ℕ} (a : ℂ) (ψ : Bits n → ℂ) : vnorm (a • ψ) = ‖a‖ * vnorm ψ := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma neg_bits {n : ℕ} (a : Bits n) : -a = a :=
  neg_eq_of_add_eq_zero_left (add_self_bits a)

lemma piX_one {n : ℕ} : piX ((1 : Mat n)) = 0 := by
  have h1 : IsDCP (1 : Mat n) := ⟨1, (DCPGroup n).one_mem, rfl⟩
  have h := piX_mul (1 : Mat n) (1 : Mat n) h1 h1 (by rw [mul_one]; exact h1)
  rw [mul_one] at h
  have h2 : piX (1 : Mat n) + piX (1 : Mat n) = piX (1 : Mat n) + 0 := by
    rw [add_zero]; exact h.symm
  exact add_left_cancel h2

/-- `π(g⁻¹) = π(g)` and `π(gh) = π(g) + π(h)` inside `D_n`. -/
lemma piX_units_mul {n : ℕ} (a b : (Mat n)ˣ) (ha : a ∈ DCPGroup n) (hb : b ∈ DCPGroup n) :
    piX ((a * b : (Mat n)ˣ) : Mat n) = piX (a : Mat n) + piX (b : Mat n) := by
  rw [Units.val_mul]
  exact piX_mul _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    ⟨a * b, (DCPGroup n).mul_mem ha hb, by rw [Units.val_mul]⟩

lemma piX_units_inv {n : ℕ} (a : (Mat n)ˣ) (ha : a ∈ DCPGroup n) :
    piX ((a⁻¹ : (Mat n)ˣ) : Mat n) = piX (a : Mat n) := by
  have h := piX_units_mul a a⁻¹ ha ((DCPGroup n).inv_mem ha)
  rw [mul_inv_cancel, Units.val_one, piX_one] at h
  calc piX ((a⁻¹ : (Mat n)ˣ) : Mat n)
      = piX ((a⁻¹ : (Mat n)ˣ) : Mat n) + (piX (a : Mat n) + piX (a : Mat n)) := by
        rw [add_self_bits, add_zero]
    _ = (piX (a : Mat n) + piX ((a⁻¹ : (Mat n)ˣ) : Mat n)) + piX (a : Mat n) := by abel
    _ = piX (a : Mat n) := by rw [← h, zero_add]

/-- The action of a DCP operator on amplitudes: a nonzero phase times a shift by `π`. -/
lemma act_dcp {n : ℕ} (U : Mat n) (hU : IsDCP U) (y : Bits n) :
    ∃ P : ℂ, P ≠ 0 ∧ ∀ φ : Bits n → ℂ, U.mulVec φ y = P * φ (y + piX U) := by
  obtain ⟨k, s, M, hM, hform⟩ := piX_spec U hU
  refine ⟨w8 k * Complex.I ^ (phiSM s M y).val, ?_, ?_⟩
  · apply mul_ne_zero
    · intro h0
      have := norm_w8 k
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · exact pow_ne_zero _ Complex.I_ne_zero
  · intro φ
    conv_lhs => rw [hform]
    rw [nfOp_mulVec k s M hM, mul_assoc]

/-- Every element of `X(G)` is `π(g)` for some `g ∈ G`. -/
lemma lift_exists {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) :
    ∀ v ∈ XG G, ∃ g ∈ G, piX (g : Mat n) = v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact ⟨g, hg, rfl⟩
  | zero => exact ⟨1, G.one_mem, by rw [Units.val_one]; exact piX_one⟩
  | add x y _ _ hx hy =>
      obtain ⟨g, hg, rfl⟩ := hx
      obtain ⟨h, hh, rfl⟩ := hy
      exact ⟨g * h, G.mul_mem hg hh, piX_units_mul g h (hG hg) (hG hh)⟩
  | smul a x _ hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rcases zmod2_cases a with rfl | rfl
      · exact ⟨1, G.one_mem, by rw [zero_smul, Units.val_one]; exact piX_one⟩
      · exact ⟨g, hg, by rw [one_smul]⟩

/-- The support of a DCP-stabilizer state is one coset of `X(G)`. -/
lemma supp_coset {n : ℕ} (G : Subgroup (Mat n)ˣ) (ψ : Bits n → ℂ) (hG : IsDCPStabGroup G ψ)
    (x : Bits n) (hx : x ∈ supp ψ) : ∀ y, ψ y ≠ 0 ↔ y - x ∈ XG G := by
  classical
  have hψfix : ψ ∈ FixG G := by
    rw [hG.2]
    exact Submodule.mem_span_singleton_self ψ
  intro y
  constructor
  · intro hy
    by_contra hyx
    set φ : Bits n → ℂ := fun z => if z - x ∈ XG G then ψ z else 0 with hφ
    have hφfix : φ ∈ FixG G := by
      intro U hU
      obtain ⟨h, hh, rfl⟩ := hU
      have hπ : piX (h : Mat n) ∈ XG G := Submodule.subset_span ⟨h, hh, rfl⟩
      funext z
      obtain ⟨P, _, hP⟩ := act_dcp (h : Mat n) ⟨h, hG.1 hh, rfl⟩ z
      have hfix := congrFun (hψfix _ ⟨h, hh, rfl⟩) z
      rw [hP ψ] at hfix
      rw [hP φ, hφ]
      simp only
      have hiff : z + piX (h : Mat n) - x ∈ XG G ↔ z - x ∈ XG G := by
        rw [show z + piX (h : Mat n) - x = (z - x) + piX (h : Mat n) by abel]
        exact Submodule.add_mem_iff_left _ hπ
      by_cases hz : z - x ∈ XG G
      · rw [if_pos (hiff.mpr hz), if_pos hz, hfix]
      · rw [if_neg (fun h' => hz (hiff.mp h')), if_neg hz, mul_zero]
    rw [hG.2] at hφfix
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hφfix
    have hax := congrFun ha x
    have hay := congrFun ha y
    simp only [Pi.smul_apply, smul_eq_mul, hφ, sub_self, (XG G).zero_mem, if_true] at hax
    simp only [Pi.smul_apply, smul_eq_mul, hφ, if_neg hyx] at hay
    have ha1 : a = 1 := by
      have hx0 : ψ x ≠ 0 := hx
      have := mul_right_cancel₀ hx0 (hax.trans (one_mul (ψ x)).symm)
      exact this
    rw [ha1, one_mul] at hay
    exact hy hay
  · intro hyx
    obtain ⟨g, hg, hgv⟩ := lift_exists G hG.1 (y - x) hyx
    obtain ⟨P, _, hP⟩ := act_dcp (g : Mat n) ⟨g, hG.1 hg, rfl⟩ x
    have hfix := congrFun (hψfix _ ⟨g, hg, rfl⟩) x
    rw [hP ψ, hgv, show x + (y - x) = y by abel] at hfix
    intro hy0
    apply hx
    rw [← hfix, hy0, mul_zero]

end P2M_propE1

open P2M_propE1

/-- arXiv:2610.06811v1, Proposition E.1, p. 37 (tableau-equivalence criterion). Let `G_a ≤ D_n`
be DCP-stabilizer groups of states `ψ_a` and `x_a ∈ supp ψ_a` (`a = 1, 2`), `V_a = X(G_a)`. The
tableaux `(G₁, x₁)` and `(G₂, x₂)` represent the same state up to global phase iff (E.3)
`V₁ = V₂` and `x₁ ⊕ x₂ ∈ V₁` hold and, for a basis `v⁽¹⁾, …, v⁽ʳ⁾` of `V = V₁` and lifts
`g_{a,i} ∈ G_a` with `π(g_{a,i}) = v⁽ⁱ⁾`, every `δᵢ = g_{1,i}g_{2,i}⁻¹` acts as the identity on the
common support `S = x₁ ⊕ V` (for every such choice of basis and lifts). -/
theorem solution {n : ℕ} (G₁ G₂ : Subgroup (Mat n)ˣ) (ψ₁ ψ₂ : Bits n → ℂ)
    (hψ₁ : IsUnitVec ψ₁) (hψ₂ : IsUnitVec ψ₂) (h₁ : IsDCPStabGroup G₁ ψ₁)
    (h₂ : IsDCPStabGroup G₂ ψ₂) (x₁ x₂ : Bits n) (hx₁ : x₁ ∈ supp ψ₁) (hx₂ : x₂ ∈ supp ψ₂) :
    ((∃ l : ℂ, ‖l‖ = 1 ∧ ψ₂ = l • ψ₁) → XG G₁ = XG G₂ ∧ x₁ + x₂ ∈ XG G₁) ∧
    ∀ {r : ℕ} (v : Fin r → Bits n) (g₁ g₂ : Fin r → (Mat n)ˣ),
      XG G₁ = XG G₂ → x₁ + x₂ ∈ XG G₁ → LinearIndependent (ZMod 2) v →
      Submodule.span (ZMod 2) (Set.range v) = XG G₁ →
      (∀ i, g₁ i ∈ G₁ ∧ piX (g₁ i : Mat n) = v i) → (∀ i, g₂ i ∈ G₂ ∧ piX (g₂ i : Mat n) = v i) →
      ((∃ l : ℂ, ‖l‖ = 1 ∧ ψ₂ = l • ψ₁) ↔
        ∀ i, ∀ x, x - x₁ ∈ XG G₁ →
          ((g₁ i * (g₂ i)⁻¹ : (Mat n)ˣ) : Mat n).mulVec (ket x) = ket x) 
:= by
  classical
  have hfix₁ : ψ₁ ∈ FixG G₁ := by rw [h₁.2]; exact Submodule.mem_span_singleton_self ψ₁
  have hfix₂ : ψ₂ ∈ FixG G₂ := by rw [h₂.2]; exact Submodule.mem_span_singleton_self ψ₂
  have hs₁ := supp_coset G₁ ψ₁ h₁ x₁ hx₁
  have hs₂ := supp_coset G₂ ψ₂ h₂ x₂ hx₂
  refine ⟨?_, ?_⟩
  · -- (E.3) from equality up to phase
    rintro ⟨l, hl, hψ⟩
    have hl0 : l ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hl; exact zero_ne_one hl
    have hsame : ∀ y, y - x₂ ∈ XG G₂ ↔ y - x₁ ∈ XG G₁ := by
      intro y
      rw [← hs₂, ← hs₁, hψ, Pi.smul_apply, smul_eq_mul]
      exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero hl0 h⟩
    have h12 : x₂ - x₁ ∈ XG G₁ := (hsame x₂).mp (by rw [sub_self]; exact (XG G₂).zero_mem)
    have h21 : x₁ - x₂ ∈ XG G₂ := (hsame x₁).mpr (by rw [sub_self]; exact (XG G₁).zero_mem)
    refine ⟨?_, ?_⟩
    · ext v
      have e := hsame (x₁ + v)
      rw [show x₁ + v - x₁ = v by abel, show x₁ + v - x₂ = v + (x₁ - x₂) by abel] at e
      rw [← e]
      exact Submodule.add_mem_iff_left _ h21
    · rw [show x₁ + x₂ = x₂ - x₁ by rw [sub_eq_add_neg, neg_bits, add_comm]]
      exact h12
  · intro r v g₁ g₂ hX hx12 _ hspan hg₁ hg₂
    -- the quotients `δᵢ` are diagonal
    have hδmem : ∀ i, g₁ i * (g₂ i)⁻¹ ∈ DCPGroup n := fun i =>
      (DCPGroup n).mul_mem (h₁.1 (hg₁ i).1) ((DCPGroup n).inv_mem (h₂.1 (hg₂ i).1))
    have hδdiag : ∀ i, ((g₁ i * (g₂ i)⁻¹ : (Mat n)ˣ) : Mat n).IsDiag := by
      intro i
      apply isDiag_of_piX_zero _ ⟨_, hδmem i, rfl⟩
      rw [piX_units_mul _ _ (h₁.1 (hg₁ i).1) ((DCPGroup n).inv_mem (h₂.1 (hg₂ i).1)),
        piX_units_inv _ (h₂.1 (hg₂ i).1), (hg₁ i).2, (hg₂ i).2, add_self_bits]
    have hprod : ∀ i, ((g₁ i * (g₂ i)⁻¹ : (Mat n)ˣ) : Mat n) * (g₂ i : Mat n) = (g₁ i : Mat n) := by
      intro i
      rw [← Units.val_mul, inv_mul_cancel_right]
    -- the common support
    have hC : ∀ y, ψ₂ y ≠ 0 ↔ y - x₁ ∈ XG G₁ := by
      intro y
      rw [hs₂, ← hX]
      have e : y - x₂ = (y - x₁) + (x₁ + x₂) := by
        rw [show x₁ + x₂ = x₁ - x₂ by rw [sub_eq_add_neg, neg_bits]]
        abel
      rw [e]
      exact Submodule.add_mem_iff_left _ hx12
    constructor
    · -- equality up to phase ⟹ the `δᵢ` act trivially on the support
      rintro ⟨l, hl, hψ⟩ i x hx
      have hl0 : l ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hl; exact zero_ne_one hl
      have hg2ψ₁ : (g₂ i : Mat n).mulVec ψ₁ = ψ₁ := by
        have h := hfix₂ _ ⟨g₂ i, (hg₂ i).1, rfl⟩
        rw [hψ, Matrix.mulVec_smul] at h
        exact smul_right_injective _ hl0 h
      have hg2inv : ((g₂ i)⁻¹ : (Mat n)ˣ).val.mulVec ψ₁ = ψ₁ := by
        conv_lhs => rw [← hg2ψ₁]
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]
      have hδψ : ((g₁ i * (g₂ i)⁻¹ : (Mat n)ˣ) : Mat n).mulVec ψ₁ = ψ₁ := by
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, hg2inv]
        exact hfix₁ _ ⟨g₁ i, (hg₁ i).1, rfl⟩
      have hd := hδdiag i
      set δ : Mat n := ((g₁ i * (g₂ i)⁻¹ : (Mat n)ˣ) : Mat n) with hδ
      have hxx : δ x x = 1 := by
        have h := congrFun hδψ x
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x] at h
        · exact mul_right_cancel₀ ((hs₁ x).mpr hx) (h.trans (one_mul _).symm)
        · intro y _ hyx
          rw [hd (Ne.symm hyx), zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      funext y
      rw [mulVec_ket_apply]
      by_cases hyx : y = x
      · subst hyx
        rw [hxx]
        simp [ket]
      · rw [hd hyx]
        simp [ket, Pi.single_apply, hyx]
    · -- the `δᵢ` act trivially on the support ⟹ equality up to phase
      intro hδ
      -- `ψ₂` is fixed by the lifts `g_{1,i}`
      have hg1ψ₂ : ∀ i, (g₁ i : Mat n).mulVec ψ₂ = ψ₂ := by
        intro i
        rw [← hprod i, ← Matrix.mulVec_mulVec, hfix₂ _ ⟨g₂ i, (hg₂ i).1, rfl⟩]
        funext y
        rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single y]
        · by_cases hy : y - x₁ ∈ XG G₁
          · have h := congrFun (hδ i y hy) y
            rw [mulVec_ket_apply] at h
            rw [h]
            simp [ket]
          · have h0 : ψ₂ y = 0 := by
              by_contra h'
              exact hy ((hC y).mp h')
            rw [h0, mul_zero]
        · intro z _ hzy
          by_cases hz : z - x₁ ∈ XG G₁
          · have h := congrFun (hδ i z hz) y
            rw [mulVec_ket_apply] at h
            rw [h]
            simp [ket, Pi.single_apply, Ne.symm hzy]
          · have h0 : ψ₂ z = 0 := by
              by_contra h'
              exact hz ((hC z).mp h')
            rw [h0, mul_zero]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      -- cross-ratio invariance along `X(G₁)`
      have hcross : ∀ w ∈ Submodule.span (ZMod 2) (Set.range v), ∀ y, y - x₁ ∈ XG G₁ →
          ψ₂ (y + w) * ψ₁ y = ψ₂ y * ψ₁ (y + w) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w hw =>
            obtain ⟨i, rfl⟩ := hw
            intro y _
            obtain ⟨P, _, hP⟩ := act_dcp (g₁ i : Mat n) ⟨g₁ i, h₁.1 (hg₁ i).1, rfl⟩ y
            have e1 := congrFun (hfix₁ _ ⟨g₁ i, (hg₁ i).1, rfl⟩) y
            have e2 := congrFun (hg1ψ₂ i) y
            rw [hP ψ₁, (hg₁ i).2] at e1
            rw [hP ψ₂, (hg₁ i).2] at e2
            rw [← e1, ← e2]
            ring
        | zero =>
            intro y _
            rw [add_zero]
        | add w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
            intro y hy
            have hw₁X : w₁ ∈ XG G₁ := by rw [← hspan]; exact hw₁
            have hy1 : y + w₁ - x₁ ∈ XG G₁ := by
              rw [show y + w₁ - x₁ = (y - x₁) + w₁ by abel]
              exact (XG G₁).add_mem hy hw₁X
            have hne : ψ₁ (y + w₁) ≠ 0 := (hs₁ _).mpr hy1
            have e1 := ih₁ y hy
            have e2 := ih₂ (y + w₁) hy1
            rw [← add_assoc]
            apply mul_right_cancel₀ hne
            linear_combination ψ₁ y * e2 + ψ₁ (y + w₁ + w₂) * e1
        | smul a w hw ih =>
            intro y hy
            rcases zmod2_cases a with rfl | rfl
            · rw [zero_smul, add_zero]
            · rw [one_smul]
              exact ih y hy
      -- conclusion
      have hx₁0 : ψ₁ x₁ ≠ 0 := hx₁
      set c : ℂ := ψ₂ x₁ / ψ₁ x₁ with hc
      have hψ : ψ₂ = c • ψ₁ := by
        funext z
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hz : z - x₁ ∈ XG G₁
        · have h := hcross (z - x₁) (by rw [hspan]; exact hz) x₁
            (by rw [sub_self]; exact (XG G₁).zero_mem)
          rw [show x₁ + (z - x₁) = z by abel] at h
          rw [hc]
          field_simp
          linear_combination h
        · have h0₂ : ψ₂ z = 0 := by
            by_contra h'
            exact hz ((hC z).mp h')
          have h0₁ : ψ₁ z = 0 := by
            by_contra h'
            exact hz ((hs₁ z).mp h')
          rw [h0₂, h0₁, mul_zero]
      refine ⟨c, ?_, hψ⟩
      have h := hψ₂
      unfold IsUnitVec at h hψ₁
      rw [hψ, vnorm_smul, hψ₁, mul_one] at h
      exact h
