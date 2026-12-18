-- Prove2me | solution 1 for DCPSim.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:32.729451+00:00
-- url     : https://prove2.me/submissions/bb68888e-b564-47ad-8bbf-76359ecde78a

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1
import Theorems.hex_15.hex_cb.Thm_DCPSim_corollary_1
import Theorems.hex_e1.hex_82.Thm_DCPSim_lemma_3

open DCPSim

namespace P2M_theorem3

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

end P2M_theorem3

open P2M_theorem3

/-- arXiv:2610.06811v1, Theorem 3, p. 12 (atomic basis). Let `G ≤ D_n`, let `C₁, …, C_m` be the
distinct cosets of `X(G)` contained in `Σ_Δ(G)` and pick `x⁽ʲ⁾ ∈ C_j` (the set `R` of the chosen
points meets every such coset exactly once). Then the atomic states `ψ_{x⁽¹⁾}, …, ψ_{x⁽ᵐ⁾}` of
(4.46), built from any choice of lifts `g_v ∈ G`, `π(g_v) = v`, `g_0 = I`, form a basis of
`Fix(G)`. -/
theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n)
    (g : Bits n → (Mat n)ˣ) (hg : IsLiftChoice G g) (R : Set (Bits n))
    (hR : R ⊆ SigmaDelta G) (hRrep : ∀ x ∈ SigmaDelta G, ∃! y, y ∈ R ∧ y - x ∈ XG G) :
    LinearIndependent ℂ (fun y : R => psiX G g (y : Bits n)) ∧
      Submodule.span ℂ (Set.range fun y : R => psiX G g (y : Bits n)) = FixG G := by
  classical
  have hdcp : ∀ h ∈ G, IsDCP (h : Mat n) := fun h hh => ⟨h, hG hh, rfl⟩
  have hpi1 : piX ((1 : (Mat n)ˣ) : Mat n) = 0 := by
    have h := piX_mul ((1 : (Mat n)ˣ) : Mat n) ((1 : (Mat n)ˣ) : Mat n) (hdcp 1 G.one_mem)
      (hdcp 1 G.one_mem) (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem G.one_mem G.one_mem))
    rw [← Units.val_mul, mul_one] at h
    have h2 : piX ((1 : (Mat n)ˣ) : Mat n) + piX ((1 : (Mat n)ˣ) : Mat n) =
        piX ((1 : (Mat n)ˣ) : Mat n) + 0 := by
      rw [add_zero]; exact h.symm
    exact (add_left_cancel h2)
  have hpimul : ∀ a ∈ G, ∀ b ∈ G, piX ((a * b : (Mat n)ˣ) : Mat n) =
      piX (a : Mat n) + piX (b : Mat n) := by
    intro a ha b hb
    rw [Units.val_mul]
    exact piX_mul _ _ (hdcp a ha) (hdcp b hb)
      (by rw [← Units.val_mul]; exact hdcp _ (G.mul_mem ha hb))
  have hpiinv : ∀ a ∈ G, piX ((a⁻¹ : (Mat n)ˣ) : Mat n) = piX (a : Mat n) := by
    intro a ha
    have h := hpimul a ha a⁻¹ (G.inv_mem ha)
    rw [mul_inv_cancel, hpi1] at h
    calc piX ((a⁻¹ : (Mat n)ˣ) : Mat n)
        = piX ((a⁻¹ : (Mat n)ˣ) : Mat n) + (piX (a : Mat n) + piX (a : Mat n)) := by
          rw [add_self_bits, add_zero]
      _ = (piX (a : Mat n) + piX ((a⁻¹ : (Mat n)ˣ) : Mat n)) + piX (a : Mat n) := by abel
      _ = piX (a : Mat n) := by rw [← h, zero_add]
  obtain ⟨_, hgl⟩ := hg
  -- the action of an element of `G` on amplitudes
  have hact : ∀ h ∈ G, ∀ y : Bits n, ∃ P : ℂ, P ≠ 0 ∧
      ∀ φ : Bits n → ℂ, (h : Mat n).mulVec φ y = P * φ (y + piX (h : Mat n)) := by
    intro h hh y
    obtain ⟨k, s, M, hM, hform⟩ := piX_spec (h : Mat n) (hdcp h hh)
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
  -- images of basis vectors under the lifts
  have hgket : ∀ x : Bits n, ∀ v ∈ XG G, ∃ c : ℂ, ‖c‖ = 1 ∧
      (g v : Mat n).mulVec (ket x) = c • ket (x + v) := by
    intro x v hv
    obtain ⟨k, s, M, hM, hform⟩ := piX_spec (g v : Mat n) (hdcp _ (hgl v hv).1)
    refine ⟨w8 k * Complex.I ^ (phiSM s M (x + piX (g v : Mat n))).val, ?_, ?_⟩
    · rw [norm_mul, norm_w8, norm_pow, Complex.norm_I, one_pow, one_mul]
    · rw [hform, nfOp_ket k s M hM, ← hform, (hgl v hv).2]
  choose! c hcnorm hcket using hgket
  set F : Finset (Bits n) := Finset.univ.filter (· ∈ XG G) with hF
  have hF0 : (0 : Bits n) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (XG G).zero_mem⟩
  have hNpos : 0 < F.card := Finset.card_pos.mpr ⟨0, hF0⟩
  have hsqN : (0 : ℝ) < Real.sqrt (F.card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
  have hpsi : ∀ x, psiX G g x = ((Real.sqrt (F.card : ℝ))⁻¹ : ℂ) •
      ∑ v ∈ F, (g v : Mat n).mulVec (ket x) := by
    intro x
    unfold psiX
    rfl
  -- explicit amplitudes
  have hψx : ∀ x y, psiX G g x y = if y - x ∈ XG G then
      ((Real.sqrt (F.card : ℝ))⁻¹ : ℂ) * c x (y - x) else 0 := by
    intro x y
    have e1 : ∑ v ∈ F, (g v : Mat n).mulVec (ket x) = ∑ v ∈ F, c x v • ket (x + v) :=
      Finset.sum_congr rfl fun v hv => hcket x v (Finset.mem_filter.mp hv).2
    rw [hpsi, e1, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, ket, Pi.single_apply]
    have e2 : ∀ v, (y = x + v) ↔ (v = y - x) := by
      intro v
      constructor
      · intro h; rw [h]; abel
      · intro h; rw [h]; abel
    simp only [e2, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hyx : y - x ∈ XG G
    · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩), if_pos hyx]
    · rw [if_neg (fun h => hyx (Finset.mem_filter.mp h).2), if_neg hyx, mul_zero]
  have hdiag : ∀ x, psiX G g x x ≠ 0 := by
    intro x
    rw [hψx, if_pos (by rw [sub_self]; exact (XG G).zero_mem)]
    apply mul_ne_zero
    · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqN.ne')
    · intro h0
      have := hcnorm x (x - x) (by rw [sub_self]; exact (XG G).zero_mem)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  -- the atomic states lie in `Fix(G)`
  have hfixψ : ∀ x ∈ SigmaDelta G, psiX G g x ∈ FixG G := by
    intro x hx U hU
    obtain ⟨h, hh, rfl⟩ := hU
    have hπh : piX (h : Mat n) ∈ XG G := Submodule.subset_span ⟨h, hh, rfl⟩
    have hkey : ∀ v ∈ XG G, (h : Mat n).mulVec ((g v : Mat n).mulVec (ket x)) =
        (g (v + piX (h : Mat n)) : Mat n).mulVec (ket x) := by
      intro v hv
      set w := v + piX (h : Mat n) with hw
      have hwX : w ∈ XG G := (XG G).add_mem hv hπh
      set δ : (Mat n)ˣ := h * g v * (g w)⁻¹ with hδ
      have hδG : δ ∈ G := G.mul_mem (G.mul_mem hh (hgl v hv).1) (G.inv_mem (hgl w hwX).1)
      have hδpi : piX (δ : Mat n) = 0 := by
        rw [hδ, hpimul _ (G.mul_mem hh (hgl v hv).1) _ (G.inv_mem (hgl w hwX).1),
          hpimul _ hh _ (hgl v hv).1, hpiinv _ (hgl w hwX).1, (hgl v hv).2, (hgl w hwX).2, hw]
        calc piX (h : Mat n) + v + (v + piX (h : Mat n))
            = (v + v) + (piX (h : Mat n) + piX (h : Mat n)) := by abel
          _ = 0 := by rw [add_self_bits, add_self_bits, add_zero]
      have hδdiag : (δ : Mat n).IsDiag := isDiag_of_piX_zero _ (hdcp δ hδG) hδpi
      have hδΔ : δ ∈ DeltaG G := ⟨hδG, Subgroup.subset_closure hδdiag⟩
      have hxw : x + w ∈ SigmaDelta G := corollary_1 G hG x hx w hwX
      have hprod : (h : Mat n) * (g v : Mat n) = (δ : Mat n) * (g w : Mat n) := by
        rw [← Units.val_mul, ← Units.val_mul, hδ, inv_mul_cancel_right]
      rw [Matrix.mulVec_mulVec, hprod, ← Matrix.mulVec_mulVec, hcket x w hwX,
        Matrix.mulVec_smul, hxw δ hδΔ]
    show (h : Mat n).mulVec (psiX G g x) = psiX G g x
    rw [hpsi, Matrix.mulVec_smul, Matrix.mulVec_sum]
    congr 1
    rw [Finset.sum_congr rfl fun v hv => hkey v (Finset.mem_filter.mp hv).2]
    apply Finset.sum_nbij' (fun v => v + piX (h : Mat n)) (fun v => v + piX (h : Mat n))
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (XG G).add_mem (Finset.mem_filter.mp hv).2 hπh⟩
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (XG G).add_mem (Finset.mem_filter.mp hv).2 hπh⟩
    · intro v _
      rw [add_assoc, add_self_bits, add_zero]
    · intro v _
      rw [add_assoc, add_self_bits, add_zero]
    · intro v _
      rfl
  -- amplitudes of fixed vectors along a coset are proportional to those of `ψ_x`
  have hprop : ∀ ψ ∈ FixG G, ∀ x ∈ SigmaDelta G, ∀ v ∈ XG G,
      ψ (x + v) * psiX G g x x = ψ x * psiX G g x (x + v) := by
    intro ψ hψ x hx v hv
    obtain ⟨P, _, hP⟩ := hact (g v) (hgl v hv).1 x
    have h1 : (g v : Mat n).mulVec ψ = ψ := hψ _ ⟨g v, (hgl v hv).1, rfl⟩
    have h2 : (g v : Mat n).mulVec (psiX G g x) = psiX G g x :=
      hfixψ x hx _ ⟨g v, (hgl v hv).1, rfl⟩
    have e1 := hP ψ
    have e2 := hP (psiX G g x)
    rw [h1, (hgl v hv).2] at e1
    rw [h2, (hgl v hv).2] at e2
    rw [e1, e2]
    ring
  -- distinct representatives lie in distinct cosets
  have hrep_unique : ∀ y ∈ R, ∀ y' ∈ R, y' - y ∈ XG G → y' = y := by
    intro y hy y' hy' h
    obtain ⟨y₀, _, huniq⟩ := hRrep y (hR hy)
    have e1 := huniq y ⟨hy, by rw [sub_self]; exact (XG G).zero_mem⟩
    have e2 := huniq y' ⟨hy', h⟩
    rw [e1, e2]
  have hneg : ∀ a b : Bits n, a - b ∈ XG G → b - a ∈ XG G := by
    intro a b h
    have := (XG G).neg_mem h
    rwa [neg_sub] at this
  constructor
  · -- linear independence
    rw [linearIndependent_iff']
    intro s a hsum i hi
    have h1 := congrFun hsum (i : Bits n)
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single i] at h1
    · exact (mul_eq_zero.mp h1).resolve_right (hdiag i)
    · intro j _ hji
      rw [hψx, if_neg, mul_zero]
      intro hmem
      apply hji
      apply Subtype.ext
      exact (hrep_unique (j : Bits n) j.2 (i : Bits n) i.2 hmem).symm
    · intro h
      exact absurd hi h
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact hfixψ y (hR y.2)
    · intro ψ hψ
      have hexp : ψ = ∑ y : R, (ψ (y : Bits n) / psiX G g y y) • psiX G g y := by
        funext z
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hz : z ∈ SigmaDelta G
        · obtain ⟨y₀, ⟨hy₀R, hy₀z⟩, huniq⟩ := hRrep z hz
          rw [Finset.sum_eq_single ⟨y₀, hy₀R⟩]
          · have hv : z - y₀ ∈ XG G := hneg y₀ z hy₀z
            have hzv : y₀ + (z - y₀) = z := by abel
            have h1 := hprop ψ hψ y₀ (hR hy₀R) (z - y₀) hv
            rw [hzv] at h1
            have hd := hdiag y₀
            field_simp
            linear_combination h1
          · intro y _ hy
            rw [hψx (y : Bits n) z, if_neg, mul_zero]
            intro hmem
            apply hy
            apply Subtype.ext
            exact huniq (y : Bits n) ⟨y.2, hneg z y hmem⟩
          · intro h
            exact absurd (Finset.mem_univ _) h
        · have hψz : ψ z = 0 := by
            by_contra h
            exact hz (lemma_3 G hG ψ hψ h)
          rw [hψz]
          symm
          apply Finset.sum_eq_zero
          intro y _
          rw [hψx (y : Bits n) z, if_neg, mul_zero]
          intro hmem
          apply hz
          have := corollary_1 G hG y (hR y.2) (z - y) hmem
          rwa [show (y : Bits n) + (z - y) = z by abel] at this
      rw [hexp]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
