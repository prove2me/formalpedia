-- Prove2me | solution 1 for DCPSim.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:26:23.619855+00:00
-- url     : https://prove2.me/submissions/588450a3-c6fc-489a-89da-f7cd5b978741

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
import Theorems.hex_33.hex_0e.Thm_DCPSim_proposition_D_1
import Theorems.hex_15.hex_cb.Thm_DCPSim_corollary_1
import Theorems.hex_29.hex_f6.Thm_DCPSim_theorem_3

open DCPSim

namespace P2M_cor2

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

end P2M_cor2

open P2M_cor2

/-- arXiv:2610.06811v1, Corollary 2, p. 12. For `G ≤ D_n` with `r = dim X(G)`,
`dim Fix(G) = |Σ_Δ(G)| / 2^r` (4.54); in particular `|Σ_Δ(G)|` is a multiple of `2^r`. -/
theorem solution {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) :
    Module.finrank ℂ (FixG G) =
        (SigmaDelta G).ncard / 2 ^ Module.finrank (ZMod 2) (XG G) ∧
      2 ^ Module.finrank (ZMod 2) (XG G) ∣ (SigmaDelta G).ncard := by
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
  have hlift : ∀ v ∈ XG G, ∃ h ∈ G, piX (h : Mat n) = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨h, hh, rfl⟩ := hx
        exact ⟨h, hh, rfl⟩
    | zero => exact ⟨1, G.one_mem, hpi1⟩
    | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact ⟨a * b, G.mul_mem ha hb, hpimul a ha b hb⟩
    | smul a x _ hx =>
        obtain ⟨h, hh, rfl⟩ := hx
        rcases zmod2_cases a with rfl | rfl
        · exact ⟨1, G.one_mem, by rw [zero_smul]; exact hpi1⟩
        · exact ⟨h, hh, by rw [one_smul]⟩
  choose! gl hgl hglpi using hlift
  -- a lift choice with `g₀ = I`
  set g : Bits n → (Mat n)ˣ := fun v => if v = 0 then 1 else gl v with hgdef
  have hg : IsLiftChoice G g := by
    refine ⟨by simp [hgdef], fun v hv => ?_⟩
    by_cases h0 : v = 0
    · subst h0
      simp only [hgdef, if_true]
      exact ⟨G.one_mem, hpi1⟩
    · simp only [hgdef, if_neg h0]
      exact ⟨hgl v hv, hglpi v hv⟩
  -- one representative per coset
  set W : Submodule (ZMod 2) (Bits n) := XG G with hW
  set mk : Bits n → Bits n ⧸ W := Submodule.Quotient.mk with hmk
  set rep : Bits n ⧸ W → Bits n := Function.surjInv (Submodule.Quotient.mk_surjective W)
    with hrepdef
  have hrep : ∀ c, mk (rep c) = c := fun c => Function.surjInv_eq _ c
  have hmk_eq : ∀ a b : Bits n, mk a = mk b ↔ a - b ∈ W := fun a b => Submodule.Quotient.eq W
  set R : Set (Bits n) := rep '' (mk '' SigmaDelta G) with hRdef
  have hrepS : ∀ x ∈ SigmaDelta G, rep (mk x) ∈ SigmaDelta G := by
    intro x hx
    have h1 : rep (mk x) - x ∈ W := (hmk_eq _ _).mp (hrep (mk x))
    have := corollary_1 G hG x hx _ h1
    rwa [show x + (rep (mk x) - x) = rep (mk x) by abel] at this
  have hRsub : R ⊆ SigmaDelta G := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hrepS x hx
  have hRfix : ∀ y ∈ R, rep (mk y) = y := by
    rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
    rw [hrep]
  have hRrep : ∀ x ∈ SigmaDelta G, ∃! y, y ∈ R ∧ y - x ∈ XG G := by
    intro x hx
    refine ⟨rep (mk x), ⟨⟨mk x, ⟨x, hx, rfl⟩, rfl⟩, (hmk_eq _ _).mp (hrep (mk x))⟩, ?_⟩
    rintro y ⟨hyR, hyx⟩
    rw [← hRfix y hyR, (hmk_eq y x).mpr hyx]
  obtain ⟨hli, hspan⟩ := theorem_3 G hG g hg R hRsub hRrep
  have hfin : Module.finrank ℂ (FixG G) = Nat.card R := by
    rw [← hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]
  -- `|X(G)| = 2^r`
  have hX : Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  -- `Σ_Δ(G) ≃ R × X(G)`
  have hneg : ∀ a b : Bits n, a - b ∈ W → b - a ∈ W := by
    intro a b h
    have := W.neg_mem h
    rwa [neg_sub] at this
  let e : SigmaDelta G ≃ R × W :=
    { toFun := fun x => (⟨rep (mk x), ⟨mk x, ⟨x, x.2, rfl⟩, rfl⟩⟩,
        ⟨x - rep (mk x), hneg _ _ ((hmk_eq _ _).mp (hrep (mk x)))⟩)
      invFun := fun p => ⟨(p.1 : Bits n) + p.2, corollary_1 G hG _ (hRsub p.1.2) _ p.2.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp only
        abel
      right_inv := by
        intro p
        have hmkp : mk ((p.1 : Bits n) + p.2) = mk p.1 := by
          rw [hmk_eq]
          simp
        have hrp : rep (mk ((p.1 : Bits n) + p.2)) = p.1 := by
          rw [hmkp, hRfix _ p.1.2]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp only
          rw [hrp]
        · simp only
          rw [hrp, add_sub_cancel_left] }
  have hSig : (SigmaDelta G).ncard = Nat.card R * Nat.card W := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod]
  rw [hSig, hX, hfin]
  constructor
  · rw [Nat.mul_div_cancel _ (by positivity)]
  · exact Dvd.intro_left _ rfl
