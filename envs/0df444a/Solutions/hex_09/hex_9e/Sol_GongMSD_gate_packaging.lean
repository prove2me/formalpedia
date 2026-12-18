-- Prove2me | solution 1 for GongMSD.gate_packaging
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:10:44.331493+00:00
-- url     : https://prove2.me/submissions/9451e520-e52f-478c-b4fa-49bd66862e44

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19GP

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

/-! ### A Clifford toolkit on `n` qubits -/

section Cliff
variable {n : ℕ}

def permM (B : QBits (Fin n) → QBits (Fin n)) : QOp (Fin n) :=
  Matrix.of fun y x => if y = B x then 1 else 0

theorem XZ_apply (a b x y : QBits (Fin n)) :
    (pauliX a * pauliZ b) x y = if x = y + a then sgn (∑ i, b i * y i) else 0 := by
  rw [Matrix.mul_apply]
  simp only [pauliX, pauliZ, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · simp only [if_pos rfl]
    split_ifs <;> simp
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ y) h

theorem left_perm (B Binv : QBits (Fin n) → QBits (Fin n)) (h1 : ∀ x, Binv (B x) = x)
    (h2 : ∀ y, B (Binv y) = y) (N : QOp (Fin n)) (u y : QBits (Fin n)) :
    (permM B * N) u y = N (Binv u) y := by
  rw [Matrix.mul_apply]
  have e : ∀ x, (permM B u x * N x y) = if x = Binv u then N x y else 0 := by
    intro x
    simp only [permM, Matrix.of_apply]
    by_cases hx : x = Binv u
    · rw [if_pos (by rw [hx, h2]), if_pos hx, one_mul]
    · rw [if_neg (fun h => hx (by rw [h, h1])), if_neg hx, zero_mul]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_star_perm (B Binv : QBits (Fin n) → QBits (Fin n)) (h1 : ∀ x, Binv (B x) = x)
    (h2 : ∀ y, B (Binv y) = y) (N : QOp (Fin n)) (u v : QBits (Fin n)) :
    (N * star (permM B)) u v = N u (Binv v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * star (permM B) y v = if y = Binv v then N u y else 0 := by
    intro y
    simp only [Matrix.star_apply, permM, Matrix.of_apply]
    by_cases hy : y = Binv v
    · rw [if_pos (by rw [hy, h2]), if_pos hy, star_one, mul_one]
    · rw [if_neg (fun h => hy (by rw [h, h1])), if_neg hy, star_zero, mul_zero]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem right_perm (B : QBits (Fin n) → QBits (Fin n)) (N : QOp (Fin n)) (u v : QBits (Fin n)) :
    (N * permM B) u v = N u (B v) := by
  rw [Matrix.mul_apply]
  have e : ∀ y, N u y * permM B y v = if y = B v then N u y else 0 := by
    intro y
    simp only [permM, Matrix.of_apply]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem zv0 : ZMod.val (0 : ZMod 2) = 0 := rfl
theorem zv1 : ZMod.val (1 : ZMod 2) = 1 := rfl
theorem z11 : (1 : ZMod 2) + 1 = 0 := rfl

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by revert b; decide) with rfl | rfl <;>
    simp [sgn, zv0, zv1, z11]

theorem sgn_norm (a : ZMod 2) : ‖sgn a‖ = 1 := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp [sgn, zv0, zv1]

theorem sgn_star (a : ZMod 2) : star (sgn a) = sgn a := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp [sgn, zv0, zv1]

theorem sgn_mul_self (a : ZMod 2) : sgn a * sgn a = 1 := by
  rw [← sgn_add]; rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;> simp [sgn, zv0, z11]

theorem perm_clifford (B Binv L : QBits (Fin n) → QBits (Fin n)) (h1 : ∀ x, Binv (B x) = x)
    (h2 : ∀ y, B (Binv y) = y) (haff : ∀ x a, B (x + a) = B x + L a)
    (hb : ∀ b : QBits (Fin n), ∃ b' : QBits (Fin n), ∃ κ : ZMod 2,
      ∀ v, ∑ i, b i * Binv v i = ∑ i, b' i * v i + κ) :
    IsClifford (permM B) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext u v
    rw [left_perm B Binv h1 h2, Matrix.star_apply]
    simp only [permM, Matrix.of_apply, h2, Matrix.one_apply]
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  · rintro P ⟨c, hc, a, b, rfl⟩
    obtain ⟨b', κ, hb'⟩ := hb b
    refine ⟨c * sgn κ, by rw [norm_mul, hc, sgn_norm, one_mul], L a, b', ?_⟩
    have key : permM B * (pauliX a * pauliZ b) * star (permM B) =
        sgn κ • (pauliX (L a) * pauliZ b') := by
      ext u v
      rw [right_star_perm B Binv h1 h2, left_perm B Binv h1 h2, XZ_apply, Matrix.smul_apply, XZ_apply,
        hb' v]
      have : Binv u = Binv v + a ↔ u = v + L a := by
        constructor
        · intro h; rw [← h2 u, h, haff, h2]
        · intro h
          have : B (Binv v + a) = u := by rw [haff, h2, h]
          rw [← this, h1]
      simp only [this]
      split_ifs <;> simp [sgn_add, mul_comm]
    rw [Matrix.mul_smul, Matrix.smul_mul, key, smul_smul]

theorem sign_perm (P Pinv : QBits (Fin n) → QBits (Fin n)) (h1 : ∀ x, Pinv (P x) = x)
    (h2 : ∀ y, P (Pinv y) = y) (g : QBits (Fin n) → ZMod 2) :
    permM Pinv * signGate g * permM P = signGate (fun x => g (P x)) := by
  ext x x'
  rw [right_perm, left_perm Pinv P h2 h1]
  simp only [signGate, diagGate, Matrix.diagonal_apply]
  have hinj : P x = P x' ↔ x = x' := ⟨fun h => by rw [← h1 x, h, h1], fun h => by rw [h]⟩
  simp only [hinj]

theorem signGate_add (f g : QBits (Fin n) → ZMod 2) :
    signGate (fun x => f x + g x) = signGate f * signGate g := by
  simp only [signGate, diagGate, Matrix.diagonal_mul_diagonal, sgn_add]

theorem clifford_mul (U V : QOp (Fin n)) (hU : IsClifford U) (hV : IsClifford V) :
    IsClifford (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 := hV.2 P hP
  have h2 := hU.2 _ h1
  have e : U * V * P * star (U * V) = U * (V * P * star V) * star U := by
    rw [star_mul]; simp only [Matrix.mul_assoc]
  rw [e]; exact h2

theorem clifford_smul (c : ℂ) (hc : ‖c‖ = 1) (U : QOp (Fin n)) (hU : IsClifford U) :
    IsClifford (c • U) := by
  refine ⟨?_, fun P hP => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have hu := Matrix.mem_unitaryGroup_iff.mp hU.1
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul]
    have : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [this, one_smul]
  · have h := hU.2 P hP
    have e : c • U * P * star (c • U) = (c * star c) • (U * P * star U) := by
      rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1; ring
    have : c * star c = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [e, this, one_smul]; exact h

/-- the dual of an additive map on bit vectors -/
theorem additive_dual (F : QBits (Fin n) → QBits (Fin n)) (hF : ∀ x y, F (x + y) = F x + F y)
    (b : QBits (Fin n)) : ∃ b' : QBits (Fin n), ∃ κ : ZMod 2, ∀ v, ∑ i, b i * F v i = ∑ i, b' i * v i + κ := by
  let φ : QBits (Fin n) →+ QBits (Fin n) := AddMonoidHom.mk' F hF
  refine ⟨fun j => ∑ i, b i * F (Pi.single j 1) i, 0, fun v => ?_⟩
  have hv : v = ∑ j, v j • (Pi.single j 1 : QBits (Fin n)) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  have hsm : ∀ (c : ZMod 2) (x : QBits (Fin n)), F (c • x) = c • F x := by
    intro c x
    rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
    · have h0 : F 0 = 0 := by
        have := hF 0 0; rw [add_zero] at this
        exact left_eq_add.mp this
      simp [h0]
    · simp
  have hFv : F v = ∑ j, v j • F (Pi.single j 1) := by
    conv_lhs => rw [hv]
    show φ (∑ j, v j • (Pi.single j 1 : QBits (Fin n))) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  rw [hFv, add_zero]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem linear_clifford (P Pinv : QBits (Fin n) → QBits (Fin n)) (h1 : ∀ x, Pinv (P x) = x)
    (h2 : ∀ y, P (Pinv y) = y) (hP : ∀ x y, P (x + y) = P x + P y) : IsClifford (permM P) := by
  have hPinv : ∀ x y, Pinv (x + y) = Pinv x + Pinv y := by
    intro x y
    have : P (Pinv x + Pinv y) = x + y := by rw [hP, h2, h2]
    rw [← this, h1]
  exact perm_clifford P Pinv P h1 h2 hP (additive_dual Pinv hPinv)

/-- a diagonal `±1` gate with quadratic phase is Clifford -/
theorem quad_clifford (q : QBits (Fin n) → ZMod 2)
    (hq : ∀ a y : QBits (Fin n), q (y + a) + q y =
      ∑ k, (q (a + Pi.single k 1) + q a + q (Pi.single k 1)) * y k + q a) :
    IsClifford (signGate q) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp only [signGate, diagGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext x
    simp only [Pi.star_apply, sgn_star, sgn_mul_self]
  · rintro P ⟨c, hc, a, b, rfl⟩
    let b'' : QBits (Fin n) := fun k => q (a + Pi.single k 1) + q a + q (Pi.single k 1)
    refine ⟨c * sgn (q a), by rw [norm_mul, hc, sgn_norm, one_mul], a, b + b'', ?_⟩
    have key : signGate q * (pauliX a * pauliZ b) * star (signGate q) =
        sgn (q a) • (pauliX a * pauliZ (b + b'')) := by
      ext u v
      simp only [signGate, diagGate, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, XZ_apply, Pi.star_apply, sgn_star,
        smul_eq_mul]
      split_ifs with h
      · subst h
        have e := hq a v
        have : sgn (q (v + a)) * sgn (∑ i, b i * v i) * sgn (q v) =
            sgn (q a) * sgn (∑ i, (b + b'') i * v i) := by
          rw [← sgn_add, ← sgn_add, ← sgn_add]
          congr 1
          have hsplit : ∑ i, (b + b'') i * v i = ∑ i, b i * v i + ∑ i, b'' i * v i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, add_mul]
          rw [hsplit]
          simp only [b'']
          linear_combination e
        rw [this]
      · simp
    rw [Matrix.mul_smul, Matrix.smul_mul, key, smul_smul]

theorem cequiv_trans {U V W : QOp (Fin n)} (h1 : CliffordEquivalent U V) (h2 : CliffordEquivalent V W) :
    CliffordEquivalent U W := by
  obtain ⟨C, C', hC, hC', rfl⟩ := h1
  obtain ⟨D, D', hD, hD', rfl⟩ := h2
  exact ⟨C * D, D' * C', clifford_mul _ _ hC hD, clifford_mul _ _ hD' hC', by simp only [Matrix.mul_assoc]⟩

end Cliff


abbrev F4 := BinField 2

theorem two4 : (2 : F4) = 0 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

/-! ### A computable model of `F_4`: `0, 1, 2 = ω, 3 = ω + 1 = ω²` -/

def madd4 (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def mmul4 (a b : Fin 4) : Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] a b

def emb4 (ω : F4) : Fin 4 → F4 := ![0, 1, ω, ω + 1]

theorem emb_add (ω : F4) (a b : Fin 4) : emb4 ω (madd4 a b) = emb4 ω a + emb4 ω b := by
  have h2 := two4
  fin_cases a <;> fin_cases b <;> simp [madd4, emb4] <;> grind

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_mul (a b : Fin 4) : emb4 ω (mmul4 a b) = emb4 ω a * emb4 ω b := by
  have h2 := two4
  fin_cases a <;> fin_cases b <;> simp [mmul4, emb4] <;> grind

theorem emb_inj : Function.Injective (emb4 ω) := by
  have h2 := two4
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb4] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb4 ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj ω hω, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num⟩

end

/-! ### The trace `F_4 → F_2` -/

theorem trace_formula4 (x : F4) : algebraMap (ZMod 2) F4 (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

theorem tr4_add (x y : F4) : tr (x + y) = tr x + tr y := by
  unfold tr; exact map_add _ x y

theorem tr4_smul (c : ZMod 2) (x : F4) : tr (algebraMap (ZMod 2) F4 c * x) = c * tr x := by
  unfold tr; rw [← Algebra.smul_def, map_smul, smul_eq_mul]

def trM4 (m : Fin 4) : Fin 4 := madd4 m (mmul4 m m)

theorem tr_emb (ω : F4) (hω : ω ^ 2 = ω + 1) (m : Fin 4) :
    tr (emb4 ω m) = if trM4 m = 1 then 1 else 0 := by
  apply (algebraMap (ZMod 2) F4).injective
  rw [trace_formula4]
  have : emb4 ω (trM4 m) = emb4 ω m + emb4 ω m ^ 2 := by
    rw [trM4, emb_add, emb_mul ω hω]; ring
  rw [← this]
  have h01 : ∀ m : Fin 4, trM4 m = 0 ∨ trM4 m = 1 := by decide
  rcases h01 m with h | h
  · rw [h, if_neg (by decide)]; simp [emb4]
  · rw [h, if_pos rfl]; simp [emb4]


/-! ### Part 1: `CS` on an `F_4` qudit -/

theorem part1 : ∀ ω : BinField 2, ω ^ 2 = ω + 1 → ∀ γ : BinField 2,
    liftBit 4 (tr (γ * ω)) * liftBit 4 (tr (γ * ω ^ 2)) =
      liftBit 4 (toBit (γ ^ 3)) - liftBit 4 (tr γ) := by
  intro ω hω γ
  obtain ⟨m, rfl⟩ := (emb_bij ω hω).2 γ
  have hz0 : ∀ m : Fin 4, mmul4 m (mmul4 m m) = 0 ↔ m = 0 := by decide
  have hz : emb4 ω (mmul4 m (mmul4 m m)) = 0 ↔ m = 0 := by
    rw [show (0 : F4) = emb4 ω 0 from rfl, (emb_inj ω hω).eq_iff]
    exact hz0 m
  have e0 : emb4 ω m * ω = emb4 ω (mmul4 m 2) := by rw [emb_mul ω hω]; rfl
  have e1 : emb4 ω m * ω ^ 2 = emb4 ω (mmul4 m 3) := by rw [emb_mul ω hω, hω]; rfl
  have e3 : emb4 ω m ^ 3 = emb4 ω (mmul4 m (mmul4 m m)) := by
    rw [emb_mul ω hω, emb_mul ω hω]; ring
  rw [e0, e1, tr_emb ω hω, tr_emb ω hω, tr_emb ω hω]
  unfold toBit
  rw [e3]
  by_cases hm : m = 0
  · rw [if_pos (hz.mpr hm)]; subst hm; unfold liftBit; decide
  · rw [if_neg (fun h => hm (hz.mp h))]
    clear e0 e1 e3 hz hz0
    revert m; unfold liftBit; decide

/-! ### Part 2: `F_8` -/

theorem pow7_F8 (γ : BinField 3) : γ ^ 7 = if γ = 0 then 0 else 1 := by
  split_ifs with h
  · rw [h]; norm_num
  · have := FiniteField.pow_card_sub_one_eq_one γ h
    rwa [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by norm_num)] at this

def shift1 {n : ℕ} (x : QBits (Fin n)) : QBits (Fin n) := x + fun _ => 1

theorem shift1_clifford {n : ℕ} : IsClifford (permM (shift1 (n := n))) := by
  have hinv : ∀ x : QBits (Fin n), shift1 (shift1 x) = x := by
    intro x; funext i; simp only [shift1, Pi.add_apply]; rw [add_assoc, z11, add_zero]
  refine perm_clifford shift1 shift1 id hinv hinv (fun x a => by simp only [shift1, id]; abel) ?_
  intro b
  refine ⟨b, ∑ i, b i, fun v => ?_⟩
  simp only [shift1, Pi.add_apply, mul_add, mul_one, Finset.sum_add_distrib]

theorem part2 : ∀ (B : Module.Basis (Fin 3) (ZMod 2) (BinField 3)) (β : BinField 3),
    (tr β = 0 → u7Gate B β = 1) ∧ (tr β ≠ 0 → CliffordEquivalent (u7Gate B β) cczGate) := by
  intro B β
  have hf : ∀ b, tr (β * quditVal B b ^ 7) = if b = 0 then 0 else tr β := by
    intro b
    rw [pow7_F8]
    have hq : quditVal B b = 0 ↔ b = 0 := by
      unfold quditVal; exact LinearEquiv.map_eq_zero_iff _
    by_cases hb : b = 0
    · rw [if_pos (hq.mpr hb), if_pos hb, mul_zero]; unfold tr; exact map_zero _
    · rw [if_neg (fun h => hb (hq.mp h)), if_neg hb, mul_one]
  constructor
  · intro htr
    unfold u7Gate quditSignGate signGate diagGate
    rw [← Matrix.diagonal_one]
    congr 1; funext b
    simp only [hf, htr]
    split_ifs <;> simp [sgn, zv0]
  · intro htr
    have htr1 : tr β = 1 := (zmod2_cases _).resolve_left htr
    have hinv : ∀ x : QBits (Fin 3), shift1 (shift1 x) = x := by
      intro x; funext i; simp only [shift1, Pi.add_apply]; rw [add_assoc, z11, add_zero]
    have hsp : permM shift1 * cczGate * permM shift1 =
        signGate (fun x : QBits (Fin 3) => shift1 x 0 * shift1 x 1 * shift1 x 2) :=
      sign_perm shift1 shift1 hinv hinv (fun x : QBits (Fin 3) => x 0 * x 1 * x 2)
    have h1 : signGate (fun _ : QBits (Fin 3) => (1 : ZMod 2)) = (-1 : ℂ) • (1 : QOp (Fin 3)) := by
      ext x y
      simp only [signGate, diagGate, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
      split_ifs <;> simp [sgn, zv1]
    have e : u7Gate B β = signGate (fun _ : QBits (Fin 3) => (1 : ZMod 2)) *
        signGate (fun x : QBits (Fin 3) => shift1 x 0 * shift1 x 1 * shift1 x 2) := by
      rw [← signGate_add]
      unfold u7Gate quditSignGate
      congr 1; funext b
      simp only [hf, htr1]
      revert b; simp only [shift1]; decide
    have hu : u7Gate B β = ((-1 : ℂ) • permM shift1) * cczGate * permM shift1 := by
      rw [e, ← hsp, h1]
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    exact ⟨_, _, clifford_smul _ (by simp) _ shift1_clifford, shift1_clifford, hu⟩


namespace M16

abbrev F16 := BinField 4

theorem two16 : (2 : F16) = 0 := by
  have h11 : (1 : F16) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

/-! ### A computable model of `F_16`: bit `i` is the coefficient of `α^i`, `α⁴ = α + 1` -/

def madd (a b : Fin 16) : Fin 16 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 4) a.isLt b.isLt⟩

def mmul (a b : Fin 16) : Fin 16 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    ![0, 2, 4, 6, 8, 10, 12, 14, 3, 1, 7, 5, 11, 9, 15, 13],
    ![0, 3, 6, 5, 12, 15, 10, 9, 11, 8, 13, 14, 7, 4, 1, 2],
    ![0, 4, 8, 12, 3, 7, 11, 15, 6, 2, 14, 10, 5, 1, 13, 9],
    ![0, 5, 10, 15, 7, 2, 13, 8, 14, 11, 4, 1, 9, 12, 3, 6],
    ![0, 6, 12, 10, 11, 13, 7, 1, 5, 3, 9, 15, 14, 8, 2, 4],
    ![0, 7, 14, 9, 15, 8, 1, 6, 13, 10, 3, 4, 2, 5, 12, 11],
    ![0, 8, 3, 11, 6, 14, 5, 13, 12, 4, 15, 7, 10, 2, 9, 1],
    ![0, 9, 1, 8, 2, 11, 3, 10, 4, 13, 5, 12, 6, 15, 7, 14],
    ![0, 10, 7, 13, 14, 4, 9, 3, 15, 5, 8, 2, 1, 11, 6, 12],
    ![0, 11, 5, 14, 10, 1, 15, 4, 7, 12, 2, 9, 13, 6, 8, 3],
    ![0, 12, 11, 7, 5, 9, 14, 2, 10, 6, 1, 13, 15, 3, 4, 8],
    ![0, 13, 9, 4, 1, 12, 8, 5, 2, 15, 11, 6, 3, 14, 10, 7],
    ![0, 14, 15, 1, 13, 3, 2, 12, 9, 7, 6, 8, 4, 10, 11, 5],
    ![0, 15, 13, 2, 9, 6, 4, 11, 1, 14, 12, 3, 8, 7, 5, 10]] a b

def bitT (m : Fin 16) (i : Fin 4) : ZMod 2 :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0],
    ![0, 1, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 1], ![0, 1, 0, 1], ![1, 1, 0, 1],
    ![0, 0, 1, 1], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 1, 1]] m i

theorem bit_madd : ∀ a b : Fin 16, ∀ i : Fin 4, bitT (madd a b) i = bitT a i + bitT b i := by
  decide

def emb (α : F16) (m : Fin 16) : F16 := ∑ i : Fin 4, algebraMap (ZMod 2) F16 (bitT m i) * α ^ i.val

theorem emb_add (α : F16) (a b : Fin 16) : emb α (madd a b) = emb α a + emb α b := by
  simp only [emb, bit_madd, map_add, add_mul, Finset.sum_add_distrib]

theorem emb_zero (α : F16) : emb α 0 = 0 := by simp [emb, bitT, Fin.sum_univ_four]

theorem emb_one (α : F16) : emb α 1 = 1 := by simp [emb, bitT, Fin.sum_univ_four]

theorem emb_two (α : F16) : emb α 2 = α := by simp [emb, bitT, Fin.sum_univ_four]

theorem emb_ite (α : F16) (c : Prop) [Decidable c] (x : Fin 16) :
    emb α (if c then x else 0) = if c then emb α x else 0 := by
  split_ifs <;> simp [emb_zero]

def m2 (a : Fin 16) : Fin 16 := mmul a 2

theorem mmul_decomp : ∀ a b : Fin 16, mmul a b =
    madd (madd (madd (if bitT b 0 = 1 then a else 0) (if bitT b 1 = 1 then m2 a else 0))
      (if bitT b 2 = 1 then m2 (m2 a) else 0)) (if bitT b 3 = 1 then m2 (m2 (m2 a)) else 0) := by
  decide

section
variable (α : F16) (hα : α ^ 4 = α + 1)
include hα

theorem emb_m2 (a : Fin 16) : emb α (m2 a) = emb α a * α := by
  have h2 := two16
  fin_cases a <;> simp [emb, m2, mmul, bitT, Fin.sum_univ_four] <;> grind

theorem emb_mul (a b : Fin 16) : emb α (mmul a b) = emb α a * emb α b := by
  rw [mmul_decomp a b]
  simp only [emb_add, emb_ite, emb_m2 α hα]
  have hb : emb α b = ∑ i : Fin 4, algebraMap (ZMod 2) F16 (bitT b i) * α ^ i.val := rfl
  rw [hb, Fin.sum_univ_four]
  have key : ∀ (i : Fin 4) (x : F16), (if bitT b i = 1 then x else 0) =
      algebraMap (ZMod 2) F16 (bitT b i) * x := by
    intro i x
    rcases zmod2_cases (bitT b i) with h | h <;> simp [h]
  rw [key 0, key 1, key 2, key 3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring

theorem emb_inj : Function.Injective (emb α) := by
  have hinv : ∀ m : Fin 16, m ≠ 0 → ∃ m', mmul m m' = 1 := by decide
  have hz : ∀ m : Fin 16, emb α m = 0 → m = 0 := by
    intro m hm
    by_contra hne
    obtain ⟨m', hm'⟩ := hinv m hne
    have := emb_mul α hα m m'
    rw [hm', emb_one, hm, zero_mul] at this
    exact one_ne_zero this
  intro a b h
  have hs : madd a b = 0 := by
    apply hz
    rw [emb_add, h, ← two_mul, two16, zero_mul]
  have : ∀ a b : Fin 16, madd a b = 0 → a = b := by decide
  exact this a b hs

theorem emb_bij : Function.Bijective (emb α) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj α hα, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]; norm_num⟩

end

def mpowN (x : Fin 16) : ℕ → Fin 16
  | 0 => 1
  | n + 1 => mmul (mpowN x n) x

theorem emb_pow (α : F16) (hα : α ^ 4 = α + 1) (x : Fin 16) (n : ℕ) :
    emb α (mpowN x n) = emb α x ^ n := by
  induction n with
  | zero => simp [mpowN, emb_one]
  | succ n ih => rw [mpowN, emb_mul α hα, ih, pow_succ]


/-! ### The trace `F_16 → F_2` -/

theorem trace_formula (x : F16) : algebraMap (ZMod 2) F16 (tr x) = x + x ^ 2 + x ^ 4 + x ^ 8 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (4:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

def trM (m : Fin 16) : Fin 16 := madd (madd m (mpowN m 2)) (madd (mpowN m 4) (mpowN m 8))

theorem trM_01 : ∀ m : Fin 16, trM m = 0 ∨ trM m = 1 := by decide

theorem tr_emb (α : F16) (hα : α ^ 4 = α + 1) (m : Fin 16) :
    tr (emb α m) = if trM m = 1 then 1 else 0 := by
  apply (algebraMap (ZMod 2) F16).injective
  rw [trace_formula]
  have : emb α (trM m) = emb α m + emb α m ^ 2 + emb α m ^ 4 + emb α m ^ 8 := by
    simp only [trM, emb_add, emb_pow α hα]; ring
  rw [← this]
  rcases trM_01 m with h | h
  · rw [h, if_neg (by decide), emb_zero, map_zero]
  · rw [h, if_pos rfl, emb_one, map_one]


end M16

theorem chain {n : ℕ} (U : QOp (Fin n)) (f : QBits (Fin n) → ZMod 2) (hU : U = signGate f)
    (P Pinv : QBits (Fin n) → QBits (Fin n)) (hP1 : ∀ x, Pinv (P x) = x) (hP2 : ∀ y, P (Pinv y) = y)
    (hP : ∀ x y, P (x + y) = P x + P y)
    (Q Qinv : QBits (Fin n) → QBits (Fin n)) (hQ1 : ∀ x, Qinv (Q x) = x) (hQ2 : ∀ y, Q (Qinv y) = y)
    (hQ : ∀ x y, Q (x + y) = Q x + Q y)
    (A Ainv : QBits (Fin n) → QBits (Fin n)) (hA1 : ∀ x, Ainv (A x) = x) (hA2 : ∀ y, A (Ainv y) = y)
    (hA : ∀ x y, A (x + y) = A x + A y)
    (f0 f1 g q : QBits (Fin n) → ZMod 2) (hf0 : ∀ b, f b = f0 (P b)) (hf1 : ∀ c, f0 c = f1 (Q c))
    (hfA : ∀ x, f1 (A x) = g x + q x)
    (hq : ∀ a y : QBits (Fin n), q (y + a) + q y =
      ∑ k, (q (a + Pi.single k 1) + q a + q (Pi.single k 1)) * y k + q a) :
    CliffordEquivalent U (signGate g) := by
  have hPinv : ∀ x y, Pinv (x + y) = Pinv x + Pinv y := by
    intro x y
    have : P (Pinv x + Pinv y) = x + y := by rw [hP, hP2, hP2]
    rw [← this, hP1]
  have hQinv : ∀ x y, Qinv (x + y) = Qinv x + Qinv y := by
    intro x y
    have : Q (Qinv x + Qinv y) = x + y := by rw [hQ, hQ2, hQ2]
    rw [← this, hQ1]
  have hAinv : ∀ x y, Ainv (x + y) = Ainv x + Ainv y := by
    intro x y
    have : A (Ainv x + Ainv y) = x + y := by rw [hA, hA2, hA2]
    rw [← this, hA1]
  have s1 : signGate f = permM Pinv * signGate f0 * permM P := by
    rw [sign_perm P Pinv hP1 hP2]; congr 1; funext b; exact hf0 b
  have s2 : signGate f0 = permM Qinv * signGate f1 * permM Q := by
    rw [sign_perm Q Qinv hQ1 hQ2]; congr 1; funext c; exact hf1 c
  have s3 : signGate f1 = permM A * signGate (fun x => g x + q x) * permM Ainv := by
    rw [sign_perm Ainv A hA2 hA1]; congr 1; funext c; rw [← hfA, hA2]
  rw [signGate_add] at s3
  refine ⟨permM Pinv * permM Qinv * permM A, signGate q * permM Ainv * permM Q * permM P,
    clifford_mul _ _ (clifford_mul _ _ (linear_clifford Pinv P hP2 hP1 hPinv)
      (linear_clifford Qinv Q hQ2 hQ1 hQinv)) (linear_clifford A Ainv hA1 hA2 hA),
    clifford_mul _ _ (clifford_mul _ _ (clifford_mul _ _ (quad_clifford q hq)
      (linear_clifford Ainv A hA2 hA1 hAinv)) (linear_clifford Q Qinv hQ1 hQ2 hQ))
      (linear_clifford P Pinv hP1 hP2 hP), ?_⟩
  rw [hU, s1, s2, s3]
  simp only [Matrix.mul_assoc]

/-- a root of a factor of a polynomial vanishing on a finite field, when the cofactor is small -/
theorem exists_root_aux {F : Type*} [Field F] [Fintype F] (p r : Polynomial F)
    (hpr : ∀ x, p.eval x * r.eval x = 0) (hr : r ≠ 0) (hdeg : r.natDegree < Fintype.card F) :
    ∃ x, p.eval x = 0 := by
  classical
  by_contra h
  push Not at h
  have hroot : ∀ x, x ∈ r.roots := fun x => (Polynomial.mem_roots hr).mpr
    ((mul_eq_zero.mp (hpr x)).resolve_left (h x))
  have hsub : (Finset.univ : Finset F) ⊆ r.roots.toFinset :=
    fun x _ => Multiset.mem_toFinset.mpr (hroot x)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ] at h1
  have h2 := Multiset.toFinset_card_le r.roots
  have h3 := Polynomial.card_roots' r
  omega

namespace M16

open Polynomial in
theorem exists_alpha : ∃ α : F16, α ^ 4 = α + 1 := by
  have h2 := two16
  have hcard : Fintype.card F16 = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]; norm_num
  let r : F16[X] := X * (X + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
  have hm2 : (X ^ 2 + X + 1 : F16[X]).Monic := by
    rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hm4a : (X ^ 4 + X ^ 3 + 1 : F16[X]).Monic := by
    rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hm4b : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : F16[X]).Monic := by
    rw [add_assoc, add_assoc, add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hr : r ≠ 0 := by
    have : r.Monic := ((((monic_X.mul (monic_X_add_C 1)).mul hm2).mul hm4a).mul hm4b)
    exact this.ne_zero
  have hdeg : r.natDegree < Fintype.card F16 := by
    rw [hcard]
    have : r.natDegree ≤ 12 := by simp only [r]; compute_degree
    omega
  obtain ⟨x, hx⟩ := exists_root_aux (X ^ 4 + X + 1) r (fun x => by
    simp only [r, eval_mul, eval_add, eval_pow, eval_X, eval_one]
    have hx16 : x ^ 16 = x := by
      have := FiniteField.pow_card x; rwa [hcard] at this
    linear_combination hx16 + (x + 2 * x ^ 2 + 4 * x ^ 3 + 6 * x ^ 4 + 9 * x ^ 5 + 13 * x ^ 6 +
      16 * x ^ 7 + 17 * x ^ 8 + 17 * x ^ 9 + 16 * x ^ 10 + 13 * x ^ 11 + 9 * x ^ 12 + 6 * x ^ 13 +
      4 * x ^ 14 + 2 * x ^ 15) * h2) hr hdeg
  refine ⟨x, ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  linear_combination hx - (x + 1) * h2

def code (c : QBits (Fin 4)) : Fin 16 :=
  ⟨(c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val, by
    have h : ∀ x : ZMod 2, x.val ≤ 1 := by decide
    have := h (c 0); have := h (c 1); have := h (c 2); have := h (c 3)
    omega⟩

theorem bit_code : ∀ (c : QBits (Fin 4)) (i : Fin 4), bitT (code c) i = c i := by decide

def e (α : F16) (c : QBits (Fin 4)) : F16 := ∑ i : Fin 4, algebraMap (ZMod 2) F16 (c i) * α ^ i.val

theorem e_code (α : F16) (c : QBits (Fin 4)) : e α c = emb α (code c) := by
  simp only [e, emb, bit_code]

theorem e_add (α : F16) (c c' : QBits (Fin 4)) : e α (c + c') = e α c + e α c' := by
  simp only [e, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem e_bij (α : F16) (hα : α ^ 4 = α + 1) : Function.Bijective (e α) := by
  have hinj : Function.Injective (e α) := by
    intro c c' h
    rw [e_code, e_code] at h
    have := emb_inj α hα h
    funext i
    rw [← bit_code c i, ← bit_code c' i, this]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_eq_nat_card,
    GaloisField.card 2 4 (by norm_num)]

def Amap (x : QBits (Fin 4)) : QBits (Fin 4) := ![x 0 + x 1 + x 3, x 0, x 2, x 1]

def Ainv (y : QBits (Fin 4)) : QBits (Fin 4) := ![y 1, y 3, y 2, y 0 + y 1 + y 3]

def q4 (x : QBits (Fin 4)) : ZMod 2 := x 0 + x 2 + x 1 * x 2 + x 1 * x 3

set_option maxRecDepth 100000 in
theorem f1_model : ∀ x : QBits (Fin 4),
    (if trM (mpowN (code (Amap x)) 7) = 1 then (1 : ZMod 2) else 0) = x 0 * x 1 * x 2 + q4 x := by
  decide +kernel

theorem seventh_root : ∀ m : Fin 16, m ≠ 0 → ∃ d, mpowN d 7 = m := by decide

theorem part3 (B : Module.Basis (Fin 4) (ZMod 2) (BinField 4)) (β : BinField 4) (hβ : β ≠ 0) :
    CliffordEquivalent (u7Gate B β) (signGate fun x => x 0 * x 1 * x 2) := by
  obtain ⟨α, hα⟩ := exists_alpha
  let E := Equiv.ofBijective (e α) (e_bij α hα)
  have hE1 : ∀ y, e α (E.symm y) = y := fun y => E.apply_symm_apply y
  have hE2 : ∀ c, E.symm (e α c) = c := fun c => E.symm_apply_apply c
  have hEadd : ∀ y y', E.symm (y + y') = E.symm y + E.symm y' := by
    intro y y'
    apply (e_bij α hα).1
    rw [hE1, e_add, hE1, hE1]
  obtain ⟨mβ, rfl⟩ := (emb_bij α hα).2 β
  have hmβ : mβ ≠ 0 := fun h => hβ (by rw [h, emb_zero])
  obtain ⟨md, hmd⟩ := seventh_root mβ hmβ
  have hd7 : emb α md ^ 7 = emb α mβ := by rw [← emb_pow α hα, hmd]
  have hd0 : emb α md ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hd7; exact hβ hd7.symm
  refine chain (u7Gate B (emb α mβ)) (fun b => tr (emb α mβ * quditVal B b ^ 7)) rfl
    (fun b => E.symm (quditVal B b)) (fun c => B.equivFun (e α c)) ?_ ?_ ?_
    (fun c => E.symm (emb α md * e α c)) (fun c => E.symm ((emb α md)⁻¹ * e α c)) ?_ ?_ ?_
    Amap Ainv (by decide) (by decide) ?_
    (fun c => tr (emb α mβ * e α c ^ 7)) (fun c => tr (e α c ^ 7)) (fun x => x 0 * x 1 * x 2) q4
    ?_ ?_ ?_ (by unfold q4; decide)
  · intro b; simp only [hE1, quditVal, LinearEquiv.apply_symm_apply]
  · intro c; simp only [quditVal, LinearEquiv.symm_apply_apply, hE2]
  · intro x y; simp only [quditVal, map_add, hEadd]
  · intro c; simp only [hE1, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, hE2]
  · intro c; simp only [hE1, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul, hE2]
  · intro x y; simp only [e_add, mul_add, hEadd]
  · intro x y; funext i; fin_cases i <;> simp [Amap] <;> ring
  · intro b; simp only [hE1]
  · intro c; simp only [hE1, mul_pow, hd7]
  · intro x
    rw [e_code, ← emb_pow α hα, tr_emb α hα, f1_model]

end M16

namespace M32

abbrev F32 := BinField 5

theorem two32 : (2 : F32) = 0 := by
  have h11 : (1 : F32) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

def madd (a b : Fin 32) : Fin 32 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩

def mmul (a b : Fin 32) : Fin 32 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
    ![0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 5, 7, 1, 3, 13, 15, 9, 11, 21, 23, 17, 19, 29, 31, 25, 27],
    ![0, 3, 6, 5, 12, 15, 10, 9, 24, 27, 30, 29, 20, 23, 18, 17, 21, 22, 19, 16, 25, 26, 31, 28, 13, 14, 11, 8, 1, 2, 7, 4],
    ![0, 4, 8, 12, 16, 20, 24, 28, 5, 1, 13, 9, 21, 17, 29, 25, 10, 14, 2, 6, 26, 30, 18, 22, 15, 11, 7, 3, 31, 27, 23, 19],
    ![0, 5, 10, 15, 20, 17, 30, 27, 13, 8, 7, 2, 25, 28, 19, 22, 26, 31, 16, 21, 14, 11, 4, 1, 23, 18, 29, 24, 3, 6, 9, 12],
    ![0, 6, 12, 10, 24, 30, 20, 18, 21, 19, 25, 31, 13, 11, 1, 7, 15, 9, 3, 5, 23, 17, 27, 29, 26, 28, 22, 16, 2, 4, 14, 8],
    ![0, 7, 14, 9, 28, 27, 18, 21, 29, 26, 19, 20, 1, 6, 15, 8, 31, 24, 17, 22, 3, 4, 13, 10, 2, 5, 12, 11, 30, 25, 16, 23],
    ![0, 8, 16, 24, 5, 13, 21, 29, 10, 2, 26, 18, 15, 7, 31, 23, 20, 28, 4, 12, 17, 25, 1, 9, 30, 22, 14, 6, 27, 19, 11, 3],
    ![0, 9, 18, 27, 1, 8, 19, 26, 2, 11, 16, 25, 3, 10, 17, 24, 4, 13, 22, 31, 5, 12, 23, 30, 6, 15, 20, 29, 7, 14, 21, 28],
    ![0, 10, 20, 30, 13, 7, 25, 19, 26, 16, 14, 4, 23, 29, 3, 9, 17, 27, 5, 15, 28, 22, 8, 2, 11, 1, 31, 21, 6, 12, 18, 24],
    ![0, 11, 22, 29, 9, 2, 31, 20, 18, 25, 4, 15, 27, 16, 13, 6, 1, 10, 23, 28, 8, 3, 30, 21, 19, 24, 5, 14, 26, 17, 12, 7],
    ![0, 12, 24, 20, 21, 25, 13, 1, 15, 3, 23, 27, 26, 22, 2, 14, 30, 18, 6, 10, 11, 7, 19, 31, 17, 29, 9, 5, 4, 8, 28, 16],
    ![0, 13, 26, 23, 17, 28, 11, 6, 7, 10, 29, 16, 22, 27, 12, 1, 14, 3, 20, 25, 31, 18, 5, 8, 9, 4, 19, 30, 24, 21, 2, 15],
    ![0, 14, 28, 18, 29, 19, 1, 15, 31, 17, 3, 13, 2, 12, 30, 16, 27, 21, 7, 9, 6, 8, 26, 20, 4, 10, 24, 22, 25, 23, 5, 11],
    ![0, 15, 30, 17, 25, 22, 7, 8, 23, 24, 9, 6, 14, 1, 16, 31, 11, 4, 21, 26, 18, 29, 12, 3, 28, 19, 2, 13, 5, 10, 27, 20],
    ![0, 16, 5, 21, 10, 26, 15, 31, 20, 4, 17, 1, 30, 14, 27, 11, 13, 29, 8, 24, 7, 23, 2, 18, 25, 9, 28, 12, 19, 3, 22, 6],
    ![0, 17, 7, 22, 14, 31, 9, 24, 28, 13, 27, 10, 18, 3, 21, 4, 29, 12, 26, 11, 19, 2, 20, 5, 1, 16, 6, 23, 15, 30, 8, 25],
    ![0, 18, 1, 19, 2, 16, 3, 17, 4, 22, 5, 23, 6, 20, 7, 21, 8, 26, 9, 27, 10, 24, 11, 25, 12, 30, 13, 31, 14, 28, 15, 29],
    ![0, 19, 3, 16, 6, 21, 5, 22, 12, 31, 15, 28, 10, 25, 9, 26, 24, 11, 27, 8, 30, 13, 29, 14, 20, 7, 23, 4, 18, 1, 17, 2],
    ![0, 20, 13, 25, 26, 14, 23, 3, 17, 5, 28, 8, 11, 31, 6, 18, 7, 19, 10, 30, 29, 9, 16, 4, 22, 2, 27, 15, 12, 24, 1, 21],
    ![0, 21, 15, 26, 30, 11, 17, 4, 25, 12, 22, 3, 7, 18, 8, 29, 23, 2, 24, 13, 9, 28, 6, 19, 14, 27, 1, 20, 16, 5, 31, 10],
    ![0, 22, 9, 31, 18, 4, 27, 13, 1, 23, 8, 30, 19, 5, 26, 12, 2, 20, 11, 29, 16, 6, 25, 15, 3, 21, 10, 28, 17, 7, 24, 14],
    ![0, 23, 11, 28, 22, 1, 29, 10, 9, 30, 2, 21, 31, 8, 20, 3, 18, 5, 25, 14, 4, 19, 15, 24, 27, 12, 16, 7, 13, 26, 6, 17],
    ![0, 24, 21, 13, 15, 23, 26, 2, 30, 6, 11, 19, 17, 9, 4, 28, 25, 1, 12, 20, 22, 14, 3, 27, 7, 31, 18, 10, 8, 16, 29, 5],
    ![0, 25, 23, 14, 11, 18, 28, 5, 22, 15, 1, 24, 29, 4, 10, 19, 9, 16, 30, 7, 2, 27, 21, 12, 31, 6, 8, 17, 20, 13, 3, 26],
    ![0, 26, 17, 11, 7, 29, 22, 12, 14, 20, 31, 5, 9, 19, 24, 2, 28, 6, 13, 23, 27, 1, 10, 16, 18, 8, 3, 25, 21, 15, 4, 30],
    ![0, 27, 19, 8, 3, 24, 16, 11, 6, 29, 21, 14, 5, 30, 22, 13, 12, 23, 31, 4, 15, 20, 28, 7, 10, 17, 25, 2, 9, 18, 26, 1],
    ![0, 28, 29, 1, 31, 3, 2, 30, 27, 7, 6, 26, 4, 24, 25, 5, 19, 15, 14, 18, 12, 16, 17, 13, 8, 20, 21, 9, 23, 11, 10, 22],
    ![0, 29, 31, 2, 27, 6, 4, 25, 19, 14, 12, 17, 8, 21, 23, 10, 3, 30, 28, 1, 24, 5, 7, 26, 16, 13, 15, 18, 11, 22, 20, 9],
    ![0, 30, 25, 7, 23, 9, 14, 16, 11, 21, 18, 12, 28, 2, 5, 27, 22, 8, 15, 17, 1, 31, 24, 6, 29, 3, 4, 26, 10, 20, 19, 13],
    ![0, 31, 27, 4, 19, 12, 8, 23, 3, 28, 24, 7, 16, 15, 11, 20, 6, 25, 29, 2, 21, 10, 14, 17, 5, 26, 30, 1, 22, 9, 13, 18]] a b

def bitT (m : Fin 32) (i : Fin 5) : ZMod 2 :=
  ![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 1, 0, 0], ![1, 1, 1, 0, 0], ![0, 0, 0, 1, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 1, 0], ![1, 1, 0, 1, 0], ![0, 0, 1, 1, 0], ![1, 0, 1, 1, 0], ![0, 1, 1, 1, 0], ![1, 1, 1, 1, 0], ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 1], ![0, 1, 0, 0, 1], ![1, 1, 0, 0, 1], ![0, 0, 1, 0, 1], ![1, 0, 1, 0, 1], ![0, 1, 1, 0, 1], ![1, 1, 1, 0, 1], ![0, 0, 0, 1, 1], ![1, 0, 0, 1, 1], ![0, 1, 0, 1, 1], ![1, 1, 0, 1, 1], ![0, 0, 1, 1, 1], ![1, 0, 1, 1, 1], ![0, 1, 1, 1, 1], ![1, 1, 1, 1, 1]] m i

set_option maxRecDepth 100000 in
theorem bit_madd : ∀ a b : Fin 32, ∀ i : Fin 5, bitT (madd a b) i = bitT a i + bitT b i := by
  decide +kernel

def emb (α : F32) (m : Fin 32) : F32 := ∑ i : Fin 5, algebraMap (ZMod 2) F32 (bitT m i) * α ^ i.val

theorem emb_add (α : F32) (a b : Fin 32) : emb α (madd a b) = emb α a + emb α b := by
  simp only [emb, bit_madd, map_add, add_mul, Finset.sum_add_distrib]

theorem emb_zero (α : F32) : emb α 0 = 0 := by simp [emb, bitT, Fin.sum_univ_five]

theorem emb_one (α : F32) : emb α 1 = 1 := by simp [emb, bitT, Fin.sum_univ_five]

theorem emb_two (α : F32) : emb α 2 = α := by simp [emb, bitT, Fin.sum_univ_five]

theorem emb_ite (α : F32) (c : Prop) [Decidable c] (x : Fin 32) :
    emb α (if c then x else 0) = if c then emb α x else 0 := by
  split_ifs <;> simp [emb_zero]

def m2 (a : Fin 32) : Fin 32 := mmul a 2

set_option maxRecDepth 100000 in
theorem mmul_decomp : ∀ a b : Fin 32, mmul a b =
    madd (madd (madd (madd (if bitT b 0 = 1 then a else 0) (if bitT b 1 = 1 then m2 a else 0))
      (if bitT b 2 = 1 then m2 (m2 a) else 0)) (if bitT b 3 = 1 then m2 (m2 (m2 a)) else 0))
      (if bitT b 4 = 1 then m2 (m2 (m2 (m2 a))) else 0) := by
  decide +kernel

section
variable (α : F32) (hα : α ^ 5 = α ^ 2 + 1)
include hα

theorem emb_m2 (a : Fin 32) : emb α (m2 a) = emb α a * α := by
  have h2 := two32
  fin_cases a <;> simp [emb, m2, mmul, bitT, Fin.sum_univ_five] <;> grind

theorem emb_mul (a b : Fin 32) : emb α (mmul a b) = emb α a * emb α b := by
  rw [mmul_decomp a b]
  simp only [emb_add, emb_ite, emb_m2 α hα]
  have hb : emb α b = ∑ i : Fin 5, algebraMap (ZMod 2) F32 (bitT b i) * α ^ i.val := rfl
  rw [hb, Fin.sum_univ_five]
  have key : ∀ (i : Fin 5) (x : F32), (if bitT b i = 1 then x else 0) =
      algebraMap (ZMod 2) F32 (bitT b i) * x := by
    intro i x
    rcases zmod2_cases (bitT b i) with h | h <;> simp [h]
  rw [key 0, key 1, key 2, key 3, key 4]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [h3, h4]
  ring

theorem emb_inj : Function.Injective (emb α) := by
  have hinv : ∀ m : Fin 32, m ≠ 0 → ∃ m', mmul m m' = 1 := by decide
  have hz : ∀ m : Fin 32, emb α m = 0 → m = 0 := by
    intro m hm
    by_contra hne
    obtain ⟨m', hm'⟩ := hinv m hne
    have := emb_mul α hα m m'
    rw [hm', emb_one, hm, zero_mul] at this
    exact one_ne_zero this
  intro a b h
  have hs : madd a b = 0 := by
    apply hz
    rw [emb_add, h, ← two_mul, two32, zero_mul]
  have : ∀ a b : Fin 32, madd a b = 0 → a = b := by decide
  exact this a b hs

theorem emb_bij : Function.Bijective (emb α) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj α hα, by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, GaloisField.card 2 5 (by norm_num)]; norm_num⟩

end

def mpowN (x : Fin 32) : ℕ → Fin 32
  | 0 => 1
  | n + 1 => mmul (mpowN x n) x

theorem emb_pow (α : F32) (hα : α ^ 5 = α ^ 2 + 1) (x : Fin 32) (n : ℕ) :
    emb α (mpowN x n) = emb α x ^ n := by
  induction n with
  | zero => simp [mpowN, emb_one]
  | succ n ih => rw [mpowN, emb_mul α hα, ih, pow_succ]

theorem trace_formula (x : F32) :
    algebraMap (ZMod 2) F32 (tr x) = x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (5:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ]

def trM (m : Fin 32) : Fin 32 :=
  madd (madd (madd (madd m (mpowN m 2)) (mpowN m 4)) (mpowN m 8)) (mpowN m 16)

theorem trM_01 : ∀ m : Fin 32, trM m = 0 ∨ trM m = 1 := by decide

theorem tr_emb (α : F32) (hα : α ^ 5 = α ^ 2 + 1) (m : Fin 32) :
    tr (emb α m) = if trM m = 1 then 1 else 0 := by
  apply (algebraMap (ZMod 2) F32).injective
  rw [trace_formula]
  have : emb α (trM m) = emb α m + emb α m ^ 2 + emb α m ^ 4 + emb α m ^ 8 + emb α m ^ 16 := by
    simp only [trM, emb_add, emb_pow α hα]
  rw [← this]
  rcases trM_01 m with h | h
  · rw [h, if_neg (by decide), emb_zero, map_zero]
  · rw [h, if_pos rfl, emb_one, map_one]

open Polynomial in
theorem exists_alpha : ∃ α : F32, α ^ 5 = α ^ 2 + 1 := by
  have h2 := two32
  have hcard : Fintype.card F32 = 32 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 5 (by norm_num)]; norm_num
  let r : F32[X] := X * (X + 1) * (X ^ 5 + X ^ 3 + 1) * (X ^ 5 + X ^ 3 + X ^ 2 + X + 1) *
    (X ^ 5 + X ^ 4 + X ^ 2 + X + 1) * (X ^ 5 + X ^ 4 + X ^ 3 + X + 1) * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
  have hm1 : (X ^ 5 + X ^ 3 + 1 : F32[X]).Monic := by
    rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hm2 : (X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : F32[X]).Monic := by
    rw [add_assoc, add_assoc, add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hm3 : (X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : F32[X]).Monic := by
    rw [add_assoc, add_assoc, add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hm4 : (X ^ 5 + X ^ 4 + X ^ 3 + X + 1 : F32[X]).Monic := by
    rw [add_assoc, add_assoc, add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hm5 : (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : F32[X]).Monic := by
    rw [add_assoc, add_assoc, add_assoc]; exact monic_X_pow_add (by compute_degree!)
  have hr : r ≠ 0 := by
    have : r.Monic := ((((((monic_X.mul (monic_X_add_C 1)).mul hm1).mul hm2).mul hm3).mul hm4).mul hm5)
    exact this.ne_zero
  have hdeg : r.natDegree < Fintype.card F32 := by
    rw [hcard]
    have : r.natDegree ≤ 27 := by simp only [r]; compute_degree
    omega
  obtain ⟨x, hx⟩ := exists_root_aux (X ^ 5 + X ^ 2 + 1) r (fun x => by
    simp only [r, eval_mul, eval_add, eval_pow, eval_X, eval_one]
    have hx32 : x ^ 32 = x := by
      have := FiniteField.pow_card x; rwa [hcard] at this
    linear_combination hx32 + (x + 2 * x ^ 2 + 5 * x ^ 3 + 11 * x ^ 4 + 21 * x ^ 5 + 38 * x ^ 6 +
      63 * x ^ 7 + 96 * x ^ 8 + 139 * x ^ 9 + 189 * x ^ 10 + 248 * x ^ 11 + 308 * x ^ 12 +
      363 * x ^ 13 + 413 * x ^ 14 + 447 * x ^ 15 + 469 * x ^ 16 + 469 * x ^ 17 + 447 * x ^ 18 +
      413 * x ^ 19 + 363 * x ^ 20 + 308 * x ^ 21 + 248 * x ^ 22 + 189 * x ^ 23 + 139 * x ^ 24 +
      96 * x ^ 25 + 63 * x ^ 26 + 38 * x ^ 27 + 21 * x ^ 28 + 11 * x ^ 29 + 5 * x ^ 30 +
      2 * x ^ 31) * h2) hr hdeg
  refine ⟨x, ?_⟩
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  linear_combination hx - (x ^ 2 + 1) * h2

def code (c : QBits (Fin 5)) : Fin 32 :=
  ⟨(c 0).val + 2 * (c 1).val + 4 * (c 2).val + 8 * (c 3).val + 16 * (c 4).val, by
    have h : ∀ x : ZMod 2, x.val ≤ 1 := by decide
    have := h (c 0); have := h (c 1); have := h (c 2); have := h (c 3); have := h (c 4)
    omega⟩

set_option maxRecDepth 100000 in
theorem bit_code : ∀ (c : QBits (Fin 5)) (i : Fin 5), bitT (code c) i = c i := by decide +kernel

def e (α : F32) (c : QBits (Fin 5)) : F32 := ∑ i : Fin 5, algebraMap (ZMod 2) F32 (c i) * α ^ i.val

theorem e_code (α : F32) (c : QBits (Fin 5)) : e α c = emb α (code c) := by
  simp only [e, emb, bit_code]

theorem e_add (α : F32) (c c' : QBits (Fin 5)) : e α (c + c') = e α c + e α c' := by
  simp only [e, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem e_bij (α : F32) (hα : α ^ 5 = α ^ 2 + 1) : Function.Bijective (e α) := by
  have hinj : Function.Injective (e α) := by
    intro c c' h
    rw [e_code, e_code] at h
    have := emb_inj α hα h
    funext i
    rw [← bit_code c i, ← bit_code c' i, this]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_eq_nat_card,
    GaloisField.card 2 5 (by norm_num)]

def Amap (x : QBits (Fin 5)) : QBits (Fin 5) :=
  ![x 0 + x 1 + x 2 + x 3 + x 4, x 0 + x 2 + x 4, x 4, x 0 + x 1 + x 3 + x 4, x 0 + x 3]

def Ainv (y : QBits (Fin 5)) : QBits (Fin 5) :=
  ![y 0 + y 1 + y 2 + y 3, y 2 + y 3 + y 4, y 0 + y 3, y 0 + y 1 + y 2 + y 3 + y 4, y 2]

def q5 (x : QBits (Fin 5)) : ZMod 2 :=
  x 1 + x 3 + x 0 * x 3 + x 2 * x 3 + x 4 + x 1 * x 4 + x 2 * x 4 + x 3 * x 4

set_option maxRecDepth 100000 in
theorem f1_model : ∀ x : QBits (Fin 5),
    (if trM (mpowN (code (Amap x)) 7) = 1 then (1 : ZMod 2) else 0) =
      x 0 * x 1 * x 2 + x 2 * x 3 * x 4 + q5 x := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem seventh_root : ∀ m : Fin 32, m ≠ 0 → ∃ d, mpowN d 7 = m := by decide +kernel

set_option maxRecDepth 100000 in
theorem A_left : ∀ x, Ainv (Amap x) = x := by decide +kernel

set_option maxRecDepth 100000 in
theorem A_right : ∀ y, Amap (Ainv y) = y := by decide +kernel

set_option maxRecDepth 100000 in
theorem q5_quad : ∀ a y : QBits (Fin 5), q5 (y + a) + q5 y =
    ∑ k, (q5 (a + Pi.single k 1) + q5 a + q5 (Pi.single k 1)) * y k + q5 a := by
  unfold q5; decide +kernel

theorem part4 (B : Module.Basis (Fin 5) (ZMod 2) (BinField 5)) (β : BinField 5) (hβ : β ≠ 0) :
    CliffordEquivalent (u7Gate B β) tofSharp := by
  obtain ⟨α, hα⟩ := exists_alpha
  let E := Equiv.ofBijective (e α) (e_bij α hα)
  have hE1 : ∀ y, e α (E.symm y) = y := fun y => E.apply_symm_apply y
  have hE2 : ∀ c, E.symm (e α c) = c := fun c => E.symm_apply_apply c
  have hEadd : ∀ y y', E.symm (y + y') = E.symm y + E.symm y' := by
    intro y y'
    apply (e_bij α hα).1
    rw [hE1, e_add, hE1, hE1]
  obtain ⟨mβ, rfl⟩ := (emb_bij α hα).2 β
  have hmβ : mβ ≠ 0 := fun h => hβ (by rw [h, emb_zero])
  obtain ⟨md, hmd⟩ := seventh_root mβ hmβ
  have hd7 : emb α md ^ 7 = emb α mβ := by rw [← emb_pow α hα, hmd]
  have hd0 : emb α md ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at hd7; exact hβ hd7.symm
  refine chain (u7Gate B (emb α mβ)) (fun b => tr (emb α mβ * quditVal B b ^ 7)) rfl
    (fun b => E.symm (quditVal B b)) (fun c => B.equivFun (e α c)) ?_ ?_ ?_
    (fun c => E.symm (emb α md * e α c)) (fun c => E.symm ((emb α md)⁻¹ * e α c)) ?_ ?_ ?_
    Amap Ainv A_left A_right ?_
    (fun c => tr (emb α mβ * e α c ^ 7)) (fun c => tr (e α c ^ 7))
    (fun x => x 0 * x 1 * x 2 + x 2 * x 3 * x 4) q5 ?_ ?_ ?_ q5_quad
  · intro b; simp only [hE1, quditVal, LinearEquiv.apply_symm_apply]
  · intro c; simp only [quditVal, LinearEquiv.symm_apply_apply, hE2]
  · intro x y; simp only [quditVal, map_add, hEadd]
  · intro c; simp only [hE1, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, hE2]
  · intro c; simp only [hE1, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul, hE2]
  · intro x y; simp only [e_add, mul_add, hEadd]
  · intro x y; funext i; fin_cases i <;> simp [Amap] <;> ring
  · intro b; simp only [hE1]
  · intro c; simp only [hE1, mul_pow, hd7]
  · intro x
    rw [e_code, ← emb_pow α hα, tr_emb α hα, f1_model]

end M32

end A19GP

open A19GP in
theorem solution :
    (∀ ω : BinField 2, ω ^ 2 = ω + 1 → ∀ γ : BinField 2,
        liftBit 4 (tr (γ * ω)) * liftBit 4 (tr (γ * ω ^ 2)) =
          liftBit 4 (toBit (γ ^ 3)) - liftBit 4 (tr γ)) ∧
      (∀ (B : Module.Basis (Fin 3) (ZMod 2) (BinField 3)) (β : BinField 3),
        (tr β = 0 → u7Gate B β = 1) ∧ (tr β ≠ 0 → CliffordEquivalent (u7Gate B β) cczGate)) ∧
      (∀ (B : Module.Basis (Fin 4) (ZMod 2) (BinField 4)) (β : BinField 4), β ≠ 0 →
        CliffordEquivalent (u7Gate B β) (signGate fun x => x 0 * x 1 * x 2)) ∧
      (∀ (B : Module.Basis (Fin 5) (ZMod 2) (BinField 5)) (β : BinField 5), β ≠ 0 →
        CliffordEquivalent (u7Gate B β) tofSharp) :=
  ⟨part1, part2, M16.part3, M32.part4⟩
