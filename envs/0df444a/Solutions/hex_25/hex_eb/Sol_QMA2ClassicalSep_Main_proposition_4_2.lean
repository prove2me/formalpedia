-- Prove2me | solution 1 for QMA2ClassicalSep.Main.proposition_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:23:10.973151+00:00
-- url     : https://prove2.me/submissions/14bb624a-e614-4402-b164-c3aeb066c7c9

import Definitions.hex_c3.hex_bc.Def_QMA2ClassicalSep_Main_QueryModel

open QMA2ClassicalSep.Main

namespace P42

variable {k ℓ : ℕ}

abbrev QS (k ℓ : ℕ) := QSpace k ℓ (Vtx ℓ) Unit

theorem sum_qs (F : QS k ℓ → ℂ) :
    ∑ s, F s = ∑ w : Vtx ℓ, ∑ p : PIdx k, ∑ z : Bool, ∑ v : Vtx ℓ, ∑ u : Vtx ℓ, ∑ t : Bool,
      F (w, ((p, z, v), (u, t)), ()) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]

theorem sum_qs_real (F : QS k ℓ → ℝ) :
    ∑ s, F s = ∑ w : Vtx ℓ, ∑ p : PIdx k, ∑ z : Bool, ∑ v : Vtx ℓ, ∑ u : Vtx ℓ, ∑ t : Bool,
      F (w, ((p, z, v), (u, t)), ()) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]

/-- the controlled swap on a basis state -/
def swapF (s : QS k ℓ) : QS k ℓ :=
  (s.1, ((s.2.1.1.1, s.2.1.1.2.1, if s.2.1.1.2.1 then s.2.1.2.1 else s.2.1.1.2.2),
    (if s.2.1.1.2.1 then s.2.1.1.2.2 else s.2.1.2.1, s.2.1.2.2)), s.2.2)

def sgnF (s : QS k ℓ) : ℂ := if s.2.1.1.2.1 && s.2.1.2.2 then -1 else 1

theorem swapF_swapF (s : QS k ℓ) : swapF (swapF s) = s := by
  obtain ⟨w, ⟨⟨p, z, v⟩, ⟨u, t⟩⟩, e⟩ := s
  cases z <;> rfl

theorem protoU1_apply (s' s : QS k ℓ) :
    protoU1 (k := k) (ℓ := ℓ) s' s = if s = swapF s' then sgnF s' else 0 := by
  obtain ⟨w', ⟨⟨p', z', v'⟩, ⟨u', t'⟩⟩, e'⟩ := s'
  obtain ⟨w, ⟨⟨p, z, v⟩, ⟨u, t⟩⟩, e⟩ := s
  cases z <;> cases z' <;> simp only [protoU1, swapF, sgnF, Prod.mk.injEq, Bool.false_and,
    Bool.true_and, Bool.and_false, Bool.and_true, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq, and_false, false_and, and_true, true_and] <;>
    split_ifs <;> first | rfl | (exfalso; simp_all) | simp_all

theorem ansXor_ansXor (w u : Ans ℓ) : ansXor (ansXor w u) u = w := by
  obtain ⟨⟨a, b⟩, c⟩ := w
  obtain ⟨⟨a', b'⟩, c'⟩ := u
  simp only [ansXor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem queryMap_queryMap (inst : SignedInstance k ℓ) (r : QReg k ℓ) :
    inst.queryMap (inst.queryMap r) = r := by
  obtain ⟨a, w⟩ := r
  simp only [SignedInstance.queryMap, ansXor_ansXor]

theorem oracleFull_apply (inst : SignedInstance k ℓ) (s' s : QS k ℓ) :
    oracleFull (Wt := Vtx ℓ) (E := Unit) inst s' s =
      if s = (s'.1, inst.queryMap s'.2.1, s'.2.2) then 1 else 0 := by
  unfold oracleFull
  obtain ⟨w', q', e'⟩ := s'
  obtain ⟨w, q, e⟩ := s
  have key : q' = inst.queryMap q ↔ q = inst.queryMap q' :=
    ⟨fun h => by rw [h, queryMap_queryMap], fun h => by rw [h, queryMap_queryMap]⟩
  have he : e = e' := Subsingleton.elim _ _
  subst he
  by_cases hw : w = w'
  · subst hw
    by_cases hq : q = inst.queryMap q'
    · subst hq
      simp [queryMap_queryMap]
    · have : ¬ q' = inst.queryMap q := fun h => hq (key.mp h)
      simp [hq, this]
  · have hw' : ¬ w' = w := fun h => hw h.symm
    simp [hw, hw']

theorem mulVec_monomial {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (g : n → n)
    (c : n → ℂ) (hM : ∀ s' s, M s' s = if s = g s' then c s' else 0) (φ : n → ℂ) :
    M.mulVec φ = fun s' => c s' * φ (g s') := by
  funext s'
  simp [Matrix.mulVec, dotProduct, hM, ite_mul, Finset.sum_ite_eq']

theorem monomial_unitary {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (g : n → n)
    (c : n → ℂ) (hM : ∀ s' s, M s' s = if s = g s' then c s' else 0)
    (hg : Function.Injective g) (hc : ∀ s, c s * star (c s) = 1) :
    M ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext s1 s2
  simp only [Matrix.mul_apply, Matrix.star_apply, hM, Matrix.one_apply]
  rw [Finset.sum_eq_single (g s1)]
  · simp only [if_true]
    by_cases h : s1 = s2
    · subst h; simpa using hc s1
    · have : ¬ g s1 = g s2 := fun h' => h (hg h')
      simp [h, this]
  · intro b _ hb
    simp [hb]
  · simp

theorem protoU1_unitary : protoU1 (k := k) (ℓ := ℓ) ∈ Matrix.unitaryGroup (QS k ℓ) ℂ := by
  apply monomial_unitary _ swapF sgnF protoU1_apply
  · intro a b h
    rw [← swapF_swapF a, h, swapF_swapF]
  · intro s
    unfold sgnF
    split_ifs <;> simp

theorem protoP_apply (s' s : QS k ℓ) :
    protoP (k := k) (ℓ := ℓ) s' s =
      if s = (s'.1, ((s'.2.1.1.1, s.2.1.1.2.1, s'.2.1.1.2.2), s'.2.1.2), s'.2.2) then 1 / 2 else 0 := by
  obtain ⟨w', ⟨⟨p', z', v'⟩, ⟨u', t'⟩⟩, e'⟩ := s'
  obtain ⟨w, ⟨⟨p, z, v⟩, ⟨u, t⟩⟩, e⟩ := s
  have he : e = e' := Subsingleton.elim _ _
  subst he
  simp only [protoP, Prod.mk.injEq, and_true, true_and]
  congr 1
  apply propext
  constructor <;> intro h <;> aesop

theorem protoP_herm : (protoP (k := k) (ℓ := ℓ)).IsHermitian := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, protoP]
  by_cases h : s'.1 = s.1 ∧ s'.2.1.1.1 = s.2.1.1.1 ∧ s'.2.1.1.2.2 = s.2.1.1.2.2 ∧ s'.2.1.2 = s.2.1.2
  · have h' : s.1 = s'.1 ∧ s.2.1.1.1 = s'.2.1.1.1 ∧ s.2.1.1.2.2 = s'.2.1.1.2.2 ∧ s.2.1.2 = s'.2.1.2 :=
      ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    rw [if_pos h, if_pos h']
    simp
  · have h' : ¬ (s.1 = s'.1 ∧ s.2.1.1.1 = s'.2.1.1.1 ∧ s.2.1.1.2.2 = s'.2.1.1.2.2 ∧ s.2.1.2 = s'.2.1.2) :=
      fun h2 => h ⟨h2.1.symm, h2.2.1.symm, h2.2.2.1.symm, h2.2.2.2.symm⟩
    rw [if_neg h, if_neg h']
    simp

theorem protoP_idem :
    protoP (k := k) (ℓ := ℓ) * protoP (k := k) (ℓ := ℓ) = protoP (k := k) (ℓ := ℓ) := by
  ext s1 s2
  rw [Matrix.mul_apply, sum_qs]
  obtain ⟨w', ⟨⟨p', z', v'⟩, ⟨u', t'⟩⟩, e'⟩ := s1
  obtain ⟨w, ⟨⟨p, z, v⟩, ⟨u, t⟩⟩, e⟩ := s2
  simp only [protoP, Prod.mk.injEq]
  simp [ite_and, Finset.sum_ite_irrel]

theorem sign_card_eq_prod (P : Fin k → Prop) [DecidablePred P] :
    (if (Finset.univ.filter P).card % 2 = 1 then (-1 : ℂ) else 1) =
      ∏ i, (if P i then (-1 : ℂ) else 1) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter P).card with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem hadK_eq (p' p : PIdx k) :
    hadK p' p = (∏ i, (if p' i = true ∧ p i = true then (-1 : ℂ) else 1)) /
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ) := by
  unfold hadK
  rw [sign_card_eq_prod]

theorem hadK_orth (p1 p2 : PIdx k) :
    ∑ p, hadK p1 p * star (hadK p2 p) = if p1 = p2 then 1 else 0 := by
  have hsq : ((Real.sqrt (2 ^ k) : ℝ) : ℂ) * ((Real.sqrt (2 ^ k) : ℝ) : ℂ) = (2 : ℂ) ^ k := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hne : ((Real.sqrt (2 ^ k) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  simp only [hadK_eq, star_div₀, star_prod, Complex.star_def, Complex.conj_ofReal]
  have hstar : ∀ c : Prop, ∀ [Decidable c],
      (starRingEnd ℂ) (if c then (-1 : ℂ) else 1) = if c then (-1 : ℂ) else 1 := by
    intro c _; split_ifs <;> simp
  simp only [hstar]
  have : ∀ p : PIdx k, (∏ i, (if p1 i = true ∧ p i = true then (-1 : ℂ) else 1)) /
        ((Real.sqrt (2 ^ k) : ℝ) : ℂ) *
      ((∏ i, (if p2 i = true ∧ p i = true then (-1 : ℂ) else 1)) / ((Real.sqrt (2 ^ k) : ℝ) : ℂ)) =
      (∏ i, ((if p1 i = true ∧ p i = true then (-1 : ℂ) else 1) *
        (if p2 i = true ∧ p i = true then (-1 : ℂ) else 1))) / (2 : ℂ) ^ k := by
    intro p
    rw [Finset.prod_mul_distrib, div_mul_div_comm, hsq]
  simp only [this, ← Finset.sum_div]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if p1 i = true ∧ b = true then (-1 : ℂ) else 1) *
        (if p2 i = true ∧ b = true then (-1 : ℂ) else 1))]
  have hterm : ∀ i, ∑ b : Bool, (if p1 i = true ∧ b = true then (-1 : ℂ) else 1) *
      (if p2 i = true ∧ b = true then (-1 : ℂ) else 1) = if p1 i = p2 i then 2 else 0 := by
    intro i
    cases h1 : p1 i <;> cases h2 : p2 i <;> simp <;> norm_num
  simp only [hterm]
  rw [Finset.prod_ite_zero]
  by_cases h : p1 = p2
  · subst h
    simp
  · have : ¬ ∀ i, p1 i = p2 i := fun h' => h (funext h')
    simp [this, h]

theorem had1_orth (z1 z2 : Bool) :
    ∑ z, had1 z1 z * star (had1 z2 z) = if z1 = z2 then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, hsq]
  cases z1 <;> cases z2 <;> simp [had1, Complex.conj_ofReal] <;> field_simp <;>
    simp [hsq2] <;> norm_num

theorem protoU0_unitary : protoU0 (k := k) (ℓ := ℓ) ∈ Matrix.unitaryGroup (QS k ℓ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext s1 s2
  rw [Matrix.mul_apply, sum_qs]
  obtain ⟨w1, ⟨⟨p1, z1, v1⟩, ⟨u1, t1⟩⟩, e1⟩ := s1
  obtain ⟨w2, ⟨⟨p2, z2, v2⟩, ⟨u2, t2⟩⟩, e2⟩ := s2
  simp only [Matrix.star_apply, protoU0, Prod.mk.injEq]
  simp [ite_and, Finset.sum_ite_irrel]
  rw [Matrix.one_apply]
  by_cases h : w2 = w1 ∧ v2 = v1 ∧ u2 = u1 ∧ t2 = t1
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    have he : e1 = e2 := Subsingleton.elim _ _
    subst he
    simp only [if_true, map_mul]
    have e : ∀ x, (hadK p1 x * had1 z1 true * ((starRingEnd ℂ) (hadK p2 x) *
          (starRingEnd ℂ) (had1 z2 true)) + hadK p1 x * had1 z1 false *
          ((starRingEnd ℂ) (hadK p2 x) * (starRingEnd ℂ) (had1 z2 false))) =
        (hadK p1 x * star (hadK p2 x)) * (∑ b, had1 z1 b * star (had1 z2 b)) := by
      intro x
      simp only [Fintype.sum_bool, Complex.star_def]
      ring
    simp only [e, ← Finset.sum_mul, hadK_orth, had1_orth]
    by_cases hp : p1 = p2 <;> by_cases hz : z1 = z2 <;> simp [hp, hz]
  · have hne : ¬ (w1, ((p1, z1, v1), u1, t1), e1) = (w2, ((p2, z2, v2), u2, t2), e2) := by
      intro heq
      simp only [Prod.mk.injEq] at heq
      exact h ⟨heq.1.symm, heq.2.1.1.2.2.symm, heq.2.1.2.1.symm, heq.2.1.2.2.symm⟩
    rw [if_neg hne]
    simp only [← ite_and]
    simp only [if_neg h, map_zero, mul_zero, add_zero, Finset.sum_const_zero]

def v0 : Vtx ℓ := (fun _ => false, fun _ => false)

noncomputable def c0 (k : ℕ) : ℂ := 1 / (((Real.sqrt (2 ^ k) : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))

theorem hadK_zero (p' : PIdx k) : hadK p' (fun _ => false) = 1 / ((Real.sqrt (2 ^ k) : ℝ) : ℂ) := by
  rw [hadK_eq]; simp

theorem had1_false (z : Bool) : had1 z false = 1 / ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp [had1]

theorem phi1_eq (ψ : Vtx ℓ → ℂ) (w : Vtx ℓ) (p : PIdx k) (z : Bool) (v u : Vtx ℓ) (t : Bool) :
    (protoU0 (k := k) (ℓ := ℓ)).mulVec (initVec (k := k) ψ ()) (w, ((p, z, v), (u, t)), ()) =
      if w = v0 ∧ u = v0 ∧ t = false then c0 k * ψ v else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_qs]
  simp only [protoU0, initVec, qzero, Prod.mk.injEq]
  simp [ite_and, Finset.sum_ite_irrel]
  rw [hadK_zero, had1_false]
  simp only [v0, c0, one_div, mul_inv]

theorem phi1_eq' (ψ : Vtx ℓ → ℂ) (w : Vtx ℓ) (p : PIdx k) (z : Bool) (v : Vtx ℓ) (a : Ans ℓ) :
    (protoU0 (k := k) (ℓ := ℓ)).mulVec (initVec (k := k) ψ ()) (w, ((p, z, v), a), ()) =
      if w = v0 ∧ a = (v0, false) then c0 k * ψ v else 0 := by
  obtain ⟨u, t⟩ := a
  rw [phi1_eq]
  simp only [Prod.mk.injEq]

theorem bxor_false (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> simp

theorem ansXor_eq_zero_iff (x y : Ans ℓ) : ansXor x y = (v0, false) ↔ x = y := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨a', b'⟩, c'⟩ := y
  simp only [ansXor, v0, Prod.mk.injEq, funext_iff, bxor_false]

theorem P_mulVec (f : QS k ℓ → ℂ) (w : Vtx ℓ) (p : PIdx k) (z : Bool) (v u : Vtx ℓ) (t : Bool) :
    (protoP (k := k) (ℓ := ℓ)).mulVec f (w, ((p, z, v), (u, t)), ()) =
      (1 / 2) * (f (w, ((p, false, v), (u, t)), ()) + f (w, ((p, true, v), (u, t)), ())) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_qs]
  simp only [protoP, Prod.mk.injEq]
  simp [ite_and, Finset.sum_ite_irrel]
  ring

noncomputable def stateAfter (inst : SignedInstance k ℓ) (ψ : Vtx ℓ → ℂ) : QS k ℓ → ℂ :=
  (protoU1 (k := k) (ℓ := ℓ)).mulVec ((oracleFull (Wt := Vtx ℓ) (E := Unit) inst).mulVec
    ((protoU0 (k := k) (ℓ := ℓ)).mulVec (initVec (k := k) ψ ())))

theorem Pphi_eq (inst : SignedInstance k ℓ) (ψ : Vtx ℓ → ℂ) (w : Vtx ℓ) (p : PIdx k) (z : Bool)
    (v u : Vtx ℓ) (t : Bool) :
    (protoP (k := k) (ℓ := ℓ)).mulVec (stateAfter inst ψ) (w, ((p, z, v), (u, t)), ()) =
      if w = v0 ∧ u = inst.perm p v ∧ t = inst.bit p v then
        (c0 k / 2) * (ψ v + inst.sgn p v * ψ (inst.perm p v)) else 0 := by
  unfold stateAfter
  rw [mulVec_monomial (oracleFull (Wt := Vtx ℓ) (E := Unit) inst)
      (fun s' => (s'.1, inst.queryMap s'.2.1, s'.2.2)) (fun _ => 1) (oracleFull_apply inst),
    mulVec_monomial (protoU1 (k := k) (ℓ := ℓ)) swapF sgnF protoU1_apply, P_mulVec]
  simp only [swapF, sgnF, SignedInstance.queryMap, SignedInstance.oracle, one_mul,
    Bool.false_and, Bool.true_and, if_true, if_false, Bool.false_eq_true]
  rw [phi1_eq', phi1_eq']
  simp only [ansXor_eq_zero_iff]
  have key : ((v, t) = ((inst.perm p).symm u, inst.bit p ((inst.perm p).symm u))) ↔
      ((u, t) = (inst.perm p v, inst.bit p v)) := by
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hu : u = inst.perm p v := by rw [h1]; simp
      exact ⟨hu, by rw [h2, ← h1]⟩
    · rintro ⟨h1, h2⟩
      have hv : v = (inst.perm p).symm u := by rw [h1]; simp
      exact ⟨hv, by rw [h2, ← hv]⟩
  simp only [key]
  by_cases hc : w = v0 ∧ u = inst.perm p v ∧ t = inst.bit p v
  · obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [true_and, if_true, SignedInstance.sgn]
    ring
  · have h1 : ¬ (w = v0 ∧ (u, t) = (inst.perm p v, inst.bit p v)) := by
      rintro ⟨hw, h⟩
      simp only [Prod.mk.injEq] at h
      exact hc ⟨hw, h.1, h.2⟩
    rw [if_neg h1, if_neg h1, if_neg hc]
    ring

theorem protoAcc_eq (inst : SignedInstance k ℓ) (α β : Coord ℓ → ℂ) :
    protoAcc inst α β = ∑ p : PIdx k, ∑ v : Vtx ℓ, 2 * Complex.normSq (c0 k / 2) *
      Complex.normSq (prodVec α β v + inst.sgn p v * prodVec α β (inst.perm p v)) := by
  have hrun : runState protoU (oracleFull (Wt := Vtx ℓ) (E := Unit) inst)
      (initVec (k := k) (prodVec α β) ()) 1 = stateAfter inst (prodVec α β) := by
    simp [runState, protoU, stateAfter]
  unfold protoAcc accRaw
  rw [hrun, sum_qs_real]
  simp only [Pphi_eq, apply_ite Complex.normSq, map_zero]
  simp [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

theorem quad_conjTranspose {n : Type*} [Fintype n] (M : Matrix n n ℂ) (ψ : n → ℂ) :
    star ψ ⬝ᵥ (Matrix.mulVec M.conjTranspose ψ) = star (star ψ ⬝ᵥ (M.mulVec ψ)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

theorem expect_Ham (inst : SignedInstance k ℓ) (ψ : Vtx ℓ → ℂ)
    (hψ : ∑ v, Complex.normSq (ψ v) = 1) :
    expect inst.Ham ψ = (1 / 2 ^ k) * ∑ p : PIdx k,
      (1 / 2) * (1 - (star ψ ⬝ᵥ ((inst.U p).mulVec ψ)).re) := by
  have hone : (star ψ ⬝ᵥ ψ).re = 1 := by
    rw [← hψ]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp
  have hq : ∀ p, (star ψ ⬝ᵥ ((inst.Hp p).mulVec ψ)).re =
      (1 / 2) * (1 - (star ψ ⬝ᵥ ((inst.U p).mulVec ψ)).re) := by
    intro p
    simp only [SignedInstance.Hp, SignedInstance.Gam, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_add,
      quad_conjTranspose, smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.add_re,
      Complex.star_def, Complex.conj_re, hone]
    norm_num
    ring
  unfold expect SignedInstance.Ham
  have hc : (1 / (2 ^ k : ℂ)) = ((1 / 2 ^ k : ℝ) : ℂ) := by push_cast; ring
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul, hc,
    Complex.re_ofReal_mul, Complex.re_sum]
  simp only [hq]

theorem quad_U (inst : SignedInstance k ℓ) (p : PIdx k) (ψ : Vtx ℓ → ℂ) :
    star ψ ⬝ᵥ ((inst.U p).mulVec ψ) =
      ∑ v, ψ v * star (inst.sgn p v * ψ (inst.perm p v)) := by
  simp only [dotProduct, Matrix.mulVec, SignedInstance.U, Pi.star_apply, ite_mul, zero_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, star_mul', SignedInstance.sgn]
  split_ifs <;> simp <;> ring

theorem sum_normSq_term (inst : SignedInstance k ℓ) (p : PIdx k) (ψ : Vtx ℓ → ℂ)
    (hψ : ∑ v, Complex.normSq (ψ v) = 1) :
    ∑ v, Complex.normSq (ψ v + inst.sgn p v * ψ (inst.perm p v)) =
      2 + 2 * (star ψ ⬝ᵥ ((inst.U p).mulVec ψ)).re := by
  have hsg : ∀ v, Complex.normSq (inst.sgn p v) = 1 := by
    intro v; unfold SignedInstance.sgn; split_ifs <;> simp
  have hperm : ∑ v, Complex.normSq (ψ (inst.perm p v)) = 1 := by
    rw [Equiv.sum_comp (inst.perm p) (fun v => Complex.normSq (ψ v))]; exact hψ
  simp only [Complex.normSq_add, Complex.normSq_mul, hsg, one_mul, Finset.sum_add_distrib, hψ,
    hperm, quad_U, Complex.re_sum, ← Finset.mul_sum, Complex.star_def]
  ring

theorem normSq_c0_half : Complex.normSq (c0 k / 2) = 1 / (8 * 2 ^ k) := by
  have h1 : c0 k / 2 = ((1 / (Real.sqrt (2 ^ k) * Real.sqrt 2 * 2) : ℝ) : ℂ) := by
    unfold c0; push_cast; ring
  rw [h1, Complex.normSq_ofReal]
  have h2 : Real.sqrt (2 ^ k) * Real.sqrt (2 ^ k) = 2 ^ k := Real.mul_self_sqrt (by positivity)
  have h3 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h4 : (0 : ℝ) < Real.sqrt (2 ^ k) := Real.sqrt_pos.mpr (by positivity)
  have h5 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  nlinarith [h2, h3]

theorem unit_prodVec (α β : Coord ℓ → ℂ) (hα : IsUnit' α) (hβ : IsUnit' β) :
    ∑ v, Complex.normSq (prodVec α β v) = 1 := by
  unfold IsUnit' at hα hβ
  rw [Fintype.sum_prod_type]
  simp only [prodVec, Complex.normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hα, hβ, one_mul]

theorem acc_formula (inst : SignedInstance k ℓ) (α β : Coord ℓ → ℂ) (hα : IsUnit' α)
    (hβ : IsUnit' β) : protoAcc inst α β = 1 - expect inst.Ham (prodVec α β) := by
  have hψ := unit_prodVec α β hα hβ
  rw [protoAcc_eq, expect_Ham inst _ hψ]
  simp only [← Finset.mul_sum, sum_normSq_term inst _ _ hψ, normSq_c0_half]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem unit_exists : ∃ α : Coord ℓ → ℂ, IsUnit' α := by
  refine ⟨fun x => if x = (fun _ => false) then 1 else 0, ?_⟩
  unfold IsUnit'
  simp [apply_ite Complex.normSq]

theorem sepSet_compact (H : Matrix (Vtx ℓ) (Vtx ℓ) ℂ) :
    IsCompact {e | ∃ α β : Coord ℓ → ℂ, IsUnit' α ∧ IsUnit' β ∧ e = expect H (prodVec α β)} := by
  let K : Set ((Coord ℓ → ℂ) × (Coord ℓ → ℂ)) := {x | IsUnit' x.1 ∧ IsUnit' x.2}
  let F : (Coord ℓ → ℂ) × (Coord ℓ → ℂ) → ℝ := fun x => expect H (prodVec x.1 x.2)
  have hset : {e | ∃ α β : Coord ℓ → ℂ, IsUnit' α ∧ IsUnit' β ∧ e = expect H (prodVec α β)} =
      F '' K := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_image, K, F, Prod.exists]
    constructor
    · rintro ⟨α, β, hα, hβ, rfl⟩
      exact ⟨α, β, ⟨hα, hβ⟩, rfl⟩
    · rintro ⟨α, β, ⟨hα, hβ⟩, rfl⟩
      exact ⟨α, β, hα, hβ, rfl⟩
  rw [hset]
  have hcont : Continuous F := by
    simp only [F, expect, dotProduct, Matrix.mulVec, Pi.star_apply, prodVec]
    fun_prop
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : Continuous fun x : (Coord ℓ → ℂ) × (Coord ℓ → ℂ) => ∑ i, Complex.normSq (x.1 i) := by
        fun_prop
      have h2 : Continuous fun x : (Coord ℓ → ℂ) × (Coord ℓ → ℂ) => ∑ i, Complex.normSq (x.2 i) := by
        fun_prop
      exact (isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : (Coord ℓ → ℂ) × (Coord ℓ → ℂ))) (r := 1)).subset ?_
      rintro ⟨α, β⟩ ⟨hα, hβ⟩
      have hb : ∀ γ : Coord ℓ → ℂ, IsUnit' γ → ‖γ‖ ≤ 1 := by
        intro γ hγ
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
        have hi : Complex.normSq (γ i) ≤ 1 := by
          rw [← hγ]
          exact Finset.single_le_sum (f := fun j => Complex.normSq (γ j))
            (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        rw [Complex.normSq_eq_norm_sq] at hi
        nlinarith [norm_nonneg (γ i)]
      simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hb α hα) (hb β hβ)
  exact hKc.image hcont

theorem sepSet_nonempty (H : Matrix (Vtx ℓ) (Vtx ℓ) ℂ) :
    {e | ∃ α β : Coord ℓ → ℂ, IsUnit' α ∧ IsUnit' β ∧ e = expect H (prodVec α β)}.Nonempty := by
  obtain ⟨α, hα⟩ := unit_exists (ℓ := ℓ)
  exact ⟨_, α, α, hα, hα, rfl⟩

end P42

theorem solution (k ℓ : ℕ) :
    protoU0 (k := k) (ℓ := ℓ) ∈ Matrix.unitaryGroup (QSpace k ℓ (Vtx ℓ) Unit) ℂ ∧
    protoU1 (k := k) (ℓ := ℓ) ∈ Matrix.unitaryGroup (QSpace k ℓ (Vtx ℓ) Unit) ℂ ∧
    (protoP (k := k) (ℓ := ℓ)).IsHermitian ∧
    protoP (k := k) (ℓ := ℓ) * protoP (k := k) (ℓ := ℓ) = protoP (k := k) (ℓ := ℓ) ∧
    ∀ inst : SignedInstance k ℓ,
      (∀ α β : Coord ℓ → ℂ, IsUnit' α → IsUnit' β →
        protoAcc inst α β = 1 - expect inst.Ham (prodVec α β)) ∧
      (IsYes inst → ∃ α β : Coord ℓ → ℂ, IsUnit' α ∧ IsUnit' β ∧
        (13 : ℝ) / 16 ≤ protoAcc inst α β) ∧
      (IsNo inst → ∀ α β : Coord ℓ → ℂ, IsUnit' α → IsUnit' β →
        protoAcc inst α β ≤ (3 : ℝ) / 4) := by
  refine ⟨P42.protoU0_unitary, P42.protoU1_unitary, P42.protoP_herm, P42.protoP_idem,
    fun inst => ⟨?_, ?_, ?_⟩⟩
  · intro α β hα hβ
    exact P42.acc_formula inst α β hα hβ
  · intro hyes
    have hc := P42.sepSet_compact (ℓ := ℓ) inst.Ham
    obtain ⟨α, β, hα, hβ, heq⟩ := hc.sInf_mem (P42.sepSet_nonempty inst.Ham)
    refine ⟨α, β, hα, hβ, ?_⟩
    rw [P42.acc_formula inst α β hα hβ, ← heq]
    unfold IsYes lamSep at hyes
    linarith
  · intro hno α β hα hβ
    have hc := P42.sepSet_compact (ℓ := ℓ) inst.Ham
    have hle : lamSep inst.Ham ≤ expect inst.Ham (prodVec α β) :=
      csInf_le hc.bddBelow ⟨α, β, hα, hβ, rfl⟩
    unfold IsNo at hno
    rw [P42.acc_formula inst α β hα hβ]
    linarith
