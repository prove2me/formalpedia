-- Prove2me | Definitions.hex_01.hex_62.Def_RSLDCap3
-- name    : RSLDCap3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:35.04022+00:00
-- url     : https://prove2.me/theorems/016296fc-61d0-4a99-9530-4d26a2bdcc33
-- title:
--   RS list decoding library, part 3
-- statement:
--   Part 3 of a library formalizing the interpolation step (Section 3) of the capacity-achieving list decoder for Reed–Solomon codes.
--
--   This part sets up the local constraints. At a received point $(\alpha,y)\in\mathbb F_q^2$ a differential polynomial $Q$ is translated to local coordinates by
--   $$X\mapsto \alpha+T,\qquad Y_0\mapsto y+TU,\qquad U\mapsto E+\sum_{j}(-1)^{j}\,T^{j-1}Y_j ,$$
--   and the local constraint of multiplicity $m$ asks that every coefficient of contact order $t+d\,b<m$ (exponent $t$ of $T$, $b$ of $E$) vanish. The part defines the constraint map, the contact envelope of local exponents, counts this envelope (Lemma 3.11 type bounds on the kernel of the constraint map $\Gamma$), proves the global dimension estimates of the interpolation space (Lemma 3.2), and the factorization of the constraint map that shows divisibility by $T^rE^h$ with $r+dh\ge m$ forces membership in $\ker\Gamma$ (Lemma 3.10).
--
--   It builds on Parts 1–2; all statements are proved, without additional axioms.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Definitions.hex_31.hex_e0.Def_RSLDCap2

section
noncomputable section

open scoped BigOperators

namespace RSListDecoding

open MvPolynomial

abbrev LocalVariable (d : ℕ) := Option (Option (Fin d))

abbrev LocalPolynomial (R : Type*) [CommSemiring R] (d : ℕ) :=
  MvPolynomial (LocalVariable d) R

def localT (d : ℕ) : LocalVariable d := none

def localU (d : ℕ) : LocalVariable d := some none

def localE (d : ℕ) : LocalVariable d := some none

def localY {d : ℕ} (j : Fin d) : LocalVariable d := some (some j)

variable {R : Type*} [CommRing R]
variable {d : ℕ}

def translateToU (alpha y : R) :
    MvPolynomial (JetVariable d) R →ₐ[R] LocalPolynomial R d :=
  MvPolynomial.bind₁ fun v =>
    match v with
    | none => C alpha + X (localT d)
    | some j =>
        Fin.cases
          (C y + X (localT d) * X (localU d))
          (fun i => X (localY i)) j

def localJetTerm (j : Fin d) : LocalPolynomial R d :=
  C ((-1 : R) ^ ((j : ℕ) + 2)) *
    X (localT d) ^ (j : ℕ) * X (localY j)

def localJetSum : LocalPolynomial R d :=
  ∑ j : Fin d, localJetTerm (R := R) j

def rewriteUToE : LocalPolynomial R d →ₐ[R] LocalPolynomial R d :=
  MvPolynomial.bind₁ fun v =>
    match v with
    | none => X (localT d)
    | some none => X (localE d) + localJetSum (R := R) (d := d)
    | some (some j) => X (localY j)

def contactTranslate (alpha y : R) :
    MvPolynomial (JetVariable d) R →ₐ[R] LocalPolynomial R d :=
  (rewriteUToE (R := R) (d := d)).comp (translateToU alpha y)

def contactWeight (d : ℕ) : LocalVariable d → ℕ
  | none => 1
  | some none => d
  | some (some _) => 0

def contactOrder (d : ℕ) (e : LocalVariable d →₀ ℕ) : ℕ :=
  e.sum fun v exponent => contactWeight d v * exponent

def LowContactIndex (d m : ℕ) :=
  {e : LocalVariable d →₀ ℕ // contactOrder d e < m}

def lowContactCoefficients (m : ℕ) :
    LocalPolynomial R d →ₗ[R] (LowContactIndex d m → R) :=
  LinearMap.pi fun (e : LowContactIndex d m) => MvPolynomial.lcoeff R e.1

def SatisfiesLocalConstraints (m : ℕ) (alpha y : R)
    (Q : MvPolynomial (JetVariable d) R) : Prop :=
  lowContactCoefficients (R := R) (d := d) m (contactTranslate alpha y Q) = 0

def localFirstJetExponent (e : LocalVariable d →₀ ℕ) : ℕ :=
  e.sum fun v exponent =>
    match v with
    | some (some j) => if (j : ℕ) = 0 then exponent else 0
    | _ => 0

def localAnisotropicWeight (e : LocalVariable d →₀ ℕ) : ℕ :=
  e.sum fun v exponent =>
    match v with
    | some (some j) => (j : ℕ) * exponent
    | _ => 0

def VExponent (m W : ℕ) (e : LocalVariable d →₀ ℕ) : Prop :=
  e (localT d) < m ∧
    e (localU d) ≤ e (localT d) ∧
    localFirstJetExponent e ≤ m ∧
    localAnisotropicWeight e ≤ W + e (localT d)

def ContactEnvelopeExponent (m W : ℕ) (e : LocalVariable d →₀ ℕ) : Prop :=
  contactOrder d e < m ∧
    localFirstJetExponent e ≤ 2 * m - 1 ∧
    localAnisotropicWeight e ≤ W + m - 1

def localExponentSpan (predicate : (LocalVariable d →₀ ℕ) → Prop) :
    Submodule R (LocalPolynomial R d) :=
  MvPolynomial.restrictSupport R {e | predicate e}

def localVSpace (m W : ℕ) : Submodule R (LocalPolynomial R d) :=
  localExponentSpan (R := R) (VExponent (d := d) m W)

def contactEnvelopeSpace (m W : ℕ) : Submodule R (LocalPolynomial R d) :=
  localExponentSpan (R := R) (ContactEnvelopeExponent (d := d) m W)

end RSListDecoding
end
end

section
noncomputable section

open scoped BigOperators

namespace RSListDecoding

def localHigherIndex {d : ℕ} (i : Fin (d - 1)) : Fin d :=
  ⟨i.val + 1, by omega⟩

def localHigherExponent {d : ℕ}
    (e : LocalVariable d →₀ ℕ) : ScaledExponent d :=
  fun i ↦ e (localY (localHigherIndex i))

@[simp]
theorem scaledWeight_localHigherExponent {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    scaledWeight (localHigherExponent e) = localAnisotropicWeight e := by
  classical
  cases d with
  | zero =>
      simp [scaledWeight, localHigherExponent, localAnisotropicWeight,
        Finsupp.sum_fintype]
  | succ n =>
      rw [localAnisotropicWeight,
        Finsupp.sum_fintype _ _ (by
          intro v
          rcases v with (_ | (_ | j)) <;> simp),
        Fintype.sum_option, Fintype.sum_option]
      simp only [localHigherExponent, scaledWeight, localY, Nat.succ_sub_one]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_mul, zero_add]
      apply Finset.sum_congr rfl
      intro i _hi
      congr 2

theorem localFirstJetExponent_eq {d : ℕ} (hd : 0 < d)
    (e : LocalVariable d →₀ ℕ) :
    localFirstJetExponent e = e (localY ⟨0, hd⟩) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [localFirstJetExponent,
    Finsupp.sum_fintype _ _ (by
      intro v
      rcases v with (_ | (_ | j)) <;> simp),
    Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_succ]
  simp [localY]

theorem contactWeight_mul_exponent_le_contactOrder {d : ℕ}
    (e : LocalVariable d →₀ ℕ) (v : LocalVariable d) :
    contactWeight d v * e v ≤ contactOrder d e := by
  rw [contactOrder, Finsupp.sum]
  by_cases hv : e v = 0
  · simp [hv]
  · exact Finset.single_le_sum
      (f := fun a : LocalVariable d ↦ contactWeight d a * e a)
      (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv)

theorem localE_exponent_le_div {d m : ℕ} (hd : 0 < d)
    (e : LocalVariable d →₀ ℕ)
    (he : contactOrder d e < m) :
    e (localE d) ≤ m / d := by
  rw [Nat.le_div_iff_mul_le hd]
  rw [Nat.mul_comm]
  simpa [contactWeight, localE] using
    ((contactWeight_mul_exponent_le_contactOrder e (localE d)).trans he.le)

abbrev ContactEnvelopeCode (d m W : ℕ) :=
  Fin m × Fin (m / d + 1) × Fin (2 * m) × BoundedScaledExponent d (W + m)

def encodeContactEnvelope {d m W : ℕ} (hd : 0 < d)
    (e : {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e}) :
    ContactEnvelopeCode d m W :=
  (⟨e.1 (localT d), by
      simpa [contactWeight, localT] using
        ((contactWeight_mul_exponent_le_contactOrder e.1 (localT d)).trans_lt e.2.1)⟩,
   ⟨e.1 (localE d), Nat.lt_succ_of_le (localE_exponent_le_div hd e.1 e.2.1)⟩,
   ⟨localFirstJetExponent e.1, by
      have hm : 0 < m := Nat.zero_lt_of_lt e.2.1
      have := e.2.2.1
      omega⟩,
   ⟨localHigherExponent e.1, by
      rw [mem_scaledExponentFinset, scaledWeight_localHigherExponent]
      exact e.2.2.2.trans (by omega)⟩)

theorem encodeContactEnvelope_injective {d m W : ℕ} (hd : 0 < d) :
    Function.Injective (encodeContactEnvelope (m := m) (W := W) hd) := by
  intro e f hef
  apply Subtype.ext
  apply Finsupp.ext
  intro v
  rcases v with (_ | (_ | j))
  · exact congrArg (fun z : ContactEnvelopeCode d m W => z.1.val) hef
  · exact congrArg (fun z : ContactEnvelopeCode d m W => z.2.1.val) hef
  · have hfirst := congrArg
        (fun z : ContactEnvelopeCode d m W => z.2.2.1.val) hef
    have hhigher := congrArg
        (fun z : ContactEnvelopeCode d m W => z.2.2.2.1) hef
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [encodeContactEnvelope, localFirstJetExponent_eq,
        localY] using hfirst
    · exact congrFun hhigher i

theorem natCard_contactEnvelopeExponent_le {d m W : ℕ} (hd : 0 < d) :
    Nat.card
        {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e} ≤
      m * (m / d + 1) * (2 * m) * scaledExponentCount d (W + m) := by
  calc
    Nat.card
        {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e}
        ≤ Nat.card (ContactEnvelopeCode d m W) :=
      Nat.card_le_card_of_injective (encodeContactEnvelope hd)
        (encodeContactEnvelope_injective hd)
    _ = m * (m / d + 1) * (2 * m) * scaledExponentCount d (W + m) := by
      simp [ContactEnvelopeCode, scaledExponentCount, Nat.card_eq_fintype_card,
        mul_assoc]

theorem finrank_contactEnvelopeSpace_le
    {R : Type*} [Field R] {d m W : ℕ} (hd : 0 < d) :
    Module.finrank R (contactEnvelopeSpace (R := R) (d := d) m W) ≤
      m * (m / d + 1) * (2 * m) * scaledExponentCount d (W + m) := by
  let code :
      {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e} →
        ContactEnvelopeCode d m W := encodeContactEnvelope hd
  letI : Fintype
      {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e} :=
    Fintype.ofInjective code (by
      simpa [code] using encodeContactEnvelope_injective (m := m) (W := W) hd)
  let b : Module.Basis
      {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e}
      R (contactEnvelopeSpace (R := R) (d := d) m W) :=
    MvPolynomial.basisRestrictSupport R
      {e | ContactEnvelopeExponent (d := d) m W e}
  rw [Module.finrank_eq_card_basis b]
  simpa [Nat.card_eq_fintype_card] using
    (natCard_contactEnvelopeExponent_le (d := d) (m := m) (W := W) hd)

theorem finrank_contactEnvelopeSpace_le_four_mul_d_pow_eight
    {R : Type*} [Field R] {d W : ℕ} (hd : 0 < d) :
    Module.finrank R
        (contactEnvelopeSpace (R := R) (d := d) (d ^ 3) W) ≤
      4 * d ^ 8 * scaledExponentCount d (W + d ^ 3) := by
  refine (finrank_contactEnvelopeSpace_le
    (R := R) (d := d) (m := d ^ 3) (W := W) hd).trans ?_
  have hdiv : d ^ 3 / d = d ^ 2 := by
    calc
      d ^ 3 / d = d * d ^ 2 / d := by
        congr 1
        ring
      _ = d ^ 2 := Nat.mul_div_right _ hd
  rw [hdiv]
  apply Nat.mul_le_mul_right
  have hpowers : d ^ 6 ≤ d ^ 8 :=
    Nat.pow_le_pow_right hd (by omega)
  calc
    d ^ 3 * (d ^ 2 + 1) * (2 * d ^ 3) =
        2 * d ^ 8 + 2 * d ^ 6 := by ring
    _ ≤ 2 * d ^ 8 + 2 * d ^ 8 :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 hpowers) _
    _ = 4 * d ^ 8 := by ring

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

def jetZeroIndex (d : ℕ) : Fin (d + 1) := ⟨0, by omega⟩

def jetOneIndex (d : ℕ) (hd : 1 ≤ d) : Fin (d + 1) := ⟨1, by omega⟩

def higherJetIndexEmbedding (d : ℕ) : Fin (d - 1) ↪ Fin (d + 1) where
  toFun i := ⟨i.val + 2, by omega⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    simpa using congrArg Fin.val hij

@[simp]
theorem higherJetIndexEmbedding_val (d : ℕ) (i : Fin (d - 1)) :
    ((higherJetIndexEmbedding d i : Fin (d + 1)) : ℕ) = i.val + 2 := rfl

def rectangleJetExponent {d : ℕ} (hd : 1 ≤ d)
    (c : HigherJetExponent d) (b₀ b₁ : ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.single (jetZeroIndex d) b₀ +
    Finsupp.single (jetOneIndex d hd) b₁ +
    c.embDomain (higherJetIndexEmbedding d)

def globalRectangleExponent {d : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) : JetVariable d →₀ ℕ :=
  (rectangleJetExponent hd c b₀ b₁).optionElim (r + (K - 1) * s)

@[simp]
private theorem higherJetExponent_at_zero {d : ℕ}
    (c : HigherJetExponent d) :
    c.embDomain (higherJetIndexEmbedding d) (jetZeroIndex d) = 0 := by
  apply Finsupp.embDomain_notin_range
  rintro ⟨i, hi⟩
  have hval := congrArg Fin.val hi
  simp [higherJetIndexEmbedding_val, jetZeroIndex] at hval

@[simp]
private theorem higherJetExponent_at_one {d : ℕ} (hd : 1 ≤ d)
    (c : HigherJetExponent d) :
    c.embDomain (higherJetIndexEmbedding d) (jetOneIndex d hd) = 0 := by
  apply Finsupp.embDomain_notin_range
  rintro ⟨i, hi⟩
  have hval := congrArg Fin.val hi
  simp [higherJetIndexEmbedding_val, jetOneIndex] at hval

@[simp]
private theorem higherJetExponent_at_higher {d : ℕ}
    (c : HigherJetExponent d) (i : Fin (d - 1)) :
    c.embDomain (higherJetIndexEmbedding d) (higherJetIndexEmbedding d i) = c i :=
  Finsupp.embDomain_apply_self _ _ _

@[simp]
theorem globalRectangleExponent_x {d : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    globalRectangleExponent hd K c r s b₀ b₁ none = r + (K - 1) * s := by
  simp [globalRectangleExponent]

@[simp]
theorem globalRectangleExponent_y0 {d : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    globalRectangleExponent hd K c r s b₀ b₁ (some (jetZeroIndex d)) = b₀ := by
  have hne : jetZeroIndex d ≠ jetOneIndex d hd := by
    intro h
    have hval := congrArg Fin.val h
    simp [jetZeroIndex, jetOneIndex] at hval
  simp [globalRectangleExponent, rectangleJetExponent,
    higherJetExponent_at_zero, hne]

@[simp]
theorem globalRectangleExponent_y1 {d : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    globalRectangleExponent hd K c r s b₀ b₁ (some (jetOneIndex d hd)) = b₁ := by
  have hne : jetOneIndex d hd ≠ jetZeroIndex d := by
    intro h
    have hval := congrArg Fin.val h
    simp [jetZeroIndex, jetOneIndex] at hval
  simp [globalRectangleExponent, rectangleJetExponent,
    higherJetExponent_at_one, hne]

@[simp]
theorem globalRectangleExponent_higher {d : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) (i : Fin (d - 1)) :
    globalRectangleExponent hd K c r s b₀ b₁
      (some (higherJetIndexEmbedding d i)) = c i := by
  have hne0 : higherJetIndexEmbedding d i ≠ jetZeroIndex d := by
    intro h
    have hval := congrArg Fin.val h
    simp [higherJetIndexEmbedding_val, jetZeroIndex] at hval
  have hne1 : higherJetIndexEmbedding d i ≠ jetOneIndex d hd := by
    intro h
    have hval := congrArg Fin.val h
    simp [higherJetIndexEmbedding_val, jetOneIndex] at hval
  simp [globalRectangleExponent, rectangleJetExponent,
    hne0, hne1]

private theorem degree_embDomain_nat {α β : Type*} [Fintype α]
    (f : α ↪ β) (c : α →₀ ℕ) :
    Finsupp.degree (c.embDomain f) = Finsupp.degree c := by
  simp [Finsupp.degree_apply, Finsupp.support_embDomain]

private theorem weight_embDomain_nat {α β : Type*} (w : β → ℕ)
    (f : α ↪ β) (c : α →₀ ℕ) :
    Finsupp.weight w (c.embDomain f) =
      Finsupp.weight (fun i => w (f i)) c := by
  simp [Finsupp.weight_apply, Finsupp.sum_embDomain]

@[simp]
theorem totalJetDegree_globalRectangleExponent {d : ℕ} (hd : 1 ≤ d)
    (K : ℕ) (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    totalJetDegree (globalRectangleExponent hd K c r s b₀ b₁) =
      b₀ + b₁ + higherJetDegree c := by
  simp [globalRectangleExponent, rectangleJetExponent, totalJetDegree,
    higherJetDegree, degree_embDomain_nat, add_assoc]

@[simp]
theorem firstJetExponent_globalRectangleExponent {d : ℕ} (hd : 1 ≤ d)
    (K : ℕ) (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    firstJetExponent (globalRectangleExponent hd K c r s b₀ b₁) = b₁ := by
  rw [firstJetExponent, globalRectangleExponent, Finsupp.some_optionElim]
  rw [rectangleJetExponent, map_add, map_add, Finsupp.weight_single,
    Finsupp.weight_single, weight_embDomain_nat]
  simp [jetZeroIndex, jetOneIndex, higherJetIndexEmbedding_val,
    Finsupp.weight_apply]

@[simp]
theorem fullHigherJetWeight_globalRectangleExponent {d : ℕ} (hd : 1 ≤ d)
    (K : ℕ) (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    fullHigherJetWeight (globalRectangleExponent hd K c r s b₀ b₁) =
      higherJetWeight c := by
  rw [fullHigherJetWeight, globalRectangleExponent, Finsupp.some_optionElim]
  rw [rectangleJetExponent, map_add, map_add, Finsupp.weight_single,
    Finsupp.weight_single, weight_embDomain_nat]
  simp [higherJetWeight, jetZeroIndex, jetOneIndex, higherJetIndexEmbedding_val]

@[simp]
theorem fullHigherJetDegree_globalRectangleExponent {d : ℕ} (hd : 1 ≤ d)
    (K : ℕ) (c : HigherJetExponent d) (r s b₀ b₁ : ℕ) :
    fullHigherJetDegree (globalRectangleExponent hd K c r s b₀ b₁) =
      higherJetDegree c := by
  rw [fullHigherJetDegree, globalRectangleExponent, Finsupp.some_optionElim]
  rw [rectangleJetExponent, map_add, map_add, Finsupp.weight_single,
    Finsupp.weight_single, weight_embDomain_nat]
  simp [higherJetDegree, Finsupp.degree_apply, jetZeroIndex, jetOneIndex,
    higherJetIndexEmbedding_val, Finsupp.weight_apply]
  rfl

theorem globalRectangleExponent_eligible {d m A K B W C H : ℕ}
    (hd : 1 ≤ d) (hH : H ≤ m) (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ m * A)
    (c : ↥(goodHigherExponents d W C))
    (r : Fin (K - 1)) (s b₀ b₁ : Fin H) :
    GlobalEligibleExponent d m A K B W C
      (globalRectangleExponent hd K c.1 r s b₀ b₁) := by
  have hc := (mem_goodHigherExponents.mp c.2)
  have hcWeight : higherJetWeight c.1 ≤ W := hc.1
  have hcDegree : higherJetDegree c.1 ≤ C := hc.2
  have htotal_lt :
      b₀.val + b₁.val + higherJetDegree c.1 < C + 2 * H := by
    omega
  have hblock_lt :
      s.val + b₀.val + b₁.val + higherJetDegree c.1 < C + 3 * H := by
    omega
  have hweighted_lt :
      r.val + (K - 1) *
          (s.val + b₀.val + b₁.val + higherJetDegree c.1) <
        (K - 1) * (C + 3 * H) := by
    calc
      r.val + (K - 1) *
          (s.val + b₀.val + b₁.val + higherJetDegree c.1) <
          (K - 1) + (K - 1) *
            (s.val + b₀.val + b₁.val + higherJetDegree c.1) :=
        Nat.add_lt_add_right r.isLt _
      _ = (K - 1) *
          (s.val + b₀.val + b₁.val + higherJetDegree c.1 + 1) := by ring
      _ ≤ (K - 1) * (C + 3 * H) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hblock_lt)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
    omega
  · simpa using (Nat.le_trans (Nat.le_of_lt htotal_lt) hdegree)
  · simp only [globalRectangleExponent_x,
      totalJetDegree_globalRectangleExponent]
    calc
      r.val + (K - 1) * s.val +
          (K - 1) *
            (b₀.val + b₁.val + higherJetDegree c.1) =
          r.val + (K - 1) *
            (s.val + b₀.val + b₁.val + higherJetDegree c.1) := by ring
      _ < (K - 1) * (C + 3 * H) := hweighted_lt
      _ ≤ m * A := hweighted
  · simpa using hcWeight
  · simpa using hcDegree

abbrev GlobalRectangleIndex (d W C K H : ℕ) :=
  ↥(goodHigherExponents d W C) ×
    Fin (K - 1) × Fin H × Fin H × Fin H

def globalRectangleEmbedding {d m A K B W C H : ℕ}
    (hd : 1 ≤ d) (hH : H ≤ m) (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ m * A) :
    GlobalRectangleIndex d W C K H →
      ↥(globalEligibleExponents d m A K B W C)
  | ⟨c, r, s, b₀, b₁⟩ =>
      ⟨globalRectangleExponent hd K c.1 r s b₀ b₁,
        mem_globalEligibleExponents.mpr
          (globalRectangleExponent_eligible hd hH hdegree hweighted c r s b₀ b₁)⟩

theorem globalRectangleEmbedding_injective {d m A K B W C H : ℕ}
    (hd : 1 ≤ d) (hH : H ≤ m) (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ m * A) :
    Function.Injective
      (globalRectangleEmbedding (W := W) hd hH hdegree hweighted) := by
  rintro ⟨c, r, s, b₀, b₁⟩ ⟨c', r', s', b₀', b₁'⟩ heq
  have hexp :
      globalRectangleExponent hd K c.1 r s b₀ b₁ =
        globalRectangleExponent hd K c'.1 r' s' b₀' b₁' :=
    congrArg Subtype.val heq
  have hb₀ : b₀ = b₀' := by
    apply Fin.ext
    simpa using DFunLike.congr_fun hexp (some (jetZeroIndex d))
  have hb₁ : b₁ = b₁' := by
    apply Fin.ext
    simpa using DFunLike.congr_fun hexp (some (jetOneIndex d hd))
  have hc : c = c' := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    simpa using DFunLike.congr_fun hexp
      (some (higherJetIndexEmbedding d i))
  have hx : r.val + (K - 1) * s.val =
      r'.val + (K - 1) * s'.val := by
    simpa using DFunLike.congr_fun hexp none
  have hr : r = r' := by
    apply Fin.ext
    have hmod := congrArg (fun z : ℕ => z % (K - 1)) hx
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
      Nat.mod_eq_of_lt r'.isLt] using hmod
  have hs : s = s' := by
    apply Fin.ext
    have hk : 0 < K - 1 := Nat.zero_lt_of_lt r.isLt
    apply Nat.mul_left_cancel hk
    apply Nat.add_left_cancel (n := r.val)
    simpa [hr] using hx
  subst c'
  subst r'
  subst s'
  subst b₀'
  subst b₁'
  rfl

theorem card_globalRectangleIndex (d W C K H : ℕ) :
    Fintype.card (GlobalRectangleIndex d W C K H) =
      (goodHigherExponents d W C).card * (K - 1) * H ^ 3 := by
  simp [GlobalRectangleIndex, pow_succ, mul_assoc]

theorem card_globalEligibleExponents_lowerBound {d m A K B W C H : ℕ}
    (hd : 1 ≤ d) (hH : H ≤ m) (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ m * A) :
    (goodHigherExponents d W C).card * (K - 1) * H ^ 3 ≤
      (globalEligibleExponents d m A K B W C).card := by
  rw [← card_globalRectangleIndex d W C K H, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective
    (globalRectangleEmbedding (W := W) hd hH hdegree hweighted)
    (globalRectangleEmbedding_injective (W := W) hd hH hdegree hweighted)

theorem finrank_interpolationSpace_eq_card {q d m A K B W C : ℕ}
    [Fact (1 < q)] :
    Module.finrank (ZMod q) (interpolationSpace q d m A K B W C) =
      (globalEligibleExponents d m A K B W C).card := by
  let b : Module.Basis
      (↑(globalEligibleExponents d m A K B W C) :
        Set (JetVariable d →₀ ℕ))
      (ZMod q) (interpolationSpace q d m A K B W C) :=
    interpolationSpaceBasis q d m A K B W C
  rw [Module.finrank_eq_card_basis b]
  exact Fintype.card_coe _

theorem finrank_interpolationSpace_lowerBound {q d m A K B W C H : ℕ}
    [Fact (1 < q)] (hd : 1 ≤ d) (hH : H ≤ m)
    (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ m * A) :
    (goodHigherExponents d W C).card * (K - 1) * H ^ 3 ≤
      Module.finrank (ZMod q) (interpolationSpace q d m A K B W C) := by
  rw [finrank_interpolationSpace_eq_card]
  exact card_globalEligibleExponents_lowerBound hd hH hdegree hweighted

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

theorem goodScaledExponentCount_pos (d W C : ℕ) :
    0 < goodScaledExponentCount d W C := by
  rw [goodScaledExponentCount, Finset.card_pos]
  refine ⟨fun _ ↦ 0, ?_⟩
  simp [mem_goodScaledExponentFinset, scaledWeight, scaledOrdinaryDegree]

theorem card_goodHigherExponents_pos (d W C : ℕ) :
    0 < (goodHigherExponents d W C).card := by
  rw [← goodScaledExponentCount_eq_card_goodHigherExponents]
  exact goodScaledExponentCount_pos d W C

theorem total_contactEnvelope_finrank_lt_interpolationSpace
    {q d A K B W C H R n : ℕ} [hq : Fact (Nat.Prime q)]
    (hd : 0 < d)
    (hH : H ≤ d ^ 3) (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ d ^ 3 * A)
    (hshell : scaledExponentCount d (W + d ^ 3) ≤
      R * goodScaledExponentCount d W C)
    (harithmetic : n * (4 * d ^ 8 * R) < (K - 1) * H ^ 3) :
    n * Module.finrank (ZMod q)
          (contactEnvelopeSpace (R := ZMod q) (d := d) (d ^ 3) W) <
      Module.finrank (ZMod q)
          (interpolationSpace q d (d ^ 3) A K B W C) := by
  letI : Fact (1 < q) := ⟨hq.out.one_lt⟩
  have hlocal :=
    finrank_contactEnvelopeSpace_le_four_mul_d_pow_eight
      (R := ZMod q) (W := W) hd
  have hglobal := finrank_interpolationSpace_lowerBound
    (q := q) (m := d ^ 3) (A := A) (K := K) (B := B)
    (W := W) (C := C) (H := H) hd hH hdegree hweighted
  have hG : 0 < goodScaledExponentCount d W C :=
    goodScaledExponentCount_pos d W C
  calc
    n * Module.finrank (ZMod q)
          (contactEnvelopeSpace (R := ZMod q) (d := d) (d ^ 3) W)
        ≤ n * (4 * d ^ 8 * scaledExponentCount d (W + d ^ 3)) :=
      Nat.mul_le_mul_left n hlocal
    _ ≤ n * (4 * d ^ 8 * (R * goodScaledExponentCount d W C)) := by
      gcongr
    _ = (n * (4 * d ^ 8 * R)) * goodScaledExponentCount d W C := by ring
    _ < ((K - 1) * H ^ 3) * goodScaledExponentCount d W C :=
      Nat.mul_lt_mul_of_pos_right harithmetic hG
    _ = (goodHigherExponents d W C).card * (K - 1) * H ^ 3 := by
      rw [← goodScaledExponentCount_eq_card_goodHigherExponents]
      ring
    _ ≤ Module.finrank (ZMod q)
          (interpolationSpace q d (d ^ 3) A K B W C) := hglobal

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

variable {R : Type*} [CommRing R]
variable {d : ℕ}

def filterMonomials (predicate : (LocalVariable d →₀ ℕ) → Prop)
    [DecidablePred predicate] :
    LocalPolynomial R d →ₗ[R] LocalPolynomial R d where
  toFun F := AddMonoidAlgebra.ofCoeff
    (Finsupp.filter predicate (AddMonoidAlgebra.coeff F))
  map_add' F G := by
    apply AddMonoidAlgebra.coeff_injective
    exact Finsupp.filter_add
  map_smul' a F := by
    apply AddMonoidAlgebra.coeff_injective
    exact Finsupp.filter_smul

@[simp]
theorem coeff_filterMonomials
    (predicate : (LocalVariable d →₀ ℕ) → Prop)
    [DecidablePred predicate] (F : LocalPolynomial R d)
    (e : LocalVariable d →₀ ℕ) :
    MvPolynomial.coeff e (filterMonomials (R := R) predicate F) =
      if predicate e then MvPolynomial.coeff e F else 0 := by
  change Finsupp.filter predicate (AddMonoidAlgebra.coeff F) e = _
  exact Finsupp.filter_apply _ _ _

def truncateLocalT (m : ℕ) :
    LocalPolynomial R d →ₗ[R] LocalPolynomial R d :=
  filterMonomials (R := R) fun e ↦ e (localT d) < m

def projectLowContact (m : ℕ) :
    LocalPolynomial R d →ₗ[R] LocalPolynomial R d :=
  filterMonomials (R := R) fun e ↦ contactOrder d e < m

def localConstraintMap (m : ℕ) :
    LocalPolynomial R d →ₗ[R] LocalPolynomial R d :=
  (projectLowContact (R := R) (d := d) m).comp
    (rewriteUToE (R := R) (d := d)).toLinearMap

def translatedTruncation (m : ℕ) (alpha y : R) :
    MvPolynomial (JetVariable d) R →ₗ[R] LocalPolynomial R d :=
  (truncateLocalT (R := R) (d := d) m).comp
    (translateToU alpha y).toLinearMap

def receivedConstraintMap (m : ℕ) (alpha y : R) :
    MvPolynomial (JetVariable d) R →ₗ[R] LocalPolynomial R d :=
  (projectLowContact (R := R) (d := d) m).comp
    (contactTranslate alpha y).toLinearMap

end RSListDecoding
end
end

section
noncomputable section

open scoped BigOperators Pointwise

namespace RSListDecoding

open MvPolynomial

section SupportWeights

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
variable {σ τ : Type*}

omit [PartialOrder M] [IsOrderedAddMonoid M] in
private theorem support_weight_C_eq_zero (w : τ → M) (a : R)
    {e : τ →₀ ℕ} (he : e ∈ (C a : MvPolynomial τ R).support) :
    Finsupp.weight w e = 0 := by
  classical
  have he' : e ∈ ({0} : Finset (τ →₀ ℕ)) :=
    MvPolynomial.support_monomial_subset he
  have : e = 0 := Finset.mem_singleton.mp he'
  subst e
  exact map_zero (Finsupp.weight w)

omit [PartialOrder M] [IsOrderedAddMonoid M] in
private theorem support_weight_X_eq (w : τ → M) (i : τ)
    {e : τ →₀ ℕ} (he : e ∈ (X i : MvPolynomial τ R).support) :
    Finsupp.weight w e = w i := by
  classical
  have he' : e ∈ ({Finsupp.single i 1} : Finset (τ →₀ ℕ)) :=
    MvPolynomial.support_monomial_subset he
  have : e = Finsupp.single i 1 := Finset.mem_singleton.mp he'
  subst e
  rw [Finsupp.weight_single]
  exact one_nsmul (w i)

omit [IsOrderedAddMonoid M] in
private theorem support_weight_add_le (w : τ → M)
    {P Q : MvPolynomial τ R} {a : M}
    (hP : ∀ e ∈ P.support, Finsupp.weight w e ≤ a)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight w e ≤ a)
    {e : τ →₀ ℕ} (he : e ∈ (P + Q).support) :
    Finsupp.weight w e ≤ a := by
  classical
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with heP | heQ
  · exact hP e heP
  · exact hQ e heQ

omit [IsOrderedAddMonoid M] in
private theorem support_weight_sum_le (w : τ → M)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → MvPolynomial τ R) {a : M}
    (hP : ∀ i ∈ s, ∀ e ∈ (P i).support, Finsupp.weight w e ≤ a)
    {e : τ →₀ ℕ} (he : e ∈ (s.sum P).support) :
    Finsupp.weight w e ≤ a := by
  classical
  have he' := MvPolynomial.support_sum he
  rcases Finset.mem_biUnion.mp he' with ⟨i, hi, hei⟩
  exact hP i hi e hei

private theorem support_weight_mul_le (w : τ → M)
    {P Q : MvPolynomial τ R} {a b : M}
    (hP : ∀ e ∈ P.support, Finsupp.weight w e ≤ a)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight w e ≤ b)
    {e : τ →₀ ℕ} (he : e ∈ (P * Q).support) :
    Finsupp.weight w e ≤ a + b := by
  classical
  have he' : e ∈ P.support + Q.support := MvPolynomial.support_mul P Q he
  rcases Finset.mem_add.mp he' with ⟨eP, heP, eQ, heQ, rfl⟩
  simpa using add_le_add (hP eP heP) (hQ eQ heQ)

private theorem support_weight_pow_le (w : τ → M)
    {P : MvPolynomial τ R} {a : M}
    (hP : ∀ e ∈ P.support, Finsupp.weight w e ≤ a) (n : ℕ)
    {e : τ →₀ ℕ} (he : e ∈ (P ^ n).support) :
    Finsupp.weight w e ≤ n • a := by
  induction n generalizing e with
  | zero =>
      simpa using le_of_eq (support_weight_C_eq_zero w (1 : R) he)
  | succ n ih =>
      rw [pow_succ] at he
      simpa [succ_nsmul] using support_weight_mul_le w
        (fun e he => ih he) hP he

private theorem support_weight_prod_le (w : τ → M)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → MvPolynomial τ R) (a : ι → M)
    (hP : ∀ i ∈ s, ∀ e ∈ (P i).support, Finsupp.weight w e ≤ a i)
    {e : τ →₀ ℕ} (he : e ∈ (s.prod P).support) :
    Finsupp.weight w e ≤ s.sum a := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
      simpa using le_of_eq (support_weight_C_eq_zero w (1 : R) he)
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at he
      rw [Finset.sum_insert hi]
      exact support_weight_mul_le w
        (hP i (Finset.mem_insert_self i s))
        (fun e he => ih
          (fun j hj => hP j (Finset.mem_insert_of_mem hj)) he) he

private theorem support_weight_bind₁_le (wSource : σ → M) (wTarget : τ → M)
    (f : σ → MvPolynomial τ R)
    (hf : ∀ i, ∀ e ∈ (f i).support,
      Finsupp.weight wTarget e ≤ wSource i)
    {P : MvPolynomial σ R} {a : M}
    (hP : ∀ u ∈ P.support, Finsupp.weight wSource u ≤ a)
    {e : τ →₀ ℕ} (he : e ∈ (MvPolynomial.bind₁ f P).support) :
    Finsupp.weight wTarget e ≤ a := by
  classical
  rw [MvPolynomial.as_sum P, map_sum] at he
  have he' := MvPolynomial.support_sum he
  rcases Finset.mem_biUnion.mp he' with ⟨u, hu, heu⟩
  rw [MvPolynomial.bind₁_monomial] at heu
  have hprod : ∀ v ∈ (u.support.prod fun i => f i ^ u i).support,
      Finsupp.weight wTarget v ≤ Finsupp.weight wSource u := by
    intro v hv
    simpa only [Finsupp.weight_apply, Finsupp.sum] using
      (support_weight_prod_le wTarget u.support
        (fun i => f i ^ u i) (fun i => u i • wSource i)
        (fun i hi v hv => support_weight_pow_le wTarget (hf i) (u i) hv) hv)
  have hmul := support_weight_mul_le wTarget
    (a := (0 : M)) (b := Finsupp.weight wSource u)
    (fun v hv => le_of_eq (support_weight_C_eq_zero wTarget _ hv))
    hprod heu
  have hmono : Finsupp.weight wTarget e ≤ Finsupp.weight wSource u := by
    simpa using hmul
  exact hmono.trans (hP u hu)

end SupportWeights

private def uMinusTWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => 1
  | some (some _) => 0

private def visibleFirstWeight (d : ℕ) : LocalVariable d → ℕ
  | some (some j) => if (j : ℕ) = 0 then 1 else 0
  | _ => 0

private def visibleAnisotropicWeight (d : ℕ) : LocalVariable d → ℕ
  | some (some j) => (j : ℕ)
  | _ => 0

private def firstPlusUWeight (d : ℕ) : LocalVariable d → ℕ
  | some none => 1
  | some (some j) => if (j : ℕ) = 0 then 1 else 0
  | none => 0

private def anisotropicMinusContactWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => -(d : ℤ)
  | some (some j) => (j : ℤ)

private def anisotropicMinusTWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => 0
  | some (some j) => (j : ℤ)

private def negContactWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | some none => -(d : ℤ)
  | some (some _) => 0

private def negTWeight (d : ℕ) : LocalVariable d → ℤ
  | none => -1
  | _ => 0

private def globalFirstWeight (d : ℕ) : JetVariable d → ℕ
  | none => 0
  | some j => if (j : ℕ) = 1 then 1 else 0

private def globalHigherWeight (d : ℕ) : JetVariable d → ℕ
  | none => 0
  | some j => (j : ℕ) - 1

private theorem weight_uMinusTWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (uMinusTWeight d) e =
      (e (localU d) : ℤ) - e (localT d) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option, Fintype.sum_option]
  simp [uMinusTWeight, localU, localT]
  ring

private theorem weight_visibleFirstWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (visibleFirstWeight d) e = localFirstJetExponent e := by
  classical
  rw [Finsupp.weight_apply, localFirstJetExponent,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  apply Finset.sum_congr rfl
  intro v hv
  rcases v with (_ | (_ | j))
  · simp [visibleFirstWeight]
  · simp [visibleFirstWeight]
  · simp [visibleFirstWeight]

private theorem weight_visibleAnisotropicWeight {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (visibleAnisotropicWeight d) e =
      localAnisotropicWeight e := by
  classical
  rw [Finsupp.weight_apply, localAnisotropicWeight,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  apply Finset.sum_congr rfl
  intro v hv
  rcases v with (_ | (_ | j))
  · simp [visibleAnisotropicWeight]
  · simp [visibleAnisotropicWeight]
  · simp [visibleAnisotropicWeight, Nat.mul_comm]

private theorem weight_firstPlusUWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (firstPlusUWeight d) e =
      localFirstJetExponent e + e (localU d) := by
  classical
  rw [Finsupp.weight_apply, localFirstJetExponent,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  simp_rw [Fintype.sum_option]
  simp only [firstPlusUWeight, localU, nsmul_eq_mul, mul_one, mul_zero,
    Nat.cast_id, zero_add]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : (j : ℕ) = 0 <;> simp [h]

private theorem weight_anisotropicMinusContactWeight {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (anisotropicMinusContactWeight d) e =
      (localAnisotropicWeight e : ℤ) - contactOrder d e := by
  classical
  rw [Finsupp.weight_apply, localAnisotropicWeight, contactOrder,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp),
    Finsupp.sum_fintype _ _ (by simp)]
  simp_rw [Fintype.sum_option]
  simp [anisotropicMinusContactWeight, contactWeight, sub_eq_add_neg,
    Nat.cast_sum, Nat.cast_mul, mul_comm]
  ring

private theorem weight_anisotropicMinusTWeight {d : ℕ}
    (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (anisotropicMinusTWeight d) e =
      (localAnisotropicWeight e : ℤ) - e (localT d) := by
  classical
  rw [Finsupp.weight_apply, localAnisotropicWeight,
    Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by
      intro i
      rcases i with (_ | (_ | j)) <;> simp)]
  simp_rw [Fintype.sum_option]
  simp [anisotropicMinusTWeight, localT, sub_eq_add_neg, Nat.cast_sum,
    mul_comm]
  ring

private theorem weight_negContactWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (negContactWeight d) e = -(contactOrder d e : ℤ) := by
  classical
  rw [Finsupp.weight_apply, contactOrder,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  simp_rw [Fintype.sum_option]
  simp [negContactWeight, contactWeight, Nat.cast_mul, mul_comm]
  ring

private theorem weight_negTWeight {d : ℕ} (e : LocalVariable d →₀ ℕ) :
    Finsupp.weight (negTWeight d) e = -(e (localT d) : ℤ) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option, Fintype.sum_option]
  simp [negTWeight, localT]

private theorem weight_globalFirstWeight {d : ℕ} (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (globalFirstWeight d) u = firstJetExponent u := by
  classical
  rw [Finsupp.weight_apply, firstJetExponent, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option]
  simp only [globalFirstWeight, nsmul_eq_mul, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : (j : ℕ) = 1 <;> simp [h]

private theorem weight_globalHigherWeight {d : ℕ} (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (globalHigherWeight d) u = fullHigherJetWeight u := by
  classical
  rw [Finsupp.weight_apply, fullHigherJetWeight, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option]
  simp [globalHigherWeight, Nat.mul_comm]

private def translateGenerator {R : Type*} [CommRing R] {d : ℕ}
    (alpha y : R) : JetVariable d → LocalPolynomial R d
  | none => C alpha + X (localT d)
  | some j => Fin.cases
      (C y + X (localT d) * X (localU d))
      (fun i => X (localY i)) j

private theorem translateVariable_uMinusT_nonpos
    {R : Type*} [CommRing R] {d : ℕ} (alpha y : R)
    (v : JetVariable d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (translateGenerator alpha y v).support) :
    Finsupp.weight (uMinusTWeight d) e ≤ 0 := by
  cases v with
  | none =>
    exact support_weight_add_le (uMinusTWeight d)
      (fun z hz => (support_weight_C_eq_zero _ _ hz).le)
      (fun z hz => by
        rw [support_weight_X_eq _ (localT d) hz]
        simp [uMinusTWeight, localT]) he
  | some j =>
    cases j using Fin.cases with
    | zero =>
      exact support_weight_add_le (uMinusTWeight d)
        (fun z hz => (support_weight_C_eq_zero _ _ hz).le)
        (fun z hz => by
          have hmul := support_weight_mul_le (uMinusTWeight d)
            (a := (-1 : ℤ)) (b := (1 : ℤ))
            (fun z hz => (support_weight_X_eq _ (localT d) hz).le)
            (fun z hz => (support_weight_X_eq _ (localU d) hz).le) hz
          simpa [uMinusTWeight, localT, localU] using hmul) he
    | succ i =>
      rw [support_weight_X_eq _ (localY i) he]
      simp [uMinusTWeight, localY]

private theorem translateVariable_first_le
    {R : Type*} [CommRing R] {d : ℕ} (alpha y : R)
    (v : JetVariable d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (translateGenerator alpha y v).support) :
    Finsupp.weight (visibleFirstWeight d) e ≤ globalFirstWeight d v := by
  cases v with
  | none =>
    exact support_weight_add_le (visibleFirstWeight d)
      (fun z hz => by simpa [globalFirstWeight] using
        (support_weight_C_eq_zero (visibleFirstWeight d) _ hz).le)
      (fun z hz => by
        rw [support_weight_X_eq _ (localT d) hz]
        simp [visibleFirstWeight, globalFirstWeight, localT]) he
  | some j =>
    cases j using Fin.cases with
    | zero =>
      exact support_weight_add_le (visibleFirstWeight d)
        (fun z hz => by simpa [globalFirstWeight] using
          (support_weight_C_eq_zero (visibleFirstWeight d) _ hz).le)
        (fun z hz => by
          have hmul := support_weight_mul_le (visibleFirstWeight d)
            (a := 0) (b := 0)
            (fun z hz => (support_weight_X_eq _ (localT d) hz).le)
            (fun z hz => (support_weight_X_eq _ (localU d) hz).le) hz
          simpa [visibleFirstWeight, globalFirstWeight, localT, localU] using hmul) he
    | succ i =>
      rw [support_weight_X_eq _ (localY i) he]
      simp [visibleFirstWeight, globalFirstWeight, localY]

private theorem translateVariable_higher_le
    {R : Type*} [CommRing R] {d : ℕ} (alpha y : R)
    (v : JetVariable d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (translateGenerator alpha y v).support) :
    Finsupp.weight (visibleAnisotropicWeight d) e ≤ globalHigherWeight d v := by
  cases v with
  | none =>
    exact support_weight_add_le (visibleAnisotropicWeight d)
      (fun z hz => by simpa [globalHigherWeight] using
        (support_weight_C_eq_zero (visibleAnisotropicWeight d) _ hz).le)
      (fun z hz => by
        rw [support_weight_X_eq _ (localT d) hz]
        simp [visibleAnisotropicWeight, globalHigherWeight, localT]) he
  | some j =>
    cases j using Fin.cases with
    | zero =>
      exact support_weight_add_le (visibleAnisotropicWeight d)
        (fun z hz => by simpa [globalHigherWeight] using
          (support_weight_C_eq_zero (visibleAnisotropicWeight d) _ hz).le)
        (fun z hz => by
          have hmul := support_weight_mul_le (visibleAnisotropicWeight d)
            (a := 0) (b := 0)
            (fun z hz => (support_weight_X_eq _ (localT d) hz).le)
            (fun z hz => (support_weight_X_eq _ (localU d) hz).le) hz
          simpa [visibleAnisotropicWeight, globalHigherWeight, localT, localU] using hmul) he
    | succ i =>
      rw [support_weight_X_eq _ (localY i) he]
      simp [visibleAnisotropicWeight, globalHigherWeight, localY]

private theorem mem_support_filterMonomials
    {R : Type*} [CommRing R] {d : ℕ}
    (predicate : (LocalVariable d →₀ ℕ) → Prop) [DecidablePred predicate]
    (F : LocalPolynomial R d) {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (filterMonomials (R := R) predicate F).support) :
    predicate e ∧ e ∈ F.support := by
  have hc := he
  rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hc
  by_cases h : predicate e
  · simp only [h, if_true] at hc
    exact ⟨h, MvPolynomial.mem_support_iff.mpr hc⟩
  · simp only [h, if_false, ne_eq, not_true_eq_false] at hc

theorem translatedTruncation_mem_localVSpace
    {q d m A K B W C : ℕ} {Q : DifferentialPolynomial q d}
    (hQ : Q ∈ interpolationSpace q d m A K B W C)
    (alpha y : ZMod q) :
    translatedTruncation (d := d) m alpha y Q ∈
      localVSpace (R := ZMod q) (d := d) m W := by
  classical
  rw [localVSpace, localExponentSpan, MvPolynomial.mem_restrictSupport_iff]
  intro e he
  have heFilter := mem_support_filterMonomials
    (R := ZMod q) (d := d) (fun z => z (localT d) < m)
    (translateToU alpha y Q) he
  rcases heFilter with ⟨hT, heTranslate⟩
  change e ∈ (MvPolynomial.bind₁ (translateGenerator alpha y) Q).support at heTranslate
  have hBalance : Finsupp.weight (uMinusTWeight d) e ≤ 0 :=
    support_weight_bind₁_le (fun _ : JetVariable d => (0 : ℤ))
      (uMinusTWeight d) (translateGenerator alpha y)
      (translateVariable_uMinusT_nonpos alpha y)
      (fun u hu => by
        rw [Finsupp.weight_apply]
        simp [Finsupp.sum]) heTranslate
  have hFirst : Finsupp.weight (visibleFirstWeight d) e ≤ m :=
    support_weight_bind₁_le (globalFirstWeight d) (visibleFirstWeight d)
      (translateGenerator alpha y) (translateVariable_first_le alpha y)
      (fun u hu => by
        rw [weight_globalFirstWeight]
        exact (mem_interpolationSpace_iff.mp hQ u hu).1) heTranslate
  have hHigher : Finsupp.weight (visibleAnisotropicWeight d) e ≤ W :=
    support_weight_bind₁_le (globalHigherWeight d)
      (visibleAnisotropicWeight d) (translateGenerator alpha y)
      (translateVariable_higher_le alpha y)
      (fun u hu => by
        rw [weight_globalHigherWeight]
        exact (mem_interpolationSpace_iff.mp hQ u hu).2.2.2.1) heTranslate
  refine ⟨hT, ?_, ?_, ?_⟩
  · rw [weight_uMinusTWeight] at hBalance
    exact_mod_cast (sub_nonpos.mp hBalance)
  · rw [weight_visibleFirstWeight] at hFirst
    exact hFirst
  · rw [weight_visibleAnisotropicWeight] at hHigher
    exact hHigher.trans (Nat.le_add_right W (e (localT d)))

private def rewriteGenerator {R : Type*} [CommRing R] {d : ℕ} :
    LocalVariable d → LocalPolynomial R d
  | none => X (localT d)
  | some none => X (localE d) + localJetSum (R := R) (d := d)
  | some (some j) => X (localY j)

private theorem localJetTerm_negContact_nonpos
    {R : Type*} [CommRing R] {d : ℕ} (j : Fin d)
    {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (localJetTerm (R := R) j).support) :
    Finsupp.weight (negContactWeight d) e ≤ 0 := by
  change e ∈
    (C ((-1 : R) ^ ((j : ℕ) + 2)) *
      X (localT d) ^ (j : ℕ) * X (localY j)).support at he
  have hpow : ∀ z ∈ (X (localT d) ^ (j : ℕ) : LocalPolynomial R d).support,
      Finsupp.weight (negContactWeight d) z ≤ 0 := by
    intro z hz
    have h := support_weight_pow_le (negContactWeight d)
      (a := (-1 : ℤ))
      (fun z hz => (support_weight_X_eq _ (localT d) hz).le)
      (j : ℕ) hz
    simpa [negContactWeight, localT] using h.trans (by simp :
      (j : ℕ) • (-1 : ℤ) ≤ 0)
  have hleft : ∀ z ∈
      (C ((-1 : R) ^ ((j : ℕ) + 2)) * X (localT d) ^ (j : ℕ)).support,
      Finsupp.weight (negContactWeight d) z ≤ 0 := by
    intro z hz
    simpa using support_weight_mul_le (negContactWeight d)
      (a := (0 : ℤ)) (b := (0 : ℤ))
      (fun z hz => (support_weight_C_eq_zero _ _ hz).le) hpow hz
  simpa [negContactWeight, localY] using support_weight_mul_le
    (negContactWeight d) (a := (0 : ℤ)) (b := (0 : ℤ)) hleft
    (fun z hz => (support_weight_X_eq _ (localY j) hz).le) he

private theorem rewriteVariable_negContact_le_negT
    {R : Type*} [CommRing R] {d : ℕ} (v : LocalVariable d)
    {e : LocalVariable d →₀ ℕ} (he : e ∈ (rewriteGenerator (R := R) v).support) :
    Finsupp.weight (negContactWeight d) e ≤ negTWeight d v := by
  rcases v with (_ | (_ | j))
  · rw [support_weight_X_eq _ (localT d) he]
    simp [negContactWeight, negTWeight, localT]
  · exact support_weight_add_le (negContactWeight d)
      (fun z hz => by
        rw [support_weight_X_eq _ (localE d) hz]
        simp [negContactWeight, negTWeight, localE])
      (fun z hz => by
        exact support_weight_sum_le (negContactWeight d) Finset.univ
          (fun j : Fin d => localJetTerm (R := R) j)
          (fun j hj z hz => localJetTerm_negContact_nonpos j hz) hz) he
  · rw [support_weight_X_eq _ (localY j) he]
    simp [negContactWeight, negTWeight, localY]

private theorem truncateLocalT_add_highPart
    {R : Type*} [CommRing R] {d m : ℕ} (F : LocalPolynomial R d) :
    truncateLocalT (R := R) (d := d) m F +
      filterMonomials (R := R) (fun e => ¬e (localT d) < m) F = F := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_add, truncateLocalT, coeff_filterMonomials,
    coeff_filterMonomials]
  by_cases h : e (localT d) < m <;> simp [h]

private theorem projectLowContact_rewrite_highPart_eq_zero
    {R : Type*} [CommRing R] {d m : ℕ} (F : LocalPolynomial R d) :
    projectLowContact (R := R) (d := d) m
        (rewriteUToE (filterMonomials (R := R)
          (fun e => ¬e (localT d) < m) F)) = 0 := by
  classical
  let H : LocalPolynomial R d :=
    filterMonomials (R := R) (fun e => ¬e (localT d) < m) F
  change projectLowContact (R := R) (d := d) m (rewriteUToE H) = 0
  have hSource : ∀ u ∈ H.support,
      Finsupp.weight (negTWeight d) u ≤ -(m : ℤ) := by
    intro u hu
    have hu' := mem_support_filterMonomials
      (R := R) (d := d) (fun e => ¬e (localT d) < m) F hu
    rw [weight_negTWeight]
    omega
  have hRewrite : ∀ e ∈ (rewriteUToE H).support,
      Finsupp.weight (negContactWeight d) e ≤ -(m : ℤ) := by
    intro e he
    change e ∈ (MvPolynomial.bind₁ (rewriteGenerator (R := R)) H).support at he
    exact support_weight_bind₁_le (negTWeight d) (negContactWeight d)
      (rewriteGenerator (R := R)) rewriteVariable_negContact_le_negT hSource he
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_zero, projectLowContact, coeff_filterMonomials]
  by_cases hcontact : contactOrder d e < m
  · simp only [hcontact, if_true]
    by_contra hcoeff
    have he : e ∈ (rewriteUToE H).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff
    have hbound := hRewrite e he
    rw [weight_negContactWeight] at hbound
    omega
  · simp [hcontact]

private theorem projectLowContact_rewrite_eq_truncated
    {R : Type*} [CommRing R] {d m : ℕ} (F : LocalPolynomial R d) :
    projectLowContact (R := R) (d := d) m (rewriteUToE F) =
      projectLowContact (R := R) (d := d) m
        (rewriteUToE (truncateLocalT (R := R) (d := d) m F)) := by
  let H : LocalPolynomial R d :=
    filterMonomials (R := R) (fun e => ¬e (localT d) < m) F
  have hdecomp : truncateLocalT (R := R) (d := d) m F + H = F :=
    truncateLocalT_add_highPart F
  have hzero : projectLowContact (R := R) (d := d) m (rewriteUToE H) = 0 :=
    projectLowContact_rewrite_highPart_eq_zero F
  calc
    projectLowContact (R := R) (d := d) m (rewriteUToE F) =
        projectLowContact (R := R) (d := d) m
          (rewriteUToE (truncateLocalT (R := R) (d := d) m F + H)) :=
      congrArg (fun G => projectLowContact (R := R) (d := d) m (rewriteUToE G))
        hdecomp.symm
    _ = projectLowContact (R := R) (d := d) m
          (rewriteUToE (truncateLocalT (R := R) (d := d) m F)) +
        projectLowContact (R := R) (d := d) m (rewriteUToE H) := by
      rw [map_add, map_add]
    _ = projectLowContact (R := R) (d := d) m
          (rewriteUToE (truncateLocalT (R := R) (d := d) m F)) := by
      rw [hzero, add_zero]

theorem receivedConstraintMap_eq_localConstraintMap_translatedTruncation
    {R : Type*} [CommRing R] {d m : ℕ} (alpha y : R)
    (Q : MvPolynomial (JetVariable d) R) :
    receivedConstraintMap (d := d) m alpha y Q =
      localConstraintMap (d := d) m (translatedTruncation m alpha y Q) := by
  exact projectLowContact_rewrite_eq_truncated (translateToU alpha y Q)

private theorem localJetTerm_first_le_one
    {R : Type*} [CommRing R] {d : ℕ} (j : Fin d)
    {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (localJetTerm (R := R) j).support) :
    Finsupp.weight (visibleFirstWeight d) e ≤ 1 := by
  change e ∈
    (C ((-1 : R) ^ ((j : ℕ) + 2)) *
      X (localT d) ^ (j : ℕ) * X (localY j)).support at he
  have hpow : ∀ z ∈ (X (localT d) ^ (j : ℕ) : LocalPolynomial R d).support,
      Finsupp.weight (visibleFirstWeight d) z ≤ 0 := by
    intro z hz
    simpa [visibleFirstWeight, localT] using
      (support_weight_pow_le (visibleFirstWeight d) (a := 0)
        (fun z hz => (support_weight_X_eq _ (localT d) hz).le) (j : ℕ) hz)
  have hleft : ∀ z ∈
      (C ((-1 : R) ^ ((j : ℕ) + 2)) * X (localT d) ^ (j : ℕ)).support,
      Finsupp.weight (visibleFirstWeight d) z ≤ 0 := by
    intro z hz
    simpa using support_weight_mul_le (visibleFirstWeight d)
      (a := 0) (b := 0)
      (fun z hz => (support_weight_C_eq_zero _ _ hz).le) hpow hz
  have hY : ∀ z ∈ (X (localY j) : LocalPolynomial R d).support,
      Finsupp.weight (visibleFirstWeight d) z ≤ 1 := by
    intro z hz
    rw [support_weight_X_eq _ (localY j) hz]
    by_cases h : (j : ℕ) = 0 <;> simp [visibleFirstWeight, localY, h]
  simpa using support_weight_mul_le (visibleFirstWeight d)
    (a := 0) (b := 1) hleft hY he

private theorem localJetTerm_anisotropicMinusContact_nonpos
    {R : Type*} [CommRing R] {d : ℕ} (j : Fin d)
    {e : LocalVariable d →₀ ℕ}
    (he : e ∈ (localJetTerm (R := R) j).support) :
    Finsupp.weight (anisotropicMinusContactWeight d) e ≤ 0 := by
  change e ∈
    (C ((-1 : R) ^ ((j : ℕ) + 2)) *
      X (localT d) ^ (j : ℕ) * X (localY j)).support at he
  have hpow : ∀ z ∈ (X (localT d) ^ (j : ℕ) : LocalPolynomial R d).support,
      Finsupp.weight (anisotropicMinusContactWeight d) z ≤ -(j : ℤ) := by
    intro z hz
    simpa [anisotropicMinusContactWeight, localT] using
      (support_weight_pow_le (anisotropicMinusContactWeight d) (a := (-1 : ℤ))
        (fun z hz => (support_weight_X_eq _ (localT d) hz).le) (j : ℕ) hz)
  have hleft : ∀ z ∈
      (C ((-1 : R) ^ ((j : ℕ) + 2)) * X (localT d) ^ (j : ℕ)).support,
      Finsupp.weight (anisotropicMinusContactWeight d) z ≤ -(j : ℤ) := by
    intro z hz
    have h := support_weight_mul_le (anisotropicMinusContactWeight d)
      (a := (0 : ℤ)) (b := -(j : ℤ))
      (fun z hz => (support_weight_C_eq_zero _ _ hz).le) hpow hz
    simpa using h
  have hY : ∀ z ∈ (X (localY j) : LocalPolynomial R d).support,
      Finsupp.weight (anisotropicMinusContactWeight d) z ≤ (j : ℤ) := by
    intro z hz
    rw [support_weight_X_eq _ (localY j) hz]
    simp [anisotropicMinusContactWeight, localY]
  have h := support_weight_mul_le (anisotropicMinusContactWeight d)
    (a := -(j : ℤ)) (b := (j : ℤ)) hleft hY he
  simpa using h

private theorem rewriteVariable_first_le_firstPlusU
    {R : Type*} [CommRing R] {d : ℕ} (v : LocalVariable d)
    {e : LocalVariable d →₀ ℕ} (he : e ∈ (rewriteGenerator (R := R) v).support) :
    Finsupp.weight (visibleFirstWeight d) e ≤ firstPlusUWeight d v := by
  rcases v with (_ | (_ | j))
  · rw [support_weight_X_eq _ (localT d) he]
    simp [visibleFirstWeight, firstPlusUWeight, localT]
  · exact support_weight_add_le (visibleFirstWeight d)
      (fun z hz => by
        rw [support_weight_X_eq _ (localE d) hz]
        simp [visibleFirstWeight, localE])
      (fun z hz => support_weight_sum_le (visibleFirstWeight d) Finset.univ
        (fun j : Fin d => localJetTerm (R := R) j)
        (fun j hj z hz => localJetTerm_first_le_one j hz) hz) he
  · rw [support_weight_X_eq _ (localY j) he]
    simp [visibleFirstWeight, firstPlusUWeight, localY]

private theorem rewriteVariable_anisotropicMinusContact_le
    {R : Type*} [CommRing R] {d : ℕ} (v : LocalVariable d)
    {e : LocalVariable d →₀ ℕ} (he : e ∈ (rewriteGenerator (R := R) v).support) :
    Finsupp.weight (anisotropicMinusContactWeight d) e ≤
      anisotropicMinusTWeight d v := by
  rcases v with (_ | (_ | j))
  · rw [support_weight_X_eq _ (localT d) he]
    simp [anisotropicMinusContactWeight, anisotropicMinusTWeight, localT]
  · exact support_weight_add_le (anisotropicMinusContactWeight d)
      (fun z hz => by
        rw [support_weight_X_eq _ (localE d) hz]
        simp [anisotropicMinusContactWeight, localE])
      (fun z hz => support_weight_sum_le (anisotropicMinusContactWeight d)
        Finset.univ (fun j : Fin d => localJetTerm (R := R) j)
        (fun j hj z hz => localJetTerm_anisotropicMinusContact_nonpos j hz) hz) he
  · rw [support_weight_X_eq _ (localY j) he]
    simp [anisotropicMinusContactWeight, anisotropicMinusTWeight, localY]

theorem localConstraintMap_mem_contactEnvelopeSpace
    {R : Type*} [CommRing R] {d m W : ℕ} {F : LocalPolynomial R d}
    (hF : F ∈ localVSpace (R := R) (d := d) m W) :
    localConstraintMap (R := R) (d := d) m F ∈
      contactEnvelopeSpace (R := R) (d := d) m W := by
  classical
  rw [contactEnvelopeSpace, localExponentSpan,
    MvPolynomial.mem_restrictSupport_iff]
  intro e he
  change e ∈ (projectLowContact (R := R) (d := d) m (rewriteUToE F)).support at he
  have heFilter := mem_support_filterMonomials
    (R := R) (d := d) (fun z => contactOrder d z < m) (rewriteUToE F) he
  rcases heFilter with ⟨hContact, heRewrite⟩
  rw [localVSpace, localExponentSpan,
    MvPolynomial.mem_restrictSupport_iff] at hF
  have hFirst : Finsupp.weight (visibleFirstWeight d) e ≤ 2 * m - 1 :=
    support_weight_bind₁_le (firstPlusUWeight d) (visibleFirstWeight d)
      (rewriteGenerator (R := R)) rewriteVariable_first_le_firstPlusU
      (fun u hu => by
        rw [weight_firstPlusUWeight]
        have hVu : VExponent (d := d) m W u := hF hu
        rcases hVu with ⟨hT, hU, hY, hWeight⟩
        omega) (by
          change e ∈ (MvPolynomial.bind₁ (rewriteGenerator (R := R)) F).support
          exact heRewrite)
  have hSigned : Finsupp.weight (anisotropicMinusContactWeight d) e ≤ (W : ℤ) :=
    support_weight_bind₁_le (anisotropicMinusTWeight d)
      (anisotropicMinusContactWeight d) (rewriteGenerator (R := R))
      rewriteVariable_anisotropicMinusContact_le
      (fun u hu => by
        rw [weight_anisotropicMinusTWeight]
        have hVu : VExponent (d := d) m W u := hF hu
        rcases hVu with ⟨hT, hU, hY, hWeight⟩
        omega) (by
          change e ∈ (MvPolynomial.bind₁ (rewriteGenerator (R := R)) F).support
          exact heRewrite)
  refine ⟨hContact, ?_, ?_⟩
  · rw [weight_visibleFirstWeight] at hFirst
    exact hFirst
  · rw [weight_anisotropicMinusContactWeight] at hSigned
    omega

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

variable {R : Type*} [CommRing R]
variable {d : ℕ}

theorem filterMonomials_eq_zero_iff
    (predicate : (LocalVariable d →₀ ℕ) → Prop)
    [DecidablePred predicate] (F : LocalPolynomial R d) :
    filterMonomials (R := R) predicate F = 0 ↔
      ∀ e, predicate e → MvPolynomial.coeff e F = 0 := by
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  change Finsupp.filter predicate (AddMonoidAlgebra.coeff F) = 0 ↔ _
  simpa only [MvPolynomial.coeff] using
    (Finsupp.filter_eq_zero_iff (p := predicate)
      (f := AddMonoidAlgebra.coeff F))

theorem projectLowContact_eq_zero_iff (m : ℕ) (F : LocalPolynomial R d) :
    projectLowContact (R := R) (d := d) m F = 0 ↔
      ∀ e, contactOrder d e < m → MvPolynomial.coeff e F = 0 := by
  exact filterMonomials_eq_zero_iff
    (R := R) (d := d) (fun e ↦ contactOrder d e < m) F

theorem lowContactCoefficients_eq_zero_iff (m : ℕ)
    (F : LocalPolynomial R d) :
    lowContactCoefficients (R := R) (d := d) m F = 0 ↔
      ∀ e, contactOrder d e < m → MvPolynomial.coeff e F = 0 := by
  constructor
  · intro h e he
    have happ := congrFun h ⟨e, he⟩
    exact happ
  · intro h
    funext e
    exact h e.1 e.2

theorem satisfiesLocalConstraints_iff_receivedConstraintMap_eq_zero
    (m : ℕ) (alpha y : R) (Q : MvPolynomial (JetVariable d) R) :
    SatisfiesLocalConstraints m alpha y Q ↔
      receivedConstraintMap (R := R) (d := d) m alpha y Q = 0 := by
  rw [SatisfiesLocalConstraints, lowContactCoefficients_eq_zero_iff,
    receivedConstraintMap, LinearMap.comp_apply,
    projectLowContact_eq_zero_iff]
  rfl

end RSListDecoding
end
end


