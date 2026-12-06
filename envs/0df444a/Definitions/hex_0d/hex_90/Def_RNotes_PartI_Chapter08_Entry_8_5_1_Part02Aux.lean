-- Prove2me | Definitions.hex_0d.hex_90.Def_RNotes_PartI_Chapter08_Entry_8_5_1_Part02Aux
-- name    : RNotes_PartI_Chapter08_Entry_8_5_1_Part02Aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:57.359009+00:00
-- url     : https://prove2.me/theorems/0d901839-db41-55af-b6dc-fe6fe3756f62
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_5_1_Part02Aux
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_5_1_Part02Aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_5_1_Part02Aux of the rnote repository at 70aab5fc.

import Definitions.hex_7f.hex_90.Def_RNotes_PartI_Chapter08_Entry_8_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 8.5.1, part 2 — auxiliary lemmas

The printed prefix of (8.5.3) solves the recurrence (8.5.2) up to `o(x²)`; a solution family
is then built by iterating the recurrence (forward or backward) from base points.
-/

namespace RNotes.PartI.Chapter08.Entry_8_5_1_Part02Aux

open RNotes.PartI.Chapter08.Entry_8_5_1
open Filter Topology Asymptotics

/-- Generic: dividing an `o(x²)` function by one with nonzero limit. -/
lemma div_littleO {f g : ℝ → ℝ} {L : ℝ} (hg : g =o[𝓝 0] (fun x => x ^ 2))
    (hf : Tendsto f (𝓝 0) (𝓝 L)) (hL : L ≠ 0) :
    (fun x => g x / f x) =o[𝓝 0] (fun x => x ^ 2) := by
  have h1 : (fun x => (f x)⁻¹) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    (hf.inv₀ hL).isBigO_one ℝ
  simpa [div_eq_mul_inv] using hg.mul_isBigO h1

/-- Generic: multiplying an `o(x²)` function by one with a limit. -/
lemma mul_littleO {f g : ℝ → ℝ} {L : ℝ} (hg : g =o[𝓝 0] (fun x => x ^ 2))
    (hf : Tendsto f (𝓝 0) (𝓝 L)) :
    (fun x => f x * g x) =o[𝓝 0] (fun x => x ^ 2) := by
  simpa using (hf.isBigO_one ℝ).mul_isLittleO hg

/-- Second-order inverse expansion of a quadratic with nonzero constant term. -/
lemma inv_quad (a b c : ℝ) (ha : a ≠ 0) :
    (fun x : ℝ => 1 / (a + b * x + c * x ^ 2) -
        (1 / a - b / a ^ 2 * x + (b ^ 2 / a ^ 3 - c / a ^ 2) * x ^ 2))
      =o[𝓝 0] (fun x => x ^ 2) := by
  have hD : Tendsto (fun x : ℝ => a + b * x + c * x ^ 2) (𝓝 0) (𝓝 a) := by
    have : Continuous (fun x : ℝ => a + b * x + c * x ^ 2) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), a + b * x + c * x ^ 2 ≠ 0 := hD.eventually_ne ha
  have hK : (fun x : ℝ => x ^ 3 *
      (-(b ^ 3 / a ^ 3 - 2 * b * c / a ^ 2) - x * (c * (b ^ 2 / a ^ 3 - c / a ^ 2))))
      =o[𝓝 0] (fun x => x ^ 2) := by
    have h3 : (fun x : ℝ => x ^ 3) =o[𝓝 0] (fun x => x ^ 2) := isLittleO_pow_pow (by norm_num)
    have hc : Tendsto (fun x : ℝ =>
        (-(b ^ 3 / a ^ 3 - 2 * b * c / a ^ 2) - x * (c * (b ^ 2 / a ^ 3 - c / a ^ 2)))) (𝓝 0)
        (𝓝 (-(b ^ 3 / a ^ 3 - 2 * b * c / a ^ 2) - 0 * (c * (b ^ 2 / a ^ 3 - c / a ^ 2)))) := by
      have : Continuous (fun x : ℝ =>
        (-(b ^ 3 / a ^ 3 - 2 * b * c / a ^ 2) - x * (c * (b ^ 2 / a ^ 3 - c / a ^ 2)))) := by
        fun_prop
      exact this.tendsto 0
    have := mul_littleO h3 hc
    simpa [mul_comm] using this
  have hmain := div_littleO hK hD ha
  refine hmain.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev] with x hx
  set Q := 1 / a - b / a ^ 2 * x + (b ^ 2 / a ^ 3 - c / a ^ 2) * x ^ 2 with hQ
  calc _ = (1 - (a + b * x + c * x ^ 2) * Q) / (a + b * x + c * x ^ 2) := by
          congr 1; rw [hQ]; field_simp; ring
    _ = _ := by rw [sub_div, mul_div_cancel_left₀ _ hx]

/-- Second-order expansion of `exp (l * x)`. -/
lemma exp_expand (l : ℝ) :
    (fun x : ℝ => Real.exp (l * x) - (1 + l * x + l ^ 2 / 2 * x ^ 2))
      =o[𝓝 0] (fun x => x ^ 2) := by
  have h := Real.exp_sub_sum_range_succ_isLittleO_pow 2
  have ht : Tendsto (fun x : ℝ => l * x) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => l * x) := by fun_prop
    simpa using this.tendsto 0
  have h2 := h.comp_tendsto ht
  have h3 : (fun x : ℝ => (l * x) ^ 2) =O[𝓝 0] (fun x => x ^ 2) := by
    refine IsBigO.of_bound (l ^ 2) (Eventually.of_forall fun x => ?_)
    simp [mul_pow]
  have h4 := h2.trans_isBigO h3
  refine h4.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  simp [Finset.sum_range_succ, Function.comp]
  ring

/-- The constant term of the printed prefix. -/
noncomputable def c0 (lambda : ℝ) (phi : ℕ → ℝ) : ℝ := 1 - phi 0 / (1 - lambda * phi 0)

lemma prefix_eq (lambda : ℝ) (phi : ℕ → ℝ) (x : ℝ) :
    printedPrefix lambda phi x =
      c0 lambda phi + linearCoefficient lambda phi * x + quadraticCoefficient lambda phi * x ^ 2 := by
  unfold printedPrefix c0; ring

lemma c0_eq (l : ℝ) (phi : ℕ → ℝ) (h : 1 - l * phi 0 ≠ 0) :
    c0 l phi = (1 - (l + 1) * phi 0) / (1 - l * phi 0) := by
  unfold c0
  rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring

lemma c0_pred_ne (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0) (h2 : 1 - (l - 1) * phi 0 ≠ 0) :
    c0 (l - 1) phi ≠ 0 := by
  rw [c0_eq _ _ h2]
  have : (l - 1 + 1) = l := by ring
  rw [this]; exact div_ne_zero h1 h2

lemma coeff0 (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0) (h2 : 1 - (l - 1) * phi 0 ≠ 0) :
    c0 l phi = 2 - 1 / c0 (l - 1) phi := by
  rw [c0_eq _ _ h1, c0_eq _ _ h2]
  have : (l - 1 + 1) = l := by ring
  rw [this]
  set A := 1 - l * phi 0 with hA
  set B := 1 - (l - 1) * phi 0 with hB
  field_simp
  rw [hA, hB]; ring

lemma coeff1 (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0) (h2 : 1 - (l - 1) * phi 0 ≠ 0) :
    linearCoefficient l phi =
      l + linearCoefficient (l - 1) phi / c0 (l - 1) phi ^ 2 := by
  rw [c0_eq _ _ h2]
  have : (l - 1 + 1) = l := by ring
  rw [this]; unfold linearCoefficient
  set A := 1 - l * phi 0 with hA
  set B := 1 - (l - 1) * phi 0 with hB
  field_simp
  rw [hA, hB]; ring

lemma coeff2 (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0) (h2 : 1 - (l - 1) * phi 0 ≠ 0) :
    quadraticCoefficient l phi =
      l ^ 2 / 2 - linearCoefficient (l - 1) phi ^ 2 / c0 (l - 1) phi ^ 3 +
        quadraticCoefficient (l - 1) phi / c0 (l - 1) phi ^ 2 := by
  rw [c0_eq _ _ h2]
  have : (l - 1 + 1) = l := by ring
  rw [this]; unfold linearCoefficient quadraticCoefficient
  set A := 1 - l * phi 0 with hA
  set B := 1 - (l - 1) * phi 0 with hB
  field_simp
  rw [hA, hB]; ring

/-- The printed prefix solves (8.5.2) up to `o(x²)`. -/
lemma residual (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0) (h2 : 1 - (l - 1) * phi 0 ≠ 0) :
    (fun x => printedPrefix l phi x + 1 / printedPrefix (l - 1) phi x - (1 + Real.exp (l * x)))
      =o[𝓝 0] (fun x => x ^ 2) := by
  set a := c0 (l - 1) phi
  set b := linearCoefficient (l - 1) phi
  set c := quadraticCoefficient (l - 1) phi
  have ha : a ≠ 0 := c0_pred_ne l phi h1 h2
  have H := (inv_quad a b c ha).sub (exp_expand l)
  refine H.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  simp only [prefix_eq]
  rw [coeff0 l phi h1 h2, coeff1 l phi h1 h2, coeff2 l phi h1 h2]
  ring

lemma prefix_tendsto (l : ℝ) (phi : ℕ → ℝ) :
    Tendsto (printedPrefix l phi) (𝓝 0) (𝓝 (c0 l phi)) := by
  have hc : Continuous (fun x : ℝ =>
      c0 l phi + linearCoefficient l phi * x + quadraticCoefficient l phi * x ^ 2) := by
    fun_prop
  have := hc.tendsto 0
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have he : printedPrefix l phi = fun x : ℝ =>
      c0 l phi + linearCoefficient l phi * x + quadraticCoefficient l phi * x ^ 2 := by
    funext x; exact prefix_eq l phi x
  rw [he]; exact this

lemma tendsto_of_asym {V : ℝ → ℝ} (l : ℝ) (phi : ℕ → ℝ)
    (hV : (fun x => V x - printedPrefix l phi x) =o[𝓝 0] (fun x => x ^ 2)) :
    Tendsto V (𝓝 0) (𝓝 (c0 l phi)) := by
  have hx2 : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
    simpa using this.tendsto 0
  have h0 := hV.isBigO.trans_tendsto hx2
  have := h0.add (prefix_tendsto l phi)
  simpa using this

/-- Forward step of the recurrence preserves the asymptotics. -/
lemma stepF {V : ℝ → ℝ} (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0)
    (h2 : 1 - (l - 1) * phi 0 ≠ 0)
    (hV : (fun x => V x - printedPrefix (l - 1) phi x) =o[𝓝 0] (fun x => x ^ 2)) :
    (fun x => (1 + Real.exp (l * x) - 1 / V x) - printedPrefix l phi x)
      =o[𝓝 0] (fun x => x ^ 2) := by
  have ha := c0_pred_ne l phi h1 h2
  have hVt := tendsto_of_asym (l - 1) phi hV
  have hPt := prefix_tendsto (l - 1) phi
  have hE := div_littleO hV (hVt.mul hPt) (mul_ne_zero ha ha)
  have H := (residual l phi h1 h2).neg_left.add hE
  refine H.congr' ?_ EventuallyEq.rfl
  filter_upwards [hVt.eventually_ne ha, hPt.eventually_ne ha] with x hx hp
  field_simp
  ring

/-- Backward step of the recurrence preserves the asymptotics. -/
lemma stepB {W : ℝ → ℝ} (l : ℝ) (phi : ℕ → ℝ) (h1 : 1 - l * phi 0 ≠ 0)
    (h2 : 1 - (l - 1) * phi 0 ≠ 0)
    (hW : (fun x => W x - printedPrefix l phi x) =o[𝓝 0] (fun x => x ^ 2)) :
    (fun x => 1 / (1 + Real.exp (l * x) - W x) - printedPrefix (l - 1) phi x)
      =o[𝓝 0] (fun x => x ^ 2) := by
  have ha := c0_pred_ne l phi h1 h2
  have hWt := tendsto_of_asym l phi hW
  have hPt := prefix_tendsto (l - 1) phi
  have hexp : Tendsto (fun x : ℝ => Real.exp (l * x)) (𝓝 0) (𝓝 1) := by
    have : Continuous (fun x : ℝ => Real.exp (l * x)) := by fun_prop
    simpa using this.tendsto 0
  have hDt : Tendsto (fun x => 1 + Real.exp (l * x) - W x) (𝓝 0)
      (𝓝 (1 / c0 (l - 1) phi)) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).add hexp |>.sub hWt
    rw [coeff0 l phi h1 h2] at this
    convert this using 2; ring
  have hia : 1 / c0 (l - 1) phi ≠ 0 := one_div_ne_zero ha
  have hS := (residual l phi h1 h2).add hW
  have H := div_littleO (mul_littleO hS hPt) hDt hia
  refine H.congr' ?_ EventuallyEq.rfl
  filter_upwards [hDt.eventually_ne hia, hPt.eventually_ne ha] with x hx hp
  field_simp
  ring

/-! ## Chains of the recurrence -/

/-- Forward iteration from base point `r`: value at `r + n`. -/
noncomputable def fwd (phi : ℕ → ℝ) (r : ℝ) : ℕ → ℝ → ℝ
  | 0, x => printedPrefix r phi x
  | n + 1, x => 1 + Real.exp ((r + ((n + 1 : ℕ) : ℝ)) * x) - 1 / fwd phi r n x

/-- Backward iteration from base point `r`: value at `r - n`. -/
noncomputable def bwd (phi : ℕ → ℝ) (r : ℝ) : ℕ → ℝ → ℝ
  | 0, x => printedPrefix r phi x
  | n + 1, x => 1 / (1 + Real.exp ((r - (n : ℝ)) * x) - bwd phi r n x)

lemma fwd_asym (phi : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ n → 1 - (r + j) * phi 0 ≠ 0) :
    (fun x => fwd phi r n x - printedPrefix (r + n) phi x) =o[𝓝 0] (fun x => x ^ 2) := by
  induction n with
  | zero => simp [fwd]
  | succ n ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have e : r + ((n + 1 : ℕ) : ℝ) - 1 = r + n := by push_cast; ring
    have h1 := h (n + 1) le_rfl
    have h2 : 1 - (r + ((n + 1 : ℕ) : ℝ) - 1) * phi 0 ≠ 0 := by
      rw [e]; exact h n (by omega)
    have := stepF (V := fwd phi r n) (r + ((n + 1 : ℕ) : ℝ)) phi h1 h2 (by rw [e]; exact ih')
    simpa [fwd] using this

lemma bwd_asym (phi : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (h : ∀ j : ℕ, j ≤ n → 1 - (r - j) * phi 0 ≠ 0) :
    (fun x => bwd phi r n x - printedPrefix (r - n) phi x) =o[𝓝 0] (fun x => x ^ 2) := by
  induction n with
  | zero => simp [bwd]
  | succ n ih =>
    have ih' := ih (fun j hj => h j (by omega))
    have e : r - (n : ℝ) - 1 = r - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have h1 := h n (by omega)
    have h2 : 1 - (r - (n : ℝ) - 1) * phi 0 ≠ 0 := by
      rw [e]; exact h (n + 1) le_rfl
    have := stepB (W := bwd phi r n) (r - (n : ℝ)) phi h1 h2 ih'
    rw [e] at this
    simpa [bwd] using this

/-- Two-sided chain from base point `r`: value at `r + k`. -/
noncomputable def G (phi : ℕ → ℝ) (r : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then fwd phi r k.toNat x else bwd phi r (-k).toNat x

lemma G_nat (phi : ℕ → ℝ) (r : ℝ) (n : ℕ) (x : ℝ) : G phi r n x = fwd phi r n x := by
  simp [G]

lemma G_neg (phi : ℕ → ℝ) (r : ℝ) (n : ℕ) (x : ℝ) : G phi r (-n) x = bwd phi r n x := by
  unfold G
  split_ifs with h
  · have : n = 0 := by omega
    subst this; simp [fwd, bwd]
  · simp

lemma G_rec (phi : ℕ → ℝ) (r : ℝ) (k : ℤ) (x : ℝ) :
    G phi r k x + 1 / G phi r (k - 1) x = 1 + Real.exp ((r + k) * x) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · cases n with
    | zero =>
      rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, G_neg, G_nat]
      simp only [bwd, fwd, one_div_one_div]
      push_cast; ring_nf
    | succ n =>
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℕ) : ℤ) by push_cast; ring, G_nat, G_nat]
      simp only [fwd]
      push_cast; ring_nf
  · rw [show -((n : ℕ) : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, G_neg, G_neg]
    simp only [bwd, one_div_one_div]
    push_cast; ring_nf

lemma G_asym (phi : ℕ → ℝ) (r : ℝ) (k : ℤ)
    (h : ∀ j : ℤ, ((0 ≤ j ∧ j ≤ k) ∨ (k ≤ j ∧ j ≤ 0)) → 1 - (r + j) * phi 0 ≠ 0) :
    (fun x => G phi r k x - printedPrefix (r + k) phi x) =o[𝓝 0] (fun x => x ^ 2) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have := fwd_asym phi r n (fun j hj => by
      have := h j (Or.inl ⟨by omega, by omega⟩); exact_mod_cast this)
    simpa [G_nat] using this
  · have := bwd_asym phi r n (fun j hj => by
      have := h (-(j : ℤ)) (Or.inr ⟨by omega, by omega⟩)
      push_cast at this; simpa [sub_eq_add_neg] using this)
    have e : r + ((-((n : ℕ) : ℤ) : ℤ) : ℝ) = r - n := by push_cast; ring
    rw [e]
    simpa [G_neg] using this

/-! ## The solution family -/

/-- The pole of the constant term. -/
noncomputable def lstar (phi : ℕ → ℝ) : ℝ := 1 / phi 0

/-- Left end of the base window used away from the pole coset. -/
noncomputable def cb (phi : ℕ → ℝ) : ℝ := lstar phi - 3 / 2

/-- Points of the pole coset strictly to the right of the pole. -/
def Special (phi : ℕ → ℝ) (l : ℝ) : Prop :=
  phi 0 ≠ 0 ∧ Int.fract (l - lstar phi) = 0 ∧ lstar phi < l

open Classical in
/-- The solution family. -/
noncomputable def Ufam (phi : ℕ → ℝ) (l x : ℝ) : ℝ :=
  if Special phi l then G phi (lstar phi + 1) (⌊l - lstar phi⌋ - 1) x
  else G phi (cb phi + Int.fract (l - cb phi)) ⌊l - cb phi⌋ x

lemma floor_eq_of_fract_zero {a : ℝ} (h : Int.fract a = 0) : (⌊a⌋ : ℝ) = a := by
  have := Int.fract_add_floor a
  rw [h, zero_add] at this; exact this

lemma Ufam_rec (phi : ℕ → ℝ) (l : ℝ) (h2 : 1 - (l - 1) * phi 0 ≠ 0) (x : ℝ) :
    Ufam phi l x + 1 / Ufam phi (l - 1) x = 1 + Real.exp (l * x) := by
  have eS : l - 1 - lstar phi = (l - lstar phi) - 1 := by ring
  have eC : l - 1 - cb phi = (l - cb phi) - 1 := by ring
  by_cases hs : Special phi l <;> by_cases hs' : Special phi (l - 1)
  · simp only [Ufam, if_pos hs, if_pos hs']
    rw [eS, Int.floor_sub_one]
    have := G_rec phi (lstar phi + 1) (⌊l - lstar phi⌋ - 1) x
    rw [this]
    have hf := floor_eq_of_fract_zero hs.2.1
    congr 3; push_cast; rw [hf]; ring
  · exfalso
    apply hs'
    refine ⟨hs.1, by rw [eS, Int.fract_sub_one]; exact hs.2.1, ?_⟩
    by_contra hlt
    push_neg at hlt
    have hf := floor_eq_of_fract_zero hs.2.1
    have hpos : (0 : ℝ) < ⌊l - lstar phi⌋ := by rw [hf]; linarith [hs.2.2]
    have hle : (⌊l - lstar phi⌋ : ℝ) ≤ 1 := by rw [hf]; linarith
    have hpos' : 0 < ⌊l - lstar phi⌋ := by exact_mod_cast hpos
    have hle' : ⌊l - lstar phi⌋ ≤ 1 := by exact_mod_cast hle
    have h1 : ⌊l - lstar phi⌋ = 1 := by omega
    rw [h1] at hf
    have hl : l - 1 = lstar phi := by push_cast at hf; linarith
    apply h2; rw [hl, lstar]; field_simp [hs.1]; ring
  · exfalso
    apply hs
    refine ⟨hs'.1, by have h := hs'.2.1; rw [eS, Int.fract_sub_one] at h; exact h, by linarith [hs'.2.2]⟩
  · simp only [Ufam, if_neg hs, if_neg hs']
    rw [eC, Int.floor_sub_one, Int.fract_sub_one]
    rw [G_rec]
    congr 3
    linarith [Int.fract_add_floor (l - cb phi)]

lemma Ufam_asym (phi : ℕ → ℝ) (l : ℝ) (h1 : 1 - l * phi 0 ≠ 0) :
    (fun x => Ufam phi l x - printedPrefix l phi x) =o[𝓝 0] (fun x => x ^ 2) := by
  by_cases hs : Special phi l
  · simp only [Ufam, if_pos hs]
    have hf := floor_eq_of_fract_zero hs.2.1
    have hpos : (0 : ℝ) < ⌊l - lstar phi⌋ := by rw [hf]; linarith [hs.2.2]
    have hpos' : 0 < ⌊l - lstar phi⌋ := by exact_mod_cast hpos
    have := G_asym phi (lstar phi + 1) (⌊l - lstar phi⌋ - 1) (fun j hj => by
      have hj0 : 0 ≤ j := by omega
      have hj0' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
      intro hc
      have e : 1 - (lstar phi + 1 + j) * phi 0 = -((1 + j) * phi 0) := by
        unfold lstar; field_simp [hs.1]; ring
      rw [e, neg_eq_zero] at hc
      rcases mul_eq_zero.mp hc with h | h
      · linarith
      · exact hs.1 h)
    have e : lstar phi + 1 + ((⌊l - lstar phi⌋ - 1 : ℤ) : ℝ) = l := by
      push_cast; rw [hf]; ring
    rw [e] at this; exact this
  · simp only [Ufam, if_neg hs]
    have e : cb phi + Int.fract (l - cb phi) + (⌊l - cb phi⌋ : ℝ) = l := by
      linarith [Int.fract_add_floor (l - cb phi)]
    have := G_asym phi (cb phi + Int.fract (l - cb phi)) ⌊l - cb phi⌋ (fun j hj => by
      intro hc
      have hp : phi 0 ≠ 0 := by
        intro h0; rw [h0] at hc; simp at hc
      have hrj : cb phi + Int.fract (l - cb phi) + j = lstar phi := by
        unfold lstar; field_simp; linarith
      rcases hj with ⟨hj0, hjk⟩ | ⟨hkj, hj0⟩
      · apply hs
        have hd : l - lstar phi = ((⌊l - cb phi⌋ - j : ℤ) : ℝ) := by
          push_cast; linarith
        refine ⟨hp, by rw [hd]; exact Int.fract_intCast _, ?_⟩
        have hne : l ≠ lstar phi := by
          intro hl; apply h1; rw [hl, lstar]; field_simp; ring
        have hge : (0 : ℝ) ≤ ((⌊l - cb phi⌋ - j : ℤ) : ℝ) := by
          exact_mod_cast (by omega : (0 : ℤ) ≤ ⌊l - cb phi⌋ - j)
        rcases (by linarith : lstar phi ≤ l).lt_or_eq with h | h
        · exact h
        · exact absurd h.symm hne
      · have hj0' : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
        have := Int.fract_lt_one (l - cb phi)
        unfold cb at this hrj
        linarith)
    rw [e] at this; exact this

/-- The full statement of part 2. -/
theorem part02 : part02LiteralStatement := by
  intro phi
  refine ⟨Ufam phi, ?_, fun l h1 => Ufam_asym phi l h1⟩
  intro l h1 h2
  have ht := tendsto_of_asym (l - 1) phi (Ufam_asym phi (l - 1) h2)
  filter_upwards [ht.eventually_ne (c0_pred_ne l phi h1 h2)] with x hx
  exact ⟨hx, Ufam_rec phi l h2 x⟩

end RNotes.PartI.Chapter08.Entry_8_5_1_Part02Aux


