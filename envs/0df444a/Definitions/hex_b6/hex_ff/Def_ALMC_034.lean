-- Prove2me | Definitions.hex_b6.hex_ff.Def_ALMC_034
-- name    : ALMC_034
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:47:49.576466+00:00
-- url     : https://prove2.me/theorems/b6ff98a5-6a78-5501-8189-39d223816ce3
-- title:
--   Almost-linear modular composition library, part 034
-- statement:
--   Part `ALMC_034` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.BasisEvaluationCircuit`, `Solutions.M.AL2Eval`, `Solutions.AL.BasisPreparationMemory`, `Solutions.AL.BasisPreparationInvariant` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_031`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_1b.hex_e5.Def_ALMC_031

section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
open Hensel
universe u
variable {R : Type u} [CommRing R]
abbrev BasisEvaluationParameters (L : ℕ) (es : List ℕ) :=
  Fin (2 ^ es.sum) ⊕ (Σ j : Fin es.sum, BasisMomentIndex es j.val × Fin L)
abbrev BasisEvaluationInput (L : ℕ) (es : List ℕ) :=
  BasisEvaluationParameters L es ⊕ Block (2 ^ es.sum) L
def basisEvaluationStageSelect (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) →
      BasisEvaluationInput L es :=
  fun i => match i with
  | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
  | Sum.inl (Sum.inr ⟨γ, j⟩) =>
      Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩)
  | Sum.inr x => Sum.inr x
noncomputable def basisEvaluationStage (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    Circuit (BasisEvaluationInput L es) (BasisEvaluationInput L es) :=
  .pair (.wire Sum.inl)
    (.comp (.wire (basisEvaluationStageSelect L es h hh))
      (basisCoordinateCircuit R L es h hh))
noncomputable def basisEvaluationState (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    (k : ℕ) → k ≤ es.sum →
      Circuit (BasisEvaluationInput L es) (BasisEvaluationInput L es)
  | 0, _ => .wire id
  | k + 1, hk =>
      .comp (basisEvaluationStage R L es k (by omega))
        (basisEvaluationState R L es k (by omega))
noncomputable def basisEvaluationCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    Circuit (BasisEvaluationInput L es) (Block (2 ^ es.sum) L) :=
  .comp (basisEvaluationState R L es k hk) (.wire Sum.inr)
theorem basisEvaluationStage_cost (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    (basisEvaluationStage R L es h hh).cost =
      (basisCoordinateCircuit R L es h hh).cost := by
  simp [basisEvaluationStage]
theorem basisEvaluationStage_constantBits (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    (basisEvaluationStage R L es h hh).constantBits =
      (basisCoordinateCircuit R L es h hh).constantBits := by
  simp [basisEvaluationStage, Circuit.constantBits]
theorem basisEvaluationState_cost_succ (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k + 1 ≤ es.sum) :
    (basisEvaluationState R L es (k + 1) hk).cost =
      (basisCoordinateCircuit R L es k (by omega)).cost +
        (basisEvaluationState R L es k (by omega)).cost := by
  simp [basisEvaluationState, basisEvaluationStage_cost, Circuit.comp_cost]
theorem basisEvaluationState_constantBits_succ (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k + 1 ≤ es.sum) :
    (basisEvaluationState R L es (k + 1) hk).constantBits =
      (basisCoordinateCircuit R L es k (by omega)).constantBits +
        (basisEvaluationState R L es k (by omega)).constantBits := by
  simp [basisEvaluationState, basisEvaluationStage_constantBits,
    Circuit.comp_constantBits]
theorem basisEvaluationCircuit_cost (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    (basisEvaluationCircuit R L es k hk).cost =
      (basisEvaluationState R L es k hk).cost := by
  simp [basisEvaluationCircuit]
theorem basisEvaluationCircuit_constantBits (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    (basisEvaluationCircuit R L es k hk).constantBits =
      (basisEvaluationState R L es k hk).constantBits := by
  simp [basisEvaluationCircuit, Circuit.constantBits]
theorem basisEvaluationStage_eval_left (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (z : BasisEvaluationInput L es → R)
    (p : BasisEvaluationParameters L es) :
    (basisEvaluationStage R L es h hh).eval z (Sum.inl p) = z (Sum.inl p) := by
  simp only [basisEvaluationStage, Circuit.eval_pair_inl, Circuit.eval_wire]
theorem basisEvaluationStage_eval_right (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (z : BasisEvaluationInput L es → R)
    (i : Block (2 ^ es.sum) L) :
    (basisEvaluationStage R L es h hh).eval z (Sum.inr i) =
      (basisCoordinateCircuit R L es h hh).eval
        (Sum.elim (Sum.elim (fun j => z (Sum.inl (Sum.inl j)))
          (fun p => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, p⟩))))
          (fun j => z (Sum.inr j))) i := by
  simp only [basisEvaluationStage, Circuit.eval_pair_inr, Circuit.eval_comp_function,
    Circuit.eval_wire_function]
  congr 1
  funext j
  cases j with
  | inl p => cases p <;> rfl
  | inr p => rfl
theorem basisEvaluationState_eval_left (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) (z : BasisEvaluationInput L es → R)
    (p : BasisEvaluationParameters L es) :
    (basisEvaluationState R L es k hk).eval z (Sum.inl p) = z (Sum.inl p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
      rw [basisEvaluationState, Circuit.eval_comp_function, ih,
        basisEvaluationStage_eval_left]
theorem basisEvaluationState_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (k : ℕ) (hk : k ≤ es.sum)
    (z : BasisEvaluationInput L es → R)
    (hM : ∀ h (hh : h < es.sum), h < k → ∀ γ : BasisMomentIndex es h,
      toTruncated (fun j => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩))) =
        basisMomentData L es h (fun i => z (Sum.inl (Sum.inl i))) b γ) :
    quotientBlock (fun i => (basisEvaluationState R L es k hk).eval z (Sum.inr i)) =
      basisChainMatrix (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b k *ᵥ
        quotientBlock (fun i => z (Sum.inr i)) := by
  induction k generalizing z with
  | zero =>
      simp only [basisEvaluationState, Circuit.eval_wire, id_eq,
        basisChainMatrix_zero, Matrix.one_mulVec]
  | succ k ih =>
      let hh : k < es.sum := by omega
      have hstep :
          quotientBlock (fun i => (basisEvaluationStage R L es k hh).eval z (Sum.inr i)) =
            basisChange (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b k *ᵥ
              quotientBlock (fun i => z (Sum.inr i)) := by
        simpa only [basisEvaluationStage_eval_right] using
          basisCoordinateCircuit_correct L hL es k hh
            (fun i => z (Sum.inl (Sum.inl i))) b
            (fun p => z (Sum.inl (Sum.inr ⟨⟨k, hh⟩, p⟩)))
            (hM k hh (Nat.lt_succ_self k)) (fun i => z (Sum.inr i))
      have hm' : ∀ h (hhs : h < es.sum), h < k → ∀ γ : BasisMomentIndex es h,
          toTruncated (fun j => (basisEvaluationStage R L es k hh).eval z
            (Sum.inl (Sum.inr ⟨⟨h, hhs⟩, (γ, j)⟩))) =
            basisMomentData L es h
              (fun i => (basisEvaluationStage R L es k hh).eval z (Sum.inl (Sum.inl i)))
              b γ := by
        intro h hhs hhk γ
        simpa only [basisEvaluationStage_eval_left] using hM h hhs (by omega) γ
      have hrec := ih (by omega) ((basisEvaluationStage R L es k hh).eval z) hm'
      simp only [basisEvaluationStage_eval_left] at hrec
      simp only [basisEvaluationState, Circuit.eval_comp_function]
      rw [hrec, hstep, Matrix.mulVec_mulVec,
        basisChange_correct (2 ^ es.sum) L hL (fun i => z (Sum.inl (Sum.inl i))) es b k]
theorem basisEvaluationCircuit_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (k : ℕ) (hk : k ≤ es.sum)
    (z : BasisEvaluationInput L es → R)
    (hM : ∀ h (hh : h < es.sum), h < k → ∀ γ : BasisMomentIndex es h,
      toTruncated (fun j => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩))) =
        basisMomentData L es h (fun i => z (Sum.inl (Sum.inl i))) b γ) :
    quotientBlock ((basisEvaluationCircuit R L es k hk).eval z) =
      basisChainMatrix (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b k *ᵥ
        quotientBlock (fun i => z (Sum.inr i)) := by
  simpa only [basisEvaluationCircuit, Circuit.eval_comp_function, Circuit.eval_wire_function] using
    basisEvaluationState_correct L hL es b k hk z hM
theorem basisEvaluationCircuit_digitBasis (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (z : BasisEvaluationInput L es → R)
    (hM : ∀ h (hh : h < es.sum) (γ : BasisMomentIndex es h),
      toTruncated (fun j => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩))) =
        basisMomentData L es h (fun i => z (Sum.inl (Sum.inl i))) b γ) :
    quotientBlock ((basisEvaluationCircuit R L es es.sum le_rfl).eval z) =
      digitBasisMatrix (2 ^ es.sum) L (dyadicRadices es)
        (fun i => z (Sum.inl (Sum.inl i)))
        (fun i => b (Fin.cast (dyadicRadices_length es) i)) *ᵥ
          quotientBlock (fun i => z (Sum.inr i)) := by
  rw [basisEvaluationCircuit_correct L hL es b es.sum le_rfl z
    (fun h hh _ γ => hM h hh γ), basisChainMatrix_eq_digitBasisMatrix _ _ _ _ _ le_rfl]
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC
open AlmostLinear AlmostLinear.Hensel
def cMI (es : List ℕ) (j : ℕ) : ℕ := MixedRadix.capacity (basisMomentRadices es j)
def sigOff (L : ℕ) (es : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sigOff L es j + cMI es j * L
def cPar (L : ℕ) (es : List ℕ) : ℕ := 2 ^ es.sum + sigOff L es es.sum
def cFix (L : ℕ) (es : List ℕ) (h : ℕ) : ℕ := 2 ^ es.sum + cMI es h * L
theorem sum_fin_sigOff (L : ℕ) (es : List ℕ) : ∀ m,
    ∑ i : Fin m, MixedRadix.capacity (basisMomentRadices es i.val) * L = sigOff L es m
  | 0 => by simp [sigOff]
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [sum_fin_sigOff L es m]; rfl
theorem sigOff_mono (L : ℕ) (es : List ℕ) {a b : ℕ} (hab : a ≤ b) : sigOff L es a ≤ sigOff L es b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have := ih (by omega); simp only [sigOff]; omega
    · have : a = b + 1 := by omega
      subst this; exact le_refl _
@[simp] theorem card_sig (L : ℕ) (es : List ℕ) (m : ℕ) :
    HasEnum.card (Σ j : Fin m, BasisMomentIndex es j.val × Fin L) = sigOff L es m := by
  rw [card_sigmaFin]; simp only [card_prod, card_digitBox, card_fin]
  exact sum_fin_sigOff L es m
theorem card_params (L : ℕ) (es : List ℕ) :
    HasEnum.card (BasisEvaluationParameters L es) = cPar L es := by
  show 2 ^ es.sum + HasEnum.card (Σ j : Fin es.sum, BasisMomentIndex es j.val × Fin L) = _
  rw [card_sig]; rfl
theorem card_fixed (L : ℕ) (es : List ℕ) (h : ℕ) :
    HasEnum.card (BasisCoordinateFixed L es h) = cFix L es h := rfl
theorem encode_lt_cMI (es : List ℕ) (j : ℕ) (γ : BasisMomentIndex es j) :
    MixedRadix.encode (basisMomentRadices es j) γ.1 < cMI es j :=
  (en (BasisMomentIndex es j) γ).isLt
theorem en_mi (es : List ℕ) (j : ℕ) (γ : BasisMomentIndex es j) :
    (en (BasisMomentIndex es j) γ).val = MixedRadix.encode (basisMomentRadices es j) γ.1 := rfl
theorem en_mil (L : ℕ) (es : List ℕ) (j : ℕ) (γ : BasisMomentIndex es j) (l : Fin L) :
    (en (BasisMomentIndex es j × Fin L) (γ, l)).val =
      MixedRadix.encode (basisMomentRadices es j) γ.1 * L + l.val := by
  rw [en_pair]; rfl
theorem en_sig (L : ℕ) (es : List ℕ) (m : ℕ) (j : Fin m) (γ : BasisMomentIndex es j.val)
    (l : Fin L) :
    (en (Σ j : Fin m, BasisMomentIndex es j.val × Fin L) ⟨j, (γ, l)⟩).val =
      sigOff L es j.val + (MixedRadix.encode (basisMomentRadices es j.val) γ.1 * L + l.val) := by
  rw [en_sigmaFin]
  congr 1
  · rw [← sum_fin_sigOff]
    simp only [card_prod, card_digitBox, card_fin, Fin.val_castLE]
  · exact en_mil L es j.val γ l
theorem sig_code_lt (L : ℕ) (es : List ℕ) (j : ℕ) (γ : BasisMomentIndex es j) (l : Fin L) :
    sigOff L es j + (MixedRadix.encode (basisMomentRadices es j) γ.1 * L + l.val) <
      sigOff L es (j + 1) := by
  have h1 := encode_lt_cMI es j γ
  have h2 := l.isLt
  simp only [sigOff]
  have : MixedRadix.encode (basisMomentRadices es j) γ.1 * L + l.val < cMI es j * L := by
    calc MixedRadix.encode (basisMomentRadices es j) γ.1 * L + l.val
        < MixedRadix.encode (basisMomentRadices es j) γ.1 * L + L := by omega
      _ = (MixedRadix.encode (basisMomentRadices es j) γ.1 + 1) * L := by ring
      _ ≤ cMI es j * L := Nat.mul_le_mul_right _ h1
  omega
def selT (L : ℕ) (es : List ℕ) (h : ℕ) (o : ℕ) : ℕ :=
  if o < 2 ^ es.sum then o
  else if o < cFix L es h then o + sigOff L es h
  else cPar L es + (o - cFix L es h)
theorem selT_spec (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (o : BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) :
    selT L es h (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) o).val =
      (en (BasisEvaluationInput L es) (basisEvaluationStageSelect L es h hh o)).val := by
  have hF : 2 ^ es.sum ≤ cFix L es h := by unfold cFix; omega
  rcases o with (a | ⟨γ, l⟩) | x
  · have e1 : (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) (.inl (.inl a))).val =
        a.val := rfl
    have e2 : (en (BasisEvaluationInput L es)
        (basisEvaluationStageSelect L es h hh (.inl (.inl a)))).val = a.val := rfl
    rw [e1, e2]; unfold selT; rw [if_pos a.isLt]
  · have h2 := encode_lt_cMI es h γ
    have h3 : MixedRadix.encode (basisMomentRadices es h) γ.1 * L + l.val < cMI es h * L := by
      have h1 := sig_code_lt L es h γ l
      simp only [sigOff] at h1; omega
    have e1 : (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) (.inl (.inr (γ, l)))).val =
        2 ^ es.sum + (MixedRadix.encode (basisMomentRadices es h) γ.1 * L + l.val) := by
      rw [en_inl, en_inr, en_mil]; rfl
    have e2 : (en (BasisEvaluationInput L es)
        (basisEvaluationStageSelect L es h hh (.inl (.inr (γ, l))))).val =
        2 ^ es.sum + (sigOff L es h + (MixedRadix.encode (basisMomentRadices es h) γ.1 * L + l.val)) := by
      show (en (BasisEvaluationInput L es) (.inl (.inr ⟨⟨h, hh⟩, (γ, l)⟩))).val = _
      rw [en_inl, en_inr, en_sig]; rfl
    rw [e1, e2]; unfold selT
    rw [if_neg (by omega), if_pos (by unfold cFix; omega)]; omega
  · have e1 : (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) (.inr x)).val =
        cFix L es h + (en (Block (2 ^ es.sum) L) x).val := by
      rw [en_inr]; rfl
    have e2 : (en (BasisEvaluationInput L es)
        (basisEvaluationStageSelect L es h hh (.inr x))).val =
        cPar L es + (en (Block (2 ^ es.sum) L) x).val := by
      show (en (BasisEvaluationInput L es) (.inr x)).val = _
      rw [en_inr, card_params]
    rw [e1, e2]; unfold selT
    rw [if_neg (by omega), if_neg (by omega)]; omega
def mBasisEvaluationStage (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  ppair [.wire (List.range (cPar L es))]
    (pcomp [.wire ((List.range (cFix L es h + 2 ^ es.sum * L)).map (selT L es h))]
      (mBasisCoordinateCircuit L es h))
theorem mBasisEvaluationStage_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    PRep (mBasisEvaluationStage L es h) (basisEvaluationStage R L es h hh)
      (en (BasisEvaluationInput L es)) (en (BasisEvaluationInput L es)) := by
  unfold mBasisEvaluationStage basisEvaluationStage
  refine rep_pair (rep_wire_range _ _ _ _ (by rw [card_params]) (fun o => rfl))
    (rep_comp (rep_wire_map' _ _ _ (selT L es h) _ rfl
      (selT_spec L es h hh)) (mBasisCoordinateCircuit_rep R L es h hh))
def mBasisEvaluationState (L : ℕ) (es : List ℕ) : ℕ → List Instr
  | 0 => [.wire (List.range (cPar L es + 2 ^ es.sum * L))]
  | k + 1 => pcomp (mBasisEvaluationStage L es k) (mBasisEvaluationState L es k)
theorem mBasisEvaluationState_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) :
    ∀ (k : ℕ) (hk : k ≤ es.sum),
      PRep (mBasisEvaluationState L es k) (basisEvaluationState R L es k hk)
        (en (BasisEvaluationInput L es)) (en (BasisEvaluationInput L es))
  | 0, _ => rep_wire_range _ _ _ _ (by rw [card_sum, card_params]; rfl) (fun o => rfl)
  | k + 1, hk => rep_comp (mBasisEvaluationStage_rep R L es k (by omega))
      (mBasisEvaluationState_rep R L es k (by omega))
def mBasisEvaluationCircuit (L : ℕ) (es : List ℕ) (k : ℕ) : List Instr :=
  pcomp (mBasisEvaluationState L es k) [.wire ((List.range (2 ^ es.sum * L)).map (cPar L es + ·))]
theorem mBasisEvaluationCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    PRep (mBasisEvaluationCircuit L es k) (basisEvaluationCircuit R L es k hk)
      (en (BasisEvaluationInput L es)) (en (Block (2 ^ es.sum) L)) := by
  unfold mBasisEvaluationCircuit basisEvaluationCircuit
  exact rep_comp (mBasisEvaluationState_rep R L es k hk)
    (rep_wire_map' _ _ _ (cPar L es + ·) _ rfl (fun o => by rw [en_inr, card_params]))
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
abbrev BasisOriginalInput (es : List ℕ) :=
  Fin (2 ^ es.sum) ⊕ (Fin es.length × Fin (2 ^ es.sum))
abbrev BasisPastMoments (L : ℕ) (es : List ℕ) (h : ℕ) :=
  Σ j : Fin h, BasisMomentIndex es j.val × Fin L
abbrev BasisPreparationInput (L : ℕ) (es : List ℕ) (h : ℕ) :=
  BasisOriginalInput es ⊕ BasisPastMoments L es h
def previousEvaluationDataCircuit (L : ℕ) (es : List ℕ) (h : ℕ) :
    Circuit (BasisPreparationInput L es h) (BasisEvaluationParameters L es) :=
  Circuit.partialWire fun p => match p with
    | .inl i => some (.inl (.inl i))
    | .inr ⟨j, γ⟩ =>
        if hj : j.val < h then some (.inr ⟨⟨j.val, hj⟩, γ⟩) else none
theorem previousEvaluationDataCircuit_cost (L : ℕ) (es : List ℕ) (h : ℕ) :
    (previousEvaluationDataCircuit L es h).cost = 0 := Circuit.partialWire_cost _
theorem previousEvaluationDataCircuit_constantBits (L : ℕ) (es : List ℕ) (h : ℕ) :
    (previousEvaluationDataCircuit L es h).constantBits = 0 :=
  Circuit.partialWire_constantBits _
theorem previousEvaluationDataCircuit_modulus {R : Type*} [Ring R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (z : BasisPreparationInput L es h → R)
    (i : Fin (2 ^ es.sum)) :
    (previousEvaluationDataCircuit L es h).eval z (.inl i) = z (.inl (.inl i)) := by
  simp [previousEvaluationDataCircuit, Circuit.partialWire_eval]
theorem previousEvaluationDataCircuit_old {R : Type*} [Ring R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (z : BasisPreparationInput L es h → R)
    (j : Fin es.sum) (hj : j.val < h) (γ : BasisMomentIndex es j.val × Fin L) :
    (previousEvaluationDataCircuit L es h).eval z (.inr ⟨j, γ⟩) =
      z (.inr ⟨⟨j.val, hj⟩, γ⟩) := by
  simp [previousEvaluationDataCircuit, Circuit.partialWire_eval, hj]
theorem previousEvaluationDataCircuit_future {R : Type*} [Ring R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (z : BasisPreparationInput L es h → R)
    (j : Fin es.sum) (hj : h ≤ j.val) (γ : BasisMomentIndex es j.val × Fin L) :
    (previousEvaluationDataCircuit L es h).eval z (.inr ⟨j, γ⟩) = 0 := by
  simp [previousEvaluationDataCircuit, Circuit.partialWire_eval, Nat.not_lt.mpr hj]
def appendPreparationSelect (L : ℕ) (es : List ℕ) (h : ℕ) :
    BasisPreparationInput L es (h + 1) →
      (BasisPreparationInput L es h ⊕ (BasisMomentIndex es h × Fin L)) := fun p =>
  match p with
  | .inl a => .inl (.inl a)
  | .inr ⟨j, γ⟩ =>
      if hj : j.val < h then .inl (.inr ⟨⟨j.val, hj⟩, γ⟩)
      else .inr (by
        have heq : j.val = h := by omega
        exact heq ▸ γ)
def appendPreparationCircuit (L : ℕ) (es : List ℕ) (h : ℕ) :
    Circuit (BasisPreparationInput L es h ⊕ (BasisMomentIndex es h × Fin L))
      (BasisPreparationInput L es (h + 1)) :=
  .wire (appendPreparationSelect L es h)
theorem appendPreparationCircuit_cost (L : ℕ) (es : List ℕ) (h : ℕ) :
    (appendPreparationCircuit L es h).cost = 0 := rfl
theorem appendPreparationCircuit_constantBits (L : ℕ) (es : List ℕ) (h : ℕ) :
    (appendPreparationCircuit L es h).constantBits = 0 := rfl
theorem appendPreparationCircuit_original {R : Type*} [Ring R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (z : BasisPreparationInput L es h → R)
    (M : BasisMomentIndex es h × Fin L → R) (p : BasisOriginalInput es) :
    (appendPreparationCircuit L es h).eval (Sum.elim z M) (.inl p) = z (.inl p) := rfl
theorem appendPreparationCircuit_old {R : Type*} [Ring R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (z : BasisPreparationInput L es h → R)
    (M : BasisMomentIndex es h × Fin L → R) (j : Fin h)
    (γ : BasisMomentIndex es j.val × Fin L) :
    (appendPreparationCircuit L es h).eval (Sum.elim z M) (.inr ⟨j.castSucc, γ⟩) =
      z (.inr ⟨j, γ⟩) := by
  simp [appendPreparationCircuit, appendPreparationSelect, j.isLt]
theorem appendPreparationCircuit_new {R : Type*} [Ring R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (z : BasisPreparationInput L es h → R)
    (M : BasisMomentIndex es h × Fin L → R) (γ : BasisMomentIndex es h × Fin L) :
    (appendPreparationCircuit L es h).eval (Sum.elim z M) (.inr ⟨Fin.last h, γ⟩) = M γ := by
  simp [appendPreparationCircuit, appendPreparationSelect]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree.PolynomialArithmetic
variable {R : Type*} [CommRing R]
def preparationModulus (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) : Fin (2 ^ es.sum) → R :=
  fun i => z (.inl (.inl i))
noncomputable def preparationTargets (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) : Fin es.length → R[X] :=
  fun i => vectorPolynomial (2 ^ es.sum) (fun j => z (.inl (.inr (i, j))))
def PreparationCorrect (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) : Prop :=
  ∀ j : Fin h, ∀ γ : BasisMomentIndex es j.val,
    toTruncated (fun t => z (.inr ⟨j, (γ, t)⟩)) =
      basisMomentData L es j.val (preparationModulus L es h z)
        (preparationTargets L es h z) γ
theorem preparationModulus_append (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) (M : BasisMomentIndex es h × Fin L → R) :
    preparationModulus L es (h + 1)
      ((appendPreparationCircuit L es h).eval (Sum.elim z M)) =
        preparationModulus L es h z := rfl
theorem preparationTargets_append (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) (M : BasisMomentIndex es h × Fin L → R) :
    preparationTargets L es (h + 1)
      ((appendPreparationCircuit L es h).eval (Sum.elim z M)) =
        preparationTargets L es h z := rfl
theorem PreparationCorrect.append (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) (M : BasisMomentIndex es h × Fin L → R)
    (hold : PreparationCorrect L es h z)
    (hnew : ∀ γ, toTruncated (fun t => M (γ, t)) =
      basisMomentData L es h (preparationModulus L es h z) (preparationTargets L es h z) γ) :
    PreparationCorrect L es (h + 1)
      ((appendPreparationCircuit L es h).eval (Sum.elim z M)) := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · intro γ
    simpa only [Fin.val_last, appendPreparationCircuit_new, preparationModulus_append,
      preparationTargets_append] using hnew γ
  · intro γ
    simpa only [Fin.val_castSucc, appendPreparationCircuit_old, preparationModulus_append,
      preparationTargets_append] using hold i γ
theorem PreparationCorrect.previous (L : ℕ) (es : List ℕ) (h : ℕ)
    (z : BasisPreparationInput L es h → R) (hz : PreparationCorrect L es h z)
    (j : ℕ) (hj : j < es.sum) (hjh : j < h) (γ : BasisMomentIndex es j) :
    toTruncated (fun t => (previousEvaluationDataCircuit L es h).eval z
      (.inr ⟨⟨j, hj⟩, (γ, t)⟩)) =
        basisMomentData L es j (preparationModulus L es h z) (preparationTargets L es h z) γ := by
  simpa only [previousEvaluationDataCircuit_old L es h z ⟨j, hj⟩ hjh] using hz ⟨j, hjh⟩ γ
end AlmostLinear
end


