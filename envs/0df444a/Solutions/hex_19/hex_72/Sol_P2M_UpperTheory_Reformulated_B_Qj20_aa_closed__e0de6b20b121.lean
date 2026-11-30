-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_Qj20_aa_closed__e0de6b20b121
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:03.407236+00:00
-- url     : https://prove2.me/submissions/ef0270ef-6461-4258-be6a-c8530e34d5c7

import Mathlib
import Definitions.hex_3a.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContDiffHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
section helpers
namespace UpperTheory.Reformulated.B.Qj20
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem Hpk_herm (k r : ℕ) : (Hpk k r).conjTranspose = Hpk k r := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Hpk, Fin.ext_iff]
  split_ifs <;> first | omega | simp
private theorem Hpk_sq (k r : ℕ) : Hpk k r * Hpk k r = 1 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.mul_apply]
  obtain ⟨s, hs⟩ : ∃ s : Fin (2 * r + k + 1),
      (s : ℕ) = if r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + k then (i : ℕ) else 2 * r + k - i :=
    ⟨⟨if r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + k then (i : ℕ) else 2 * r + k - i,
      by split_ifs <;> omega⟩, rfl⟩
  rw [Finset.sum_eq_single s]
  · simp only [Hpk, Matrix.one_apply, Fin.ext_iff]
    split_ifs at hs <;> split_ifs <;> first | omega | simp
  · intro b _ hb
    have hb' : (b : ℕ) ≠ s := fun h => hb (Fin.ext h)
    have h0 : Hpk k r i b = 0 := by
      simp only [Hpk, Fin.ext_iff]
      split_ifs at hs <;> split_ifs <;> first | omega | rfl
    rw [h0, zero_mul]
  · simp
private theorem Hpk_inv (k r : ℕ) : (Hpk k r)⁻¹ = Hpk k r :=
  Matrix.inv_eq_right_inv (Hpk_sq k r)
private theorem inLie_hpart1 (k r : ℕ) (Z : Mat k r) : inLie k r (hpart1 (Hpk k r) Z) := by
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [inLie, hpart1, Hpk_inv, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Hpk_herm, h2,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Hpk_sq,
    Matrix.mul_one]
  rw [← Matrix.mul_assoc (Hpk k r) (Hpk k r), Hpk_sq, Matrix.one_mul, ← smul_add]
  simp
private theorem inLie_hpart2 (k r : ℕ) (Z : Mat k r) : inLie k r (hpart2 (Hpk k r) Z) := by
  have h2 : star (1 / (2 * Complex.I) : ℂ) = -(1 / (2 * Complex.I)) := by
    simp
  simp only [inLie, hpart2, Hpk_inv, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Hpk_herm, h2,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Hpk_sq,
    Matrix.mul_one]
  rw [← Matrix.mul_assoc (Hpk k r) (Hpk k r), Hpk_sq, Matrix.one_mul, neg_smul,
    add_comm (Hpk k r * Z), neg_add_cancel]
private theorem contDiff_entry {n : ℕ} (i j : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g : Matrix (Fin n) (Fin n) ℂ => g i j) :=
  contDiff_apply_apply ℝ ℂ i j
private theorem contDiff_cst {n : ℕ} (c : ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Matrix (Fin n) (Fin n) ℂ => c) :=
  contDiff_const
private theorem contDiff_herm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun g : Matrix (Fin n) (Fin n) ℂ => herm H (g.mulVec v) w) := by
  simp only [herm, dotProduct, Matrix.mulVec]
  refine ContDiff.sum fun a _ => contDiff_const.mul ?_
  refine ContDiff.sum fun b _ => contDiff_const.mul ?_
  exact ContDiff.sum fun c _ => (contDiff_entry b c).mul contDiff_const
private theorem contDiff_det {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℂ → Fin m → Fin m → ℂ)
    (hA : ∀ a l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g => A g a l)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun g => (Matrix.of (A g)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun l _ => hA _ _)
private theorem closed_sum {X E ι : Type*} [AddCommMonoid E] (P : (X → E) → Prop)
    (hadd : ∀ f₁ f₂, P f₁ → P f₂ → P fun x => f₁ x + f₂ x) (h0 : P fun _ => 0)
    (s : Finset ι) (F : ι → X → E) (hF : ∀ i, P (F i)) : P fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hadd _ _ (hF a) ih
private theorem closed_foldr {Y : Type*} (P : Y → Prop) (f : Y) (hf : P f) (L : List (Y → Y))
    (hL : ∀ T ∈ L, ∀ y, P y → P (T y)) : P (L.foldr (fun T h => T h) f) := by
  induction L with
  | nil => exact hf
  | cons T L ih =>
    exact hL T (List.mem_cons_self ..) _ (ih fun S hS => hL S (List.mem_cons_of_mem _ hS))
end UpperTheory.Reformulated.B.Qj20
end helpers
end

set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qj20.aa_closed
theorem _root_.solution.{u_1} :
    ∀ {k r : Nat} {E : Type u_1} [inst : NormedAddCommGroup E]
      [inst_1 : @NormedSpace Complex E Complex.instNormedField (@NormedAddCommGroup.toSeminormedAddCommGroup E inst)]
      (P : (UpperTheory.Reformulated.B.Qj20.Mat k r → E) → Prop),
      (∀ (X : UpperTheory.Reformulated.B.Qj20.Mat k r) (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
          UpperTheory.Reformulated.B.Qj20.inLie k r X →
            P f →
              P
                (@UpperTheory.Reformulated.B.Qj20.RdV
                  (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                      (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                        (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                      k)
                    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
                  E inst inst_1 X f)) →
        (∀ (f₁ f₂ : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
            P f₁ →
              P f₂ →
                P fun (x : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
                  @HAdd.hAdd E E E
                    (@instHAdd E
                      (@AddCommMagma.toAdd E
                        (@AddCommSemigroup.toAddCommMagma E
                          (@AddCommMonoid.toAddCommSemigroup E
                            (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))))))
                    (f₁ x) (f₂ x)) →
          (∀ (φ : UpperTheory.Reformulated.B.Qj20.Mat k r → Complex),
              @ContDiff Real (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField)
                  (UpperTheory.Reformulated.B.Qj20.Mat k r)
                  (@Matrix.normedAddCommGroup
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex.instNormedAddCommGroup)
                  (@Matrix.normedSpace Real
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    Complex
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (Fin.fintype
                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat)
                          (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat)
                            (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) r)
                          k)
                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                    (@NontriviallyNormedField.toNormedField Real
                      (@DenselyNormedField.toNontriviallyNormedField Real Real.denselyNormedField))
                    (@NormedAddCommGroup.toSeminormedAddCommGroup Complex Complex.instNormedAddCommGroup)
                    (@InnerProductSpace.toNormedSpace Real Complex Real.instRCLike
                      (@NormedAddCommGroup.toSeminormedAddCommGroup Complex Complex.instNormedAddCommGroup)
                      instInnerProductSpaceRealComplex))
                  Complex Complex.instNormedAddCommGroup
                  (@InnerProductSpace.toNormedSpace Real Complex Real.instRCLike
                    (@NormedAddCommGroup.toSeminormedAddCommGroup Complex Complex.instNormedAddCommGroup)
                    instInnerProductSpaceRealComplex)
                  (@WithTop.some ENat (@Top.top ENat instTopENat)) φ →
                ∀ (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
                  P f →
                    P fun (x : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
                      @HSMul.hSMul Complex E E
                        (@instHSMul Complex E
                          (@SMulZeroClass.toSMul Complex E
                            (@AddZero.toZero E
                              (@AddZeroClass.toAddZero E
                                (@AddMonoid.toAddZeroClass E
                                  (@SubNegMonoid.toAddMonoid E
                                    (@AddGroup.toSubNegMonoid E
                                      (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))))
                            (@DistribSMul.toSMulZeroClass Complex E
                              (@AddMonoid.toAddZeroClass E
                                (@SubNegMonoid.toAddMonoid E
                                  (@AddGroup.toSubNegMonoid E
                                    (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst)))))
                              (@DistribMulAction.toDistribSMul Complex E (@Semiring.toMonoid Complex Complex.instSemiring)
                                (@SubNegMonoid.toAddMonoid E
                                  (@AddGroup.toSubNegMonoid E
                                    (@AddCommGroup.toAddGroup E (@NormedAddCommGroup.toAddCommGroup E inst))))
                                (@Module.toDistribMulAction Complex E Complex.instSemiring
                                  (@AddCommGroup.toAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst))
                                  (@NormedSpace.toModule Complex E Complex.instNormedField
                                    (@NormedAddCommGroup.toSeminormedAddCommGroup E inst) inst_1))))))
                        (φ x) (f x)) →
            (P fun (x : UpperTheory.Reformulated.B.Qj20.Mat k r) ↦
                @OfNat.ofNat E (nat_lit 0)
                  (@Zero.toOfNat0 E
                    (@NegZeroClass.toZero E
                      (@SubNegZeroMonoid.toNegZeroClass E
                        (@SubtractionMonoid.toSubNegZeroMonoid E
                          (@SubtractionCommMonoid.toSubtractionMonoid E
                            (@AddCommGroup.toDivisionAddCommMonoid E (@NormedAddCommGroup.toAddCommGroup E inst)))))))) →
              ∀ (m : Nat) (hm : @LE.le Nat instLENat m r) (u : Complex) (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E),
                P f → P (@UpperTheory.Reformulated.B.Qj20.AAop E inst inst_1 k r m hm u f) := by
  intro k r E inst inst_1 P hR hadd hmul h0 m hm u f hf
  have hc : ∀ (c : ℂ) (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E), P f → P fun x => c • f x :=
    fun c f hf => hmul (fun _ => c) (UpperTheory.Reformulated.B.Qj20.contDiff_cst c) f hf
  have hE : ∀ a b (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E), P f →
      P (UpperTheory.Reformulated.B.Qj20.EabH (UpperTheory.Reformulated.B.Qj20.Hpk k r) a b f) := fun a b f hf =>
    hadd _ _ (hR _ f (UpperTheory.Reformulated.B.Qj20.inLie_hpart1 k r _) hf)
      (hc _ _ (hR _ f (UpperTheory.Reformulated.B.Qj20.inLie_hpart2 k r _) hf))
  have hT : ∀ (v : ℂ) a b (f : UpperTheory.Reformulated.B.Qj20.Mat k r → E), P f →
      P (UpperTheory.Reformulated.B.Qj20.Top (UpperTheory.Reformulated.B.Qj20.EabH (UpperTheory.Reformulated.B.Qj20.Hpk k r)) v a b f) := by
    intro v a b f hf
    refine hadd (fun g => if a = b then v • f g else 0) _ ?_ (hE a b f hf)
    by_cases hab : a = b
    · simp only [if_pos hab]
      exact hc v f hf
    · simp only [if_neg hab]
      exact h0
  have hQ : ∀ (a b : Fin m → Fin (2 * r + k + 1)),
      P (UpperTheory.Reformulated.B.Qj20.qminorOp (UpperTheory.Reformulated.B.Qj20.EabH (UpperTheory.Reformulated.B.Qj20.Hpk k r)) a b u f) := by
    intro a b
    unfold UpperTheory.Reformulated.B.Qj20.qminorOp
    rw [Finset.sum_fn]
    refine UpperTheory.Reformulated.B.Qj20.closed_sum P hadd h0 _ _ fun σ => ?_
    refine hc _ _ (UpperTheory.Reformulated.B.Qj20.closed_foldr P f hf _ fun T hTm => ?_)
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hTm
    exact hT _ _ _
  unfold UpperTheory.Reformulated.B.Qj20.AAop
  refine UpperTheory.Reformulated.B.Qj20.closed_sum P hadd h0 _ _ fun c => ?_
  by_cases hcm : StrictMono c
  · simp only [if_pos hcm]
    exact hmul _ (UpperTheory.Reformulated.B.Qj20.contDiff_det _ fun a l => UpperTheory.Reformulated.B.Qj20.contDiff_herm _ _ _) _
      (hQ _ c)
  · simp only [if_neg hcm]
    exact h0
end UpperTheory.Reformulated.B.Qj20.aa_closed
