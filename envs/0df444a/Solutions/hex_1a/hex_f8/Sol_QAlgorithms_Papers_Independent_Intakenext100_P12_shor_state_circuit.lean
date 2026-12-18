-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.shor_state_circuit
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T11:38:06.168418+00:00
-- url     : https://prove2.me/submissions/151baf39-5c76-4026-8dbf-03e8c59f154f

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12

namespace CCZProof
open Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
abbrev B := Fin 3 → Bool
def sign (b : B) : ℂ := if b 0 && b 1 && b 2 then -1 else 1
def flip (k : Fin 3) (b : B) : B := Function.update b k (!(b k))
def coeff (k : Fin 3) (b : B) : ℂ := if ∀ j : Fin 3, j ≠ k → b j = true then -1 else 1

lemma inv (k : Fin 3) (b : B) : flip k (flip k b) = b := by simp [flip]

lemma col (k : Fin 3) (ψ : B → ℂ) (b : B) :
    (shorStabilizer k).mulVec ψ (flip k b) = coeff k b * ψ b := by
  have i : Function.Injective (flip k) := Function.LeftInverse.injective (inv k)
  change (∑ x : B, (if flip k b = flip k x then coeff k x else 0) * ψ x) = _
  simp [i.eq_iff]

lemma bits (b : B) : ∃ x y z : Bool, b = ![x,y,z] := by
  refine ⟨b 0,b 1,b 2,?_⟩
  funext i; fin_cases i <;> rfl

lemma sc (k : Fin 3) (b : B) : sign (flip k b) = coeff k b * sign b := by
  let t (a : B) := a 0 && a 1 && a 2
  let u (a : B) := decide (∀ j : Fin 3, j ≠ k → a j = true)
  have id : t (flip k b) = xor (u b) (t b) := by
    unfold t u
    obtain ⟨x,y,z,rfl⟩ := bits b
    fin_cases k <;> cases x <;> cases y <;> cases z <;> decide
  have eq : coeff k b = if u b then -1 else 1 := by simp [u,coeff]
  rw [eq]
  change (if t (flip k b) then (-1:ℂ) else 1) = _ * (if t b then -1 else 1)
  rw [id]
  cases u b <;> cases t b <;> simp

lemma fixed (k : Fin 3) : (shorStabilizer k).mulVec shorState = shorState := by
  funext x
  obtain ⟨b,rfl⟩ := (show Function.Surjective (flip k) from fun y => ⟨_,inv k y⟩) x
  rw [col]
  change _ * (sign b / _) = sign (flip k b) / _
  rw [sc,mul_div_assoc]

lemma unique (ψ : B → ℂ) (h : ∀ k, (shorStabilizer k).mulVec ψ = ψ) :
    ∃ c : ℂ, ψ = c • shorState := by
  let g := fun b => sign b * ψ b
  have hf (k : Fin 3) (b : B) : g (flip k b) = g b := by
    have e := col k ψ b
    rw [h] at e
    unfold g
    rw [sc,e]
    unfold coeff
    split <;> ring
  have hz (k : Fin 3) (b : B) : g (Function.update b k false) = g b := by
    cases e : b k
    · rw [← e,Function.update_eq_self]
    · simpa [flip,e] using hf k b
  let z : B := fun _ => false
  refine ⟨g z * (√8:ℂ),?_⟩
  funext b
  have eg : g z = g b := by
    have eq : z = Function.update (Function.update (Function.update b 0 false) 1 false) 2 false := by
      funext j; fin_cases j <;> rfl
    rw [eq,hz,hz,hz]
  change ψ b = g z * (√8:ℂ) * (sign b / (√8:ℂ))
  rw [eg]
  have hp : (√8:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold g sign
  split <;> field_simp

def step : ShorGate → B × ℤ → B × ℤ
  | .cx c t, (b,j) => (Function.update b t (xor (b t) (b c)),j)
  | .phase i t, (b,j) => (b, j + (if i then -1 else 1) * (if b t then 1 else -1))

def phase (j : ℤ) := cisPhase (j * π / 8)
def ket (s : B × ℤ) (a : B) := if a = s.1 then phase s.2 else 0

lemma action (g : ShorGate) (s : B × ℤ) : g.matrix.mulVec (ket s) = ket (step g s) := by
  obtain ⟨b,j⟩ := s
  funext a
  cases g with
  | cx c t =>
    simp [mulVec,dotProduct,ket,step,ShorGate.matrix,mul_ite]
    congr 1
  | phase i t =>
    simp only [ShorGate.matrix,mulVec_diagonal,ket,step]
    by_cases he : a = b
    · subst a
      simp only [if_true,phase,cisPhase,← Complex.exp_add,← mul_add,← Complex.ofReal_add]
      congr 3
      cases i <;> cases h : b t <;> norm_num <;> ring
    · simp [he]

lemma run (l : List ShorGate) (A : Matrix B B ℂ) (v : B → ℂ) (s : B × ℤ)
    (hv : A.mulVec v = ket s) :
    (l.foldl (fun M g => g.matrix * M) A).mulVec v =
    ket (l.foldl (fun x g => step g x) s) := by
  induction l generalizing A s with
  | nil => exact hv
  | cons g l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [← mulVec_mulVec,hv,action]

lemma table (b : B) : shorWord.foldl (fun x g => step g x) (b,0) =
    (b,if b 0 && b 1 && b 2 then (7:ℤ) else -1) := by
  obtain ⟨x,y,z,rfl⟩ := bits b
  cases x <;> cases y <;> cases z <;>
    apply Prod.ext <;> first | rfl | (funext i; fin_cases i <;> rfl)

lemma matrix : shorEval shorWord = cisPhase (-π/8) • ccz := by
  have ph : phase 7 = -cisPhase (-π/8) := by
    unfold phase
    rw [show (↑(7:ℤ):ℝ) * π / 8 = -π / 8 + π by push_cast; ring]
    simp [cisPhase,mul_add,Complex.exp_add,mul_comm Complex.I (π:ℂ),Complex.exp_pi_mul_I]
  have ph' : phase (-1) = cisPhase (-π/8) := by simp [phase]
  ext a b
  have h := run shorWord 1 (Pi.single b 1) (b,0) (by
    rw [one_mulVec]
    funext i
    simp [ket,phase,cisPhase,Pi.single_apply])
  rw [table,mulVec_single_one] at h
  change shorEval shorWord a b = _
  have e := congrFun h a
  change shorEval shorWord a b = _ at e
  rw [e]
  simp only [ket,Matrix.smul_apply,smul_eq_mul,ccz,diagonal_apply]
  by_cases hab : a=b
  · subst a
    split_ifs <;> simp [ph,ph']
  · simp [hab]

end CCZProof

theorem solution :
    (∀ k : Fin 3, (shorStabilizer k).mulVec shorState = shorState) ∧
    (∀ psi : (Fin 3 → Bool) → ℂ,
      (∀ k : Fin 3, (shorStabilizer k).mulVec psi = psi) ↔ ∃ c : ℂ, psi = c • shorState) ∧
    shorWord.countP (fun g => match g with | .phase false _ => true | _ => false) = 5 ∧
    shorWord.countP (fun g => match g with | .phase true _ => true | _ => false) = 4 ∧
    shorWord.countP (fun g => match g with | .cx _ _ => true | _ => false) = 8 ∧
    shorEval shorWord = cisPhase (-Real.pi / 8) • ccz ∧
    (∀ b : Fin 3 → Bool,
      (shorEval shorWord).mulVec (fun _ => (Real.sqrt 8 : ℂ)⁻¹) b =
        cisPhase (-Real.pi / 8) *
          (if b 0 && b 1 && b 2 then -1 else 1) / (Real.sqrt 8 : ℂ)) := by
  refine ⟨CCZProof.fixed,?_,by decide,by decide,by decide,CCZProof.matrix,?_⟩
  · intro ψ
    constructor
    · exact CCZProof.unique ψ
    · rintro ⟨c,rfl⟩ k
      rw [Matrix.mulVec_smul,CCZProof.fixed]
  · intro b
    rw [CCZProof.matrix,Matrix.smul_mulVec,Pi.smul_apply,ccz,Matrix.mulVec_diagonal]
    simp [div_eq_mul_inv]

end
