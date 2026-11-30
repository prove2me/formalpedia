-- Prove2me | Definitions.hex_a5.hex_a7.Def_CommutativeRankNC_Approximation_L3_OutA
-- name    : CommutativeRankNC_Approximation_L3_OutA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:20:41.569503+00:00
-- url     : https://prove2.me/theorems/a5a7cddb-40fd-5bb1-9ee0-5a2c52f2c4db
-- title:
--   Output encoding component (part 1)
-- statement:
--   The component that writes the final integer matrix in the self-delimiting output encoding: definitions, suffix-or and reduction trees with their value and depth lemmas, and the first correctness steps (sign/magnitude bits and bit lengths of the entries).
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_3a.hex_a5.Def_CommutativeRankNC_Approximation_L3_CSb
import Definitions.hex_a3.hex_39.Def_CommutativeRankNC_Approximation_L3_CSd
import Definitions.hex_1d.hex_3f.Def_CommutativeRankNC_Approximation_RationalInput
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
def sufOrDims (ME KE : E) : List E := [.add KE (.c 1), ME]
def sufOrBody (t : ℕ) (ME KE : E) (X : E → BRef) : BBody :=
  let r := E.v t
  let i := E.v (t + 1)
  let rm := E.sub r (.c 1)
  let sh := pw2c rm KE
  .ite r (.c 1) (cpy (X i))
    (.ite (.add i sh) ME (.or (.loc t [] [rm, i]) (.loc t [] [rm, .add i sh]))
      (cpy (.loc t [] [rm, i])))
def sufOr (t : ℕ) (ME KE : E) (X : E → BRef) : Block :=
  .leaf (sufOrDims ME KE) (sufOrBody t ME KE X)
def redDims (hE : E) : List E := [.add hE (.c 1), .pow2 hE]
def redBody (t : ℕ) (hE : E) (isAnd : Bool) (S : E → BBody) : BBody :=
  let l := E.v t
  let k := E.v (t + 1)
  let lm := E.sub l (.c 1)
  let k0 : BRef := .loc t [] [lm, .mul (.c 2) k]
  let k1 : BRef := .loc t [] [lm, .add (.mul (.c 2) k) (.c 1)]
  .ite l (.c 1) (S k)
    (.ite k (.div (.pow2 hE) (pw2c l hE))
      (if isAnd then .and k0 k1 else .or k0 k1) (.const isAnd))
def redTree (t : ℕ) (hE : E) (isAnd : Bool) (S : E → BBody) : Block :=
  .leaf (redDims hE) (redBody t hE isAnd S)
def OE (WE : E) : E := .add (.mul (.c 2) WE) (.c 7)
def LoutE (WE : E) : E := .add (.add .N (.c 1)) (.mul (.mul .N .N) (OE WE))
def LoutN (N W : ℕ) : ℕ := N + 1 + N * N * (2 * W + 7)
def rBIN (u w r g i : E) : BRef := .loc 0 [0] [u, w, r, g, i]
def rTH (LE u w i : E) : BRef := .loc 0 [1] [u, w, LE, i]
def rNS (HE j : E) : BRef := .loc 0 [2] [HE, j]
def rMS (u w g i : E) : BRef := .loc 0 [3] [u, w, g, i]
def rST (HE u w p b : E) : BRef := .loc 0 [4] [u, w, HE, .c 1, .c 0, .add (.c 8) p, b]
def rSB (LE u w i : E) : BRef := .loc 0 [5] [u, w, .add LE (.c 1), .c 3, i]
def rONE (LE u w j : E) : BRef := .loc 0 [6] [u, w, j, LE, .c 0]
def miscBody (WE LE HE : E) : BBody :=
  let u := E.v 1
  let w := E.v 2
  let g := E.v 3
  let i := E.v 4
  let me : ℕ → E → BRef := fun gg ii => .loc 3 [] [.c gg, ii]
  let T : E → BRef := fun q => rTH LE u w q
  let q := E.div (E.sub i (.c 1)) (.c 2)
  .ite g (.c 1) (.and (rNS HE (.add u (.c 1))) (rNS HE (.add w (.c 1)))) <|
  .ite g (.c 2) (.ite i WE (.not (T i)) (.const true)) <|
  .ite g (.c 3)
    (.ite i (.c 1) (.const false) <|
      .ite i (.c 2) (cpy (me 1 (.c 0))) <|
      .ite (.sub i (.c 2)) WE (.and (me 1 (.sub i (.c 1))) (T (.sub i (.c 2)))) (.const false)) <|
  .ite g (.c 4)
    (.ite i (.c 1) (cpy (rBIN u w (.add LE (.c 1)) (.c 3) (.sub WE (.c 1)))) <|
      .ite q WE
        (.ite (.mod i (.c 2)) (.c 1)
          (.or (rBIN u w (.add (.mul (.c 2) LE) (.c 2)) (.c 4) q) (me 2 q))
          (.or (T q) (me 2 q)))
        (cpy (me 2 q))) <|
  .ite g (.c 5) (.and (me 0 (.c 0)) (me 3 i)) <|
  .ite i WE (.and (me 0 (.c 0)) (T i)) (.const false)
def miscDims (WE : E) : List E := [.c 6, OE WE]
def startS (WE HE : E) (nOne : E → BRef) : E → E → E → BBody := fun k p b =>
  let u := E.v 1
  let w := E.v 2
  let W1 := E.add WE (.c 1)
  let NN1 := E.mul (.mul .N .N) W1
  let e' := E.div k W1
  let i' := E.mod k W1
  let u' := E.div e' .N
  let v' := E.mod e' .N
  let lexc := E.add (.mul u .N) w
  let j := E.sub k NN1
  .ite p (.c 1)
    (.ite k NN1
      (.ite i' WE
        (.ite b (.c 1) (.const false)
          (.ite b (.c 2) (.ite e' lexc (cpy (rMS u' v' (.c 5) i')) (.const false)) (.const false)))
        (.ite b (.c 3) (.ite e' lexc (cpy (rMS u' v' (.c 0) (.c 0))) (.const false))
          (.const false)))
      (.ite j (.add .N (.c 1))
        (.ite (.c 0) (.mod (.div (.add j (.c 1)) (pw2c b HE)) (.c 2)) (cpy (nOne j))
          (.const false))
        (.const false)))
    (.const false)
def oneS (WE LE HE : E) : E → BBody := fun k =>
  .ite k WE
    (.ite (.c 0) (.mod (.div (.v 3) (pw2c k HE)) (.c 2))
      (cpy (rSB LE (.v 1) (.v 2) k)) (.not (rSB LE (.v 1) (.v 2) k)))
    (.const true)
def ortS (WE LE : E) : E → BBody := fun k =>
  let o := E.mod k (OE WE)
  let e := E.div k (OE WE)
  let u' := E.div e .N
  let v' := E.mod e .N
  .ite k (.mul (.mul .N .N) (OE WE))
    (.ite (.v 1) o (.const false)
      (.and (rONE LE u' v' (.sub (.v 1) o)) (rMS u' v' (.c 4) o)))
    (.const false)
def outRoot (WE LE HE : E) (nOne : E → BRef) (Y : E → E → E → E → BRef) : Block :=
  .seq [
    .loop .N (.loop .N (csBin 3 LE WE (fun p b => Y (.v 1) (.v 2) p b))),
    .loop .N (.loop .N (sufOr 3 WE LE
      (fun i => rBIN (.v 1) (.v 2) (.add (.mul (.c 2) LE) (.c 2)) (.c 4) i))),
    sufOr 1 (.add .N (.c 1)) HE nOne,
    .loop .N (.loop .N (.leaf (miscDims WE) (miscBody WE LE HE))),
    .loop .N (.loop .N (csSum 3 HE WE (startS WE HE nOne))),
    .loop .N (.loop .N (csBin 3 LE WE (fun p b => rST HE (.v 1) (.v 2) p b))),
    .loop .N (.loop .N (.loop (LoutE WE) (redTree 4 LE true (oneS WE LE HE)))),
    .loop (LoutE WE) (redTree 2 HE false (ortS WE LE))]
def outR : ℕ := 8
def outBody (self : ℕ) (HE : E) : BBody :=
  let ort : BRef := .ext self (padE outR [.c 7, .v 0, HE, .c 0])
  .ite (.v 0) .N (.or (.ext self (padE outR [.c 2, HE, .add (.v 0) (.c 1)])) ort) (cpy ort)
def outDecl (self : ℕ) (WE HE : E) : Decl :=
  (Block.leaf [LoutE WE] (outBody self HE)).compile (self + 1)
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace CS
open Blk
theorem lexLt_append_same (z : List ℕ) :
    ∀ (a b : List ℕ), a.length = b.length → lexLt a b → lexLt (a ++ z) (b ++ z)
  | [], [], _, h => by simp [lexLt] at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    simp only [lexLt, List.cons_append] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨by trivial, lexLt_append_same z xs ys (by simpa using hl) h⟩
theorem lexLt_prefix (p : List ℕ) {a b : List ℕ} (h : lexLt a b) : lexLt (p ++ a) (p ++ b) := by
  induction p with
  | nil => simpa using h
  | cons x xs ih => simp only [List.cons_append, lexLt]; exact Or.inr ⟨by trivial, ih⟩
theorem lexLt_padN (R : ℕ) (pfx a b : List ℕ) (hl : a.length = b.length) (h : lexLt a b) :
    lexLt (padN R (pfx ++ a)) (padN R (pfx ++ b)) := by
  unfold padN
  have : (pfx ++ a).length = (pfx ++ b).length := by simp [hl]
  rw [this, List.append_assoc, List.append_assoc]
  exact lexLt_prefix pfx (lexLt_append_same _ a b hl h)
section
variable {P : Prog} {N self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {dims : List E} {body : BBody}
theorem LeafEnv.oe_g0 (env : LeafEnv P N self ctx R t pfx dims body) (a : ℕ) (l : List ℕ) :
    (padN R (pfx ++ a :: l)).getD t 0 = a := by
  have := padN_getD_add R pfx (a :: l) 0
  rw [← env.len]; simpa using this
theorem LeafEnv.oe_g1 (env : LeafEnv P N self ctx R t pfx dims body) (a b : ℕ) (l : List ℕ) :
    (padN R (pfx ++ a :: b :: l)).getD (t + 1) 0 = b := by
  have := padN_getD_add R pfx (a :: b :: l) 1
  rw [← env.len]; simpa using this
theorem LeafEnv.oe_ev0 (env : LeafEnv P N self ctx R t pfx dims body) (a : ℕ) (l : List ℕ) :
    (E.v t).eval N (padN R (pfx ++ a :: l)) = a := by
  have := padN_getD_add R pfx (a :: l) 0
  simp only [E.eval]; rw [← env.len]; simpa using this
theorem LeafEnv.oe_ev1 (env : LeafEnv P N self ctx R t pfx dims body) (a b : ℕ) (l : List ℕ) :
    (E.v (t + 1)).eval N (padN R (pfx ++ a :: b :: l)) = b := by
  have := padN_getD_add R pfx (a :: b :: l) 1
  simp only [E.eval]; rw [← env.len]; simpa using this
theorem LeafEnv.oe_ev_add (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (j : ℕ) :
    (E.v (t + j)).eval N (padN R (pfx ++ dq)) = dq.getD j 0 := by
  simp only [E.eval]; rw [← env.len]; exact padN_getD_add R pfx dq j
theorem LeafEnv.oe_ev_pre (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (i : ℕ)
    (hi : i < t) : (E.v i).eval N (padN R (pfx ++ dq)) = pfx.getD i 0 := by
  simp only [E.eval]; exact padN_getD_lt R pfx dq i (env.len ▸ hi)
theorem LeafEnv.oe_range_map (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) :
    (List.range t).map (fun i => (padN R (pfx ++ dq)).getD i 0) = pfx := by
  apply List.ext_getElem
  · simp [env.len]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [padN_getD_lt R pfx dq i h2]
    simp [List.getD, List.getElem?_eq_getElem h2]
theorem LeafEnv.oe_locT (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (d : List E) :
    locTarget ctx R N (padN R (pfx ++ dq)) t [] d =
      some (padN R (pfx ++ d.map (E.eval N (padN R (pfx ++ dq))))) := by
  simp only [locTarget, env.find, walk]
  rw [env.oe_range_map]
theorem LeafEnv.oe_rok (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (d : List E)
    (hin : List.Forall₂ (· < ·) (d.map (E.eval N (padN R (pfx ++ dq)))) (dims.map (E.eval N [])))
    (hlen : d.length = dq.length) (hlt : lexLt (d.map (E.eval N (padN R (pfx ++ dq)))) dq) :
    ROk P N self ctx R (padN R (pfx ++ dq)) (.loc t [] d) :=
  ⟨_, env.oe_locT dq d, env.inr _ hin, lexLt_padN R pfx _ _ (by simp [hlen]) hlt⟩
theorem LeafEnv.oe_refd (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (d : List E) :
    refD P N self ctx R (padN R (pfx ++ dq)) (.loc t [] d) =
      dep P N self (padN R (pfx ++ d.map (E.eval N (padN R (pfx ++ dq))))) := by
  simp only [refD, env.oe_locT]
end
theorem LeafEnv.oe_refv {P : Prog} {x : List Bool} {self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ}
    {pfx : List ℕ} {dims : List E} {body : BBody}
    (env : LeafEnv P x.length self ctx R t pfx dims body) (dq : List ℕ) (d : List E) :
    refV P x self ctx R (padN R (pfx ++ dq)) (.loc t [] d) =
      val P x self (padN R (pfx ++ d.map (E.eval x.length (padN R (pfx ++ dq))))) := by
  simp only [refV, env.oe_locT]
theorem pw2c_eval (N : ℕ) (σ : List ℕ) (a cap : E) :
    (pw2c a cap).eval N σ = 2 ^ (if a.eval N σ < cap.eval N σ then a.eval N σ else cap.eval N σ) := by
  simp [pw2c, E.eval]
end CS
namespace Out
open Blk CS
theorem sufOr_split (xb : ℕ → Bool) (M i s : ℕ) :
    (decide (∃ j ∈ Finset.Ico i (min M (i + s)), xb j = true) ||
      decide (∃ j ∈ Finset.Ico (i + s) (min M (i + s + s)), xb j = true)) =
      decide (∃ j ∈ Finset.Ico i (min M (i + (2:ℕ) * s)), xb j = true) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_Ico]
  constructor
  · rintro (⟨j, ⟨h1, h2⟩, h3⟩ | ⟨j, ⟨h1, h2⟩, h3⟩)
    · exact ⟨j, ⟨h1, by omega⟩, h3⟩
    · exact ⟨j, ⟨by omega, by omega⟩, h3⟩
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩
    by_cases hj : j < i + s
    · exact Or.inl ⟨j, ⟨h1, by omega⟩, h3⟩
    · exact Or.inr ⟨j, ⟨by omega, by omega⟩, h3⟩
theorem sufOr_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (ME KE : E) (X : E → BRef) (M K : ℕ)
    (hM : ∀ σ, ME.eval x.length σ = M) (hK : ∀ σ, KE.eval x.length σ = K) (hMK : M ≤ 2 ^ K)
    (env : LeafEnv P x.length self ctx R t pfx (sufOrDims ME KE) (sufOrBody t ME KE X))
    (xb : ℕ → Bool)
    (hX : ∀ i < M, ROk P x.length self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) ∧
      refV P x self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) = xb i) :
    ∀ i < M, val P x self (padN R (pfx ++ [K, i])) =
      decide (∃ j ∈ Finset.Ico i M, xb j = true) := by
  have key : ∀ r, r ≤ K → ∀ i < M, val P x self (padN R (pfx ++ [r, i])) =
      decide (∃ j ∈ Finset.Ico i (min M (i + (2:ℕ) ^ r)), xb j = true) := by
    intro r
    induction r with
    | zero =>
      intro _ i hi
      have hdq : List.Forall₂ (· < ·) [0, i] ((sufOrDims ME KE).map (E.eval x.length [])) := by
        simp [sufOrDims, E.eval, hK, hM, hi]
      have g0 := env.oe_g0 0 [i]
      rw [env.hval x rfl [0, i] hdq ?ok0]
      · simp only [sufOrBody, bv, cpy, E.eval, g0, (hX i hi).2, Nat.zero_lt_one, if_true,
          Bool.or_self]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Finset.mem_Ico, pow_zero]
        constructor
        · intro h; exact ⟨i, ⟨le_refl _, by omega⟩, h⟩
        · rintro ⟨j, ⟨h1, h2⟩, h3⟩; obtain rfl : j = i := by omega
          exact h3
      · simp only [sufOrBody, BOk, cpy, E.eval, g0, Nat.zero_lt_one, if_true]
        exact ⟨(hX i hi).1, (hX i hi).1⟩
    | succ r ih =>
      intro hr i hi
      have hdq : List.Forall₂ (· < ·) [r + 1, i] ((sufOrDims ME KE).map (E.eval x.length [])) := by
        simp [sufOrDims, E.eval, hK, hM, hi]; omega
      have g0 := env.oe_g0 (r + 1) [i]
      have g1 := env.oe_g1 (r + 1) i []
      have hsh : (pw2c (E.sub (E.v t) (E.c 1)) KE).eval x.length (padN R (pfx ++ [r + 1, i])) =
          2 ^ r := by
        rw [pw2c_eval]; simp only [E.eval, g0, hK]
        rw [if_pos (by omega)]; simp
      have hin1 : List.Forall₂ (· < ·) [r, i] ((sufOrDims ME KE).map (E.eval x.length [])) := by
        simp [sufOrDims, E.eval, hK, hM, hi]; omega
      have hok1 : ROk P x.length self ctx R (padN R (pfx ++ [r + 1, i]))
          (.loc t [] [E.sub (E.v t) (E.c 1), E.v (t + 1)]) := by
        apply env.oe_rok
        · simp only [List.map, E.eval, g0, g1, Nat.add_sub_cancel]; exact hin1
        · rfl
        · simp only [List.map, E.eval, g0, g1, Nat.add_sub_cancel, lexLt]; exact Or.inl (by omega)
      have hv1 : refV P x self ctx R (padN R (pfx ++ [r + 1, i]))
          (.loc t [] [E.sub (E.v t) (E.c 1), E.v (t + 1)]) =
          decide (∃ j ∈ Finset.Ico i (min M (i + (2:ℕ) ^ r)), xb j = true) := by
        rw [env.oe_refv]; simp only [List.map, E.eval, g0, g1, Nat.add_sub_cancel]
        exact ih (by omega) i hi
      have hcond : (E.add (E.v (t + 1)) (pw2c (E.sub (E.v t) (E.c 1)) KE)).eval x.length
          (padN R (pfx ++ [r + 1, i])) = i + 2 ^ r := by
        simp only [E.eval]; rw [hsh, g1]
      have hl : ¬ (E.v t).eval x.length (padN R (pfx ++ [r + 1, i])) <
          (E.c 1).eval x.length (padN R (pfx ++ [r + 1, i])) := by
        simp only [E.eval, g0]; omega
      have hMe : ME.eval x.length (padN R (pfx ++ [r + 1, i])) = M := hM _
      rw [env.hval x rfl [r + 1, i] hdq ?ok1]
      · simp only [sufOrBody, bv]
        rw [if_neg hl]
        by_cases hc : i + 2 ^ r < M
        · have hv2 : refV P x self ctx R (padN R (pfx ++ [r + 1, i]))
              (.loc t [] [E.sub (E.v t) (E.c 1), E.add (E.v (t + 1))
                (pw2c (E.sub (E.v t) (E.c 1)) KE)]) =
              decide (∃ j ∈ Finset.Ico (i + 2 ^ r) (min M (i + (2:ℕ) ^ r + (2:ℕ) ^ r)),
                xb j = true) := by
            rw [env.oe_refv]; simp only [List.map]
            rw [hcond]; simp only [E.eval, g0, Nat.add_sub_cancel]
            have := ih (by omega) (i + 2 ^ r) hc
            rw [this]
          rw [if_pos (by rw [hcond, hMe]; exact hc)]
          simp only [bv, hv1, hv2]
          rw [sufOr_split, pow_succ, mul_comm]
        · rw [if_neg (by rw [hcond, hMe]; exact hc)]
          simp only [bv, cpy, hv1, Bool.or_self]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Finset.mem_Ico]
          rw [pow_succ]
          constructor
          · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, ⟨h1, by omega⟩, h3⟩
          · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, ⟨h1, by omega⟩, h3⟩
      · simp only [sufOrBody, BOk]
        rw [if_neg hl]
        by_cases hc : i + 2 ^ r < M
        · rw [if_pos (by rw [hcond, hMe]; exact hc)]
          refine ⟨hok1, ?_⟩
          apply env.oe_rok
          · simp only [List.map]; rw [hcond]
            simp only [E.eval, g0, Nat.add_sub_cancel]
            simp [sufOrDims, E.eval, hK, hM, hc]; omega
          · rfl
          · simp only [List.map]; rw [hcond]; simp only [E.eval, g0, Nat.add_sub_cancel, lexLt]
            exact Or.inl (by omega)
        · rw [if_neg (by rw [hcond, hMe]; exact hc)]
          exact ⟨hok1, hok1⟩
  intro i hi
  rw [key K le_rfl i hi]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, ⟨h1, by omega⟩, h3⟩
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, ⟨h1, by omega⟩, h3⟩
theorem sufOr_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (ME KE : E) (X : E → BRef) (M K : ℕ)
    (hM : ∀ σ, ME.eval N σ = M) (hK : ∀ σ, KE.eval N σ = K)
    (env : LeafEnv P N self ctx R t pfx (sufOrDims ME KE) (sufOrBody t ME KE X)) (D : ℕ)
    (hX : ∀ i < M, ROk P N self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) ∧
      refD P N self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) ≤ D) :
    ∀ i < M, dep P N self (padN R (pfx ++ [K, i])) ≤ D + 1 + K := by
  have key : ∀ r, r ≤ K → ∀ i < M, dep P N self (padN R (pfx ++ [r, i])) ≤ D + 1 + r := by
    intro r
    induction r with
    | zero =>
      intro _ i hi
      have hdq : List.Forall₂ (· < ·) [0, i] ((sufOrDims ME KE).map (E.eval N [])) := by
        simp [sufOrDims, E.eval, hK, hM, hi]
      have g0 := env.oe_g0 0 [i]
      refine le_trans (env.hdep [0, i] hdq ?ok0) ?_
      swap
      · simp only [sufOrBody, bd, cpy, E.eval, g0, Nat.zero_lt_one, if_true, max_self]
        have := (hX i hi).2; omega
      · simp only [sufOrBody, BOk, cpy, E.eval, g0, Nat.zero_lt_one, if_true]
        exact ⟨(hX i hi).1, (hX i hi).1⟩
    | succ r ih =>
      intro hr i hi
      have hdq : List.Forall₂ (· < ·) [r + 1, i] ((sufOrDims ME KE).map (E.eval N [])) := by
        simp [sufOrDims, E.eval, hK, hM, hi]; omega
      have g0 := env.oe_g0 (r + 1) [i]
      have g1 := env.oe_g1 (r + 1) i []
      have hsh : (pw2c (E.sub (E.v t) (E.c 1)) KE).eval N (padN R (pfx ++ [r + 1, i])) =
          2 ^ r := by
        rw [pw2c_eval]; simp only [E.eval, g0, hK]
        rw [if_pos (by omega)]; simp
      have hin1 : List.Forall₂ (· < ·) [r, i] ((sufOrDims ME KE).map (E.eval N [])) := by
        simp [sufOrDims, E.eval, hK, hM, hi]; omega
      have hok1 : ROk P N self ctx R (padN R (pfx ++ [r + 1, i]))
          (.loc t [] [E.sub (E.v t) (E.c 1), E.v (t + 1)]) := by
        apply env.oe_rok
        · simp only [List.map, E.eval, g0, g1, Nat.add_sub_cancel]; exact hin1
        · rfl
        · simp only [List.map, E.eval, g0, g1, Nat.add_sub_cancel, lexLt]; exact Or.inl (by omega)
      have hd1 : refD P N self ctx R (padN R (pfx ++ [r + 1, i]))
          (.loc t [] [E.sub (E.v t) (E.c 1), E.v (t + 1)]) ≤ D + 1 + r := by
        rw [env.oe_refd]; simp only [List.map, E.eval, g0, g1, Nat.add_sub_cancel]
        exact ih (by omega) i hi
      have hcond : (E.add (E.v (t + 1)) (pw2c (E.sub (E.v t) (E.c 1)) KE)).eval N
          (padN R (pfx ++ [r + 1, i])) = i + 2 ^ r := by
        simp only [E.eval]; rw [hsh, g1]
      have hl : ¬ (E.v t).eval N (padN R (pfx ++ [r + 1, i])) <
          (E.c 1).eval N (padN R (pfx ++ [r + 1, i])) := by
        simp only [E.eval, g0]; omega
      have hMe : ME.eval N (padN R (pfx ++ [r + 1, i])) = M := hM _
      refine le_trans (env.hdep [r + 1, i] hdq ?ok1) ?_
      swap
      · simp only [sufOrBody, bd]
        rw [if_neg hl]
        by_cases hc : i + 2 ^ r < M
        · have hd2 : refD P N self ctx R (padN R (pfx ++ [r + 1, i]))
              (.loc t [] [E.sub (E.v t) (E.c 1), E.add (E.v (t + 1))
                (pw2c (E.sub (E.v t) (E.c 1)) KE)]) ≤ D + 1 + r := by
            rw [env.oe_refd]; simp only [List.map]
            rw [hcond]; simp only [E.eval, g0, Nat.add_sub_cancel]
            exact ih (by omega) (i + 2 ^ r) hc
          rw [if_pos (by rw [hcond, hMe]; exact hc)]
          try simp only [bd]
          omega
        · rw [if_neg (by rw [hcond, hMe]; exact hc)]
          simp only [bd, cpy]; omega
      · simp only [sufOrBody, BOk]
        rw [if_neg hl]
        by_cases hc : i + 2 ^ r < M
        · rw [if_pos (by rw [hcond, hMe]; exact hc)]
          refine ⟨hok1, ?_⟩
          apply env.oe_rok
          · simp only [List.map]; rw [hcond]
            simp only [E.eval, g0, Nat.add_sub_cancel]
            simp [sufOrDims, E.eval, hK, hM, hc]; omega
          · rfl
          · simp only [List.map]; rw [hcond]; simp only [E.eval, g0, Nat.add_sub_cancel, lexLt]
            exact Or.inl (by omega)
        · rw [if_neg (by rw [hcond, hMe]; exact hc)]
          exact ⟨hok1, hok1⟩
  intro i hi
  exact key K le_rfl i hi
def RED (sb : ℕ → Bool) (isAnd : Bool) (lo hi : ℕ) : Bool :=
  if isAnd then decide (∀ j ∈ Finset.Ico lo hi, sb j = true)
  else decide (∃ j ∈ Finset.Ico lo hi, sb j = true)
theorem RED_split (sb : ℕ → Bool) (isAnd : Bool) (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (if isAnd then RED sb isAnd a b && RED sb isAnd b c else RED sb isAnd a b || RED sb isAnd b c) =
      RED sb isAnd a c := by
  cases isAnd <;> simp only [RED, Bool.false_eq_true, if_false, if_true] <;>
    rw [Bool.eq_iff_iff] <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_Ico]
  · constructor
    · rintro (⟨j, ⟨h1, h2⟩, h3⟩ | ⟨j, ⟨h1, h2⟩, h3⟩)
      · exact ⟨j, ⟨h1, by omega⟩, h3⟩
      · exact ⟨j, ⟨by omega, h2⟩, h3⟩
    · rintro ⟨j, ⟨h1, h2⟩, h3⟩
      by_cases hj : j < b
      · exact Or.inl ⟨j, ⟨h1, hj⟩, h3⟩
      · exact Or.inr ⟨j, ⟨by omega, h2⟩, h3⟩
  · constructor
    · rintro ⟨h1, h2⟩ j ⟨hj1, hj2⟩
      by_cases hj : j < b
      · exact h1 j ⟨hj1, hj⟩
      · exact h2 j ⟨by omega, hj2⟩
    · intro h
      exact ⟨fun j hj => h j ⟨hj.1, by omega⟩, fun j hj => h j ⟨by omega, hj.2⟩⟩
theorem redTree_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE : E) (isAnd : Bool) (S : E → BBody) (h : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h)
    (env : LeafEnv P x.length self ctx R t pfx (redDims hE) (redBody t hE isAnd S))
    (sb : ℕ → Bool)
    (hS : ∀ k < 2 ^ h, BOk P x.length self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) ∧
      bv P x self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) = sb k) :
    val P x self (padN R (pfx ++ [h, 0])) =
      if isAnd then decide (∀ k < 2 ^ h, sb k = true) else decide (∃ k < 2 ^ h, sb k = true) := by
  have key : ∀ l, l ≤ h → ∀ k < 2 ^ (h - l), val P x self (padN R (pfx ++ [l, k])) =
      RED sb isAnd (k * 2 ^ l) ((k + 1) * 2 ^ l) := by
    intro l
    induction l with
    | zero =>
      intro _ k hk
      have hdq : List.Forall₂ (· < ·) [0, k] ((redDims hE).map (E.eval x.length [])) := by
        simp [redDims, E.eval, hh]; simpa using hk
      have g0 := env.oe_g0 0 [k]
      rw [env.hval x rfl [0, k] hdq ?ok0]
      · simp only [redBody, bv, E.eval, g0, Nat.zero_lt_one, if_true]
        rw [(hS k (by simpa using hk)).2]
        cases isAnd <;> simp only [RED, Bool.false_eq_true, if_false, if_true] <;>
          rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq, Finset.mem_Ico, pow_zero, mul_one]
        · constructor
          · intro h1; exact ⟨k, ⟨le_refl _, by omega⟩, h1⟩
          · rintro ⟨j, ⟨h1, h2⟩, h3⟩; obtain rfl : j = k := by omega
            exact h3
        · constructor
          · intro h1 j hj; obtain rfl : j = k := by omega
            exact h1
          · intro h1; exact h1 k ⟨le_refl _, by omega⟩
      · simp only [redBody, BOk, E.eval, g0, Nat.zero_lt_one, if_true]
        exact (hS k (by simpa using hk)).1
    | succ l ih =>
      intro hl k hk
      have hpow : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by
        rw [← pow_succ']; congr 1; omega
      have hdq : List.Forall₂ (· < ·) [l + 1, k] ((redDims hE).map (E.eval x.length [])) := by
        have : 2 ^ (h - (l + 1)) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [redDims, E.eval, hh]; omega
      have g0 := env.oe_g0 (l + 1) [k]
      have g1 := env.oe_g1 (l + 1) k []
      have hc : (E.v (t + 1)).eval x.length (padN R (pfx ++ [l + 1, k])) <
          (E.div (E.pow2 hE) (pw2c (E.v t) hE)).eval x.length (padN R (pfx ++ [l + 1, k])) := by
        simp only [E.eval, g1]
        rw [pw2c_eval]; simp only [E.eval, g0, hh]
        rw [show (if l + 1 < h then l + 1 else h) = l + 1 by split_ifs <;> omega]
        rw [Nat.pow_div (by omega) (by norm_num)]; exact hk
      have hl0 : ¬ (E.v t).eval x.length (padN R (pfx ++ [l + 1, k])) <
          (E.c 1).eval x.length (padN R (pfx ++ [l + 1, k])) := by
        simp only [E.eval, g0]; omega
      have hin : ∀ c, c < 2 → List.Forall₂ (· < ·) [l, 2 * k + c]
          ((redDims hE).map (E.eval x.length [])) := by
        intro c hc'
        have : 2 ^ (h - l) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [redDims, E.eval, hh]; omega
      have hv : ∀ c, c < 2 → ∀ ek : E, ek.eval x.length (padN R (pfx ++ [l + 1, k])) = 2 * k + c →
          ROk P x.length self ctx R (padN R (pfx ++ [l + 1, k]))
            (.loc t [] [E.sub (E.v t) (E.c 1), ek]) ∧
          refV P x self ctx R (padN R (pfx ++ [l + 1, k]))
            (.loc t [] [E.sub (E.v t) (E.c 1), ek]) =
            RED sb isAnd ((2 * k + c) * 2 ^ l) ((2 * k + c + 1) * 2 ^ l) := by
        intro c hc' ek hek
        constructor
        · apply env.oe_rok
          · simp only [List.map, E.eval, g0, hek, Nat.add_sub_cancel]; exact hin c hc'
          · rfl
          · simp only [List.map, E.eval, g0, hek, Nat.add_sub_cancel, lexLt]
            exact Or.inl (by omega)
        · rw [env.oe_refv]; simp only [List.map, E.eval, g0, hek, Nat.add_sub_cancel]
          exact ih (by omega) _ (by omega)
      have e0 : (E.mul (E.c 2) (E.v (t + 1))).eval x.length (padN R (pfx ++ [l + 1, k])) =
          2 * k + 0 := by simp only [E.eval, g1]; ring
      have e1 : (E.add (E.mul (E.c 2) (E.v (t + 1))) (E.c 1)).eval x.length
          (padN R (pfx ++ [l + 1, k])) = 2 * k + 1 := by simp only [E.eval, g1]
      have hv0 := hv 0 (by norm_num) _ e0
      have hv1 := hv 1 (by norm_num) _ e1
      rw [env.hval x rfl [l + 1, k] hdq ?ok1]
      · simp only [redBody, bv]
        rw [if_neg hl0, if_pos hc]
        have := RED_split sb isAnd (k * 2 ^ (l + 1)) ((2 * k + 1) * 2 ^ l) ((k + 1) * 2 ^ (l + 1))
          (by rw [pow_succ, show (2 * k + 1) * 2 ^ l = k * (2 ^ l * 2) + 2 ^ l by ring]; exact Nat.le_add_right _ _)
          (by rw [pow_succ, show (2 * k + 1) * 2 ^ l = k * (2 ^ l * 2) + 2 ^ l by ring,
                show (k + 1) * (2 ^ l * 2) = k * (2 ^ l * 2) + 2 ^ l * 2 by ring]; exact Nat.add_le_add_left (by omega) _)
        rw [← this]
        have ha : k * 2 ^ (l + 1) = (2 * k + 0) * 2 ^ l := by rw [pow_succ]; ring
        have hb : (k + 1) * 2 ^ (l + 1) = (2 * k + 1 + 1) * 2 ^ l := by rw [pow_succ]; ring
        rw [ha, hb]
        cases isAnd <;> simp only [bv, hv0.2, hv1.2, Bool.false_eq_true, if_false, if_true]
      · simp only [redBody, BOk]
        rw [if_neg hl0, if_pos hc]
        cases isAnd <;> simp only [BOk, Bool.false_eq_true, if_false, if_true] <;>
          exact ⟨hv0.1, hv1.1⟩
  rw [show (if isAnd then decide (∀ k < 2 ^ h, sb k = true) else decide (∃ k < 2 ^ h, sb k = true))
      = RED sb isAnd (0 * 2 ^ h) ((0 + 1) * 2 ^ h) by
    cases isAnd <;> simp [RED]]
  exact key h le_rfl 0 (by simp)
theorem redTree_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE : E) (isAnd : Bool) (S : E → BBody) (h : ℕ)
    (hh : ∀ σ, hE.eval N σ = h)
    (env : LeafEnv P N self ctx R t pfx (redDims hE) (redBody t hE isAnd S)) (D : ℕ)
    (hS : ∀ k < 2 ^ h, BOk P N self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) ∧
      bd P N self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) ≤ D) :
    dep P N self (padN R (pfx ++ [h, 0])) ≤ D + h := by
  have key : ∀ l, l ≤ h → ∀ k < 2 ^ (h - l), dep P N self (padN R (pfx ++ [l, k])) ≤ D + l := by
    intro l
    induction l with
    | zero =>
      intro _ k hk
      have hdq : List.Forall₂ (· < ·) [0, k] ((redDims hE).map (E.eval N [])) := by
        simp [redDims, E.eval, hh]; simpa using hk
      have g0 := env.oe_g0 0 [k]
      refine le_trans (env.hdep [0, k] hdq ?ok0) ?_
      swap
      · simp only [redBody, bd, E.eval, g0, Nat.zero_lt_one, if_true]
        have := (hS k (by simpa using hk)).2; omega
      · simp only [redBody, BOk, E.eval, g0, Nat.zero_lt_one, if_true]
        exact (hS k (by simpa using hk)).1
    | succ l ih =>
      intro hl k hk
      have hdq : List.Forall₂ (· < ·) [l + 1, k] ((redDims hE).map (E.eval N [])) := by
        have : 2 ^ (h - (l + 1)) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [redDims, E.eval, hh]; omega
      have hpow : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by
        rw [← pow_succ']; congr 1; omega
      have g0 := env.oe_g0 (l + 1) [k]
      have g1 := env.oe_g1 (l + 1) k []
      have hc : (E.v (t + 1)).eval N (padN R (pfx ++ [l + 1, k])) <
          (E.div (E.pow2 hE) (pw2c (E.v t) hE)).eval N (padN R (pfx ++ [l + 1, k])) := by
        simp only [E.eval, g1]
        rw [pw2c_eval]; simp only [E.eval, g0, hh]
        rw [show (if l + 1 < h then l + 1 else h) = l + 1 by split_ifs <;> omega]
        rw [Nat.pow_div (by omega) (by norm_num)]; exact hk
      have hl0 : ¬ (E.v t).eval N (padN R (pfx ++ [l + 1, k])) <
          (E.c 1).eval N (padN R (pfx ++ [l + 1, k])) := by
        simp only [E.eval, g0]; omega
      have hin : ∀ c, c < 2 → List.Forall₂ (· < ·) [l, 2 * k + c]
          ((redDims hE).map (E.eval N [])) := by
        intro c hc'
        have : 2 ^ (h - l) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [redDims, E.eval, hh]; omega
      have hv : ∀ c, c < 2 → ∀ ek : E, ek.eval N (padN R (pfx ++ [l + 1, k])) = 2 * k + c →
          ROk P N self ctx R (padN R (pfx ++ [l + 1, k]))
            (.loc t [] [E.sub (E.v t) (E.c 1), ek]) ∧
          refD P N self ctx R (padN R (pfx ++ [l + 1, k]))
            (.loc t [] [E.sub (E.v t) (E.c 1), ek]) ≤ D + l := by
        intro c hc' ek hek
        constructor
        · apply env.oe_rok
          · simp only [List.map, E.eval, g0, hek, Nat.add_sub_cancel]; exact hin c hc'
          · rfl
          · simp only [List.map, E.eval, g0, hek, Nat.add_sub_cancel, lexLt]
            exact Or.inl (by omega)
        · rw [env.oe_refd]; simp only [List.map, E.eval, g0, hek, Nat.add_sub_cancel]
          exact ih (by omega) _ (by omega)
      have e0 : (E.mul (E.c 2) (E.v (t + 1))).eval N (padN R (pfx ++ [l + 1, k])) =
          2 * k + 0 := by simp only [E.eval, g1]; ring
      have e1 : (E.add (E.mul (E.c 2) (E.v (t + 1))) (E.c 1)).eval N
          (padN R (pfx ++ [l + 1, k])) = 2 * k + 1 := by simp only [E.eval, g1]
      have hv0 := hv 0 (by norm_num) _ e0
      have hv1 := hv 1 (by norm_num) _ e1
      refine le_trans (env.hdep [l + 1, k] hdq ?ok1) ?_
      swap
      · simp only [redBody, bd]
        rw [if_neg hl0, if_pos hc]
        cases isAnd <;> simp only [bd, Bool.false_eq_true, if_false, if_true] <;> omega
      · simp only [redBody, BOk]
        rw [if_neg hl0, if_pos hc]
        cases isAnd <;> simp only [BOk, Bool.false_eq_true, if_false, if_true] <;>
          exact ⟨hv0.1, hv1.1⟩
  exact key h le_rfl 0 (by simp)
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Out
open Blk CS
theorem sufOr_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (ME KE : E) (X : E → BRef) (M K : ℕ)
    (hM : ∀ σ, ME.eval x.length σ = M) (hK : ∀ σ, KE.eval x.length σ = K) (hMK : M ≤ 2 ^ K)
    (env : LeafEnv P x.length self ctx R t pfx (sufOrDims ME KE) (sufOrBody t ME KE X))
    (xb : ℕ → Bool)
    (hX : ∀ i < M, ROk P x.length self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) ∧
      refV P x self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) = xb i) :
    ∀ i < M, val P x self (padN R (pfx ++ [K, i])) =
      decide (∃ j ∈ Finset.Ico i M, xb j = true)  :=
  @CommutativeRankNC.Approximation.UC.Out.sufOr_val_proof P x self ctx R t pfx ME KE X M K hM hK hMK env xb hX
theorem sufOr_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (ME KE : E) (X : E → BRef) (M K : ℕ)
    (hM : ∀ σ, ME.eval N σ = M) (hK : ∀ σ, KE.eval N σ = K)
    (env : LeafEnv P N self ctx R t pfx (sufOrDims ME KE) (sufOrBody t ME KE X)) (D : ℕ)
    (hX : ∀ i < M, ROk P N self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) ∧
      refD P N self ctx R (padN R (pfx ++ [0, i])) (X (.v (t + 1))) ≤ D) :
    ∀ i < M, dep P N self (padN R (pfx ++ [K, i])) ≤ D + 1 + K  :=
  @CommutativeRankNC.Approximation.UC.Out.sufOr_dep_proof P N self ctx R t pfx ME KE X M K hM hK env D hX
theorem redTree_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE : E) (isAnd : Bool) (S : E → BBody) (h : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h)
    (env : LeafEnv P x.length self ctx R t pfx (redDims hE) (redBody t hE isAnd S))
    (sb : ℕ → Bool)
    (hS : ∀ k < 2 ^ h, BOk P x.length self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) ∧
      bv P x self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) = sb k) :
    val P x self (padN R (pfx ++ [h, 0])) =
      if isAnd then decide (∀ k < 2 ^ h, sb k = true) else decide (∃ k < 2 ^ h, sb k = true)  :=
  @CommutativeRankNC.Approximation.UC.Out.redTree_val_proof P x self ctx R t pfx hE isAnd S h hh env sb hS
theorem redTree_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE : E) (isAnd : Bool) (S : E → BBody) (h : ℕ)
    (hh : ∀ σ, hE.eval N σ = h)
    (env : LeafEnv P N self ctx R t pfx (redDims hE) (redBody t hE isAnd S)) (D : ℕ)
    (hS : ∀ k < 2 ^ h, BOk P N self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) ∧
      bd P N self ctx R (padN R (pfx ++ [0, k])) (S (.v (t + 1))) ≤ D) :
    dep P N self (padN R (pfx ++ [h, 0])) ≤ D + h  :=
  @CommutativeRankNC.Approximation.UC.Out.redTree_dep_proof P N self ctx R t pfx hE isAnd S h hh env D hS
end CommutativeRankNC.Approximation.UC.Out
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open CS
open QAlgorithms.LocalHamiltonian
theorem bvN_succ (f : ℕ → Bool) (W : ℕ) :
    bvN f (W + 1) = bvN f W + (if f W then 2 ^ W else 0) := by
  simp [bvN, Finset.sum_range_succ]
theorem bvN_lt (f : ℕ → Bool) : ∀ W, bvN f W < 2 ^ W
  | 0 => by simp [bvN]
  | W + 1 => by
    rw [bvN_succ, pow_succ]; have := bvN_lt f W; split_ifs <;> omega
theorem bvN_testBit (f : ℕ → Bool) : ∀ W b, (bvN f W).testBit b = (decide (b < W) && f b)
  | 0, b => by simp [bvN]
  | W + 1, b => by
    rw [bvN_succ]
    have hlt := bvN_lt f W
    by_cases hf : f W = true
    · simp only [hf, if_true]
      rw [Nat.add_comm]
      rcases lt_trichotomy b W with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, bvN_testBit f W b]
        simp [h, show b < W + 1 by omega]
      · rw [Nat.testBit_two_pow_add_eq, bvN_testBit f b b]; simp [hf]
      · rw [Nat.testBit_lt_two_pow]
        · simp; omega
        · calc 2 ^ W + bvN f W < 2 ^ W + 2 ^ W := by omega
            _ = 2 ^ (W + 1) := by ring
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
    · simp only [hf, Bool.false_eq_true, if_false, add_zero]
      rw [bvN_testBit f W b]
      by_cases h : b < W
      · simp [h, show b < W + 1 by omega]
      · by_cases h' : b = W
        · subst h'; simp [hf]
        · simp [h, show ¬ b < W + 1 by omega]
theorem bvN_eq_testBit (f : ℕ → Bool) (W m : ℕ) (h : bvN f W = m) (b : ℕ) (hb : b < W) :
    f b = m.testBit b := by
  rw [← h, bvN_testBit]; simp [hb]
theorem fm_length (l : List Bool) : (l.flatMap fun β => [true, β]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring
theorem fm_getD (l : List Bool) : ∀ q,
    (l.flatMap fun β => [true, β]).getD (2 * q) false = decide (q < l.length) ∧
    (l.flatMap fun β => [true, β]).getD (2 * q + 1) false = l.getD q false := by
  induction l with
  | nil => intro q; simp
  | cons a l ih =>
    intro q
    rcases q with _ | q
    · simp
    · have e1 : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
      have e2 : 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 := by ring
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, e1, e2,
        List.getD_cons_succ, List.length_cons]
      rw [(ih q).1, (ih q).2]
      simp
theorem bits_one' : Nat.bits 1 = [true] := by
  have := Nat.bits_append_bit 0 true (fun _ => rfl)
  simpa using this
theorem encRat_int (z : ℤ) :
    encRat (z : ℚ) = decide (z < 0) :: (((Nat.bits z.natAbs).flatMap fun β => [true, β]) ++
      [false, false, true, true, false, false]) := by
  simp only [encRat, encInt, encBin, Rat.num_intCast, Rat.den_intCast, bits_one']
  split_ifs with h <;> simp [h]
def ebSem (s : Bool) (M o : ℕ) : Bool :=
  if o = 0 then s
  else if o % 2 = 1 then (decide ((o - 1) / 2 < M.size) || decide ((o - 1) / 2 = M.size + 1))
  else (M.testBit ((o - 1) / 2) || decide ((o - 1) / 2 = M.size + 1))
theorem tail6_getD (r : ℕ) :
    [false, false, true, true, false, false].getD (2 * r) false = decide (r = 1) ∧
    [false, false, true, true, false, false].getD (2 * r + 1) false = decide (r = 1) := by
  rcases r with _ | _ | _ | r
  · simp
  · simp
  · simp
  · have e1 : 2 * (r + 1 + 1 + 1) = 2 * r + 6 := by ring
    rw [e1]
    constructor
    · rw [List.getD_eq_default _ _ (by simp)]; simp
    · rw [List.getD_eq_default _ _ (by simp)]; simp
theorem encRat_getD (z : ℤ) (o : ℕ) :
    (encRat (z : ℚ)).getD o false = ebSem (decide (z < 0)) z.natAbs o := by
  rw [encRat_int]
  have hl : (Nat.bits z.natAbs).length = z.natAbs.size := Nat.size_eq_bits_len _
  set M := z.natAbs
  set l := Nat.bits M
  rcases o with _ | o
  · simp [ebSem]
  · rw [List.getD_cons_succ]
    obtain ⟨q, rfl | rfl⟩ : ∃ q, o = 2 * q ∨ o = 2 * q + 1 := ⟨o / 2, by omega⟩
    · have hE : ebSem (decide (z < 0)) M (2 * q + 1) =
          (decide (q < M.size) || decide (q = M.size + 1)) := by
        simp only [ebSem]; rw [if_neg (by omega), if_pos (by omega)]
        rw [show (2 * q + 1 - 1) / 2 = q by omega]
      rw [hE]
      by_cases hq : q < l.length
      · rw [List.getD_append _ _ _ _ (by rw [fm_length]; omega), (fm_getD l q).1]
        simp [hq, ← hl]
      · rw [List.getD_append_right _ _ _ _ (by rw [fm_length]; omega), fm_length]
        rw [show 2 * q - 2 * l.length = 2 * (q - l.length) by omega, (tail6_getD _).1]
        rw [Bool.eq_iff_iff]; simp; omega
    · have hE : ebSem (decide (z < 0)) M (2 * q + 1 + 1) =
          (M.testBit q || decide (q = M.size + 1)) := by
        simp only [ebSem]; rw [if_neg (by omega), if_neg (by omega)]
        rw [show (2 * q + 1 + 1 - 1) / 2 = q by omega]
      rw [hE]
      by_cases hq : q < l.length
      · rw [List.getD_append _ _ _ _ (by rw [fm_length]; omega), (fm_getD l q).2]
        rw [Nat.testBit_eq_inth, ← List.getD_default_eq_getI]
        simp only [Bool.default_bool]
        have : ¬ (q = M.size + 1) := by omega
        simp [this, l]
      · rw [List.getD_append_right _ _ _ _ (by rw [fm_length]; omega), fm_length]
        rw [show 2 * q + 1 - 2 * l.length = 2 * (q - l.length) + 1 by omega, (tail6_getD _).2]
        have : M.testBit q = false := Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))
        rw [this]
        rw [Bool.eq_iff_iff]; simp; omega
theorem encRat_length (z : ℤ) : (encRat (z : ℚ)).length = 2 * z.natAbs.size + 7 := by
  rw [encRat_int]; simp [fm_length, Nat.size_eq_bits_len]; ring
theorem therm_iff (M W i : ℕ) (hM : M < 2 ^ W) :
    (∃ j ∈ Finset.Ico i W, M.testBit j = true) ↔ i < M.size := by
  rw [Nat.lt_size]
  constructor
  · rintro ⟨j, hj, hb⟩
    simp only [Finset.mem_Ico] at hj
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hj.1) (Nat.ge_two_pow_of_testBit hb)
  · intro h
    by_contra hc
    simp only [not_exists, not_and, Finset.mem_Ico, Bool.not_eq_true] at hc
    have : M < 2 ^ i := Nat.lt_pow_two_of_testBit M (fun j hj => by
      by_cases hjW : j < W
      · exact hc j ⟨hj, hjW⟩
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega))))
    omega
theorem size_le_of_lt (M W : ℕ) (hM : M < 2 ^ W) : M.size ≤ W := Nat.size_le.mpr hM
theorem flat_len (g : ℕ → List Bool) : ∀ K,
    ((List.range K).flatMap g).length = ∑ e ∈ Finset.range K, (g e).length
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flat_len g K,
      Finset.sum_range_succ]
    simp
theorem getD_true_lt {l : List Bool} {o : ℕ} (h : l.getD o false = true) : o < l.length := by
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact Bool.false_ne_true h
theorem flat_getD (g : ℕ → List Bool) : ∀ (K j : ℕ),
    ((List.range K).flatMap g).getD j false = true ↔
      ∃ e < K, ∃ o, (∑ e' ∈ Finset.range e, (g e').length) + o = j ∧ (g e).getD o false = true
  | 0, j => by simp
  | K + 1, j => by
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hS : ∀ e, e ≤ K → (∑ e' ∈ Finset.range e, (g e').length) + (g e).length ≤
        ∑ e' ∈ Finset.range (K + 1), (g e').length := by
      intro e he
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    by_cases hj : j < ((List.range K).flatMap g).length
    · rw [List.getD_append _ _ _ _ hj, flat_getD g K j]
      constructor
      · rintro ⟨e, he, o, h1, h2⟩; exact ⟨e, by omega, o, h1, h2⟩
      · rintro ⟨e, he, o, h1, h2⟩
        refine ⟨e, ?_, o, h1, h2⟩
        by_contra hc
        obtain rfl : e = K := by omega
        rw [flat_len] at hj; omega
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [flat_len] at hj ⊢
      constructor
      · intro h
        exact ⟨K, by omega, _, by omega, h⟩
      · rintro ⟨e, he, o, h1, h2⟩
        have ho := getD_true_lt h2
        by_cases heK : e = K
        · subst heK; rw [show j - _ = o by omega]; exact h2
        · exfalso
          have := hS (e + 1) (by omega)
          rw [Finset.sum_range_succ] at this
          have h3 : (∑ e' ∈ Finset.range (e + 1), (g e').length) ≤
              ∑ e' ∈ Finset.range K, (g e').length :=
            Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
          rw [Finset.sum_range_succ] at h3
          omega
theorem flatMap_finRange (n : ℕ) (G : ℕ → List Bool) :
    (List.finRange n).flatMap (fun i : Fin n => G (i : ℕ)) = (List.range n).flatMap G := by
  have h : (List.finRange n).map (fun i : Fin n => (i : ℕ)) = List.range n := by simp
  rw [← h, List.flatMap_map]
theorem flatMap_range_mul (n : ℕ) (G : ℕ → ℕ → List Bool) : ∀ a,
    (List.range a).flatMap (fun i => (List.range n).flatMap (fun j => G i j)) =
      (List.range (a * n)).flatMap (fun e => G (e / n) (e % n))
  | 0 => by simp
  | a + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_mul n G a,
      show (a + 1) * n = a * n + n by ring, List.range_add, List.flatMap_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map]
    apply List.flatMap_congr
    intro j hj
    simp only [List.mem_range] at hj
    have hn : 0 < n := by omega
    rw [show (a * n + j) / n = a by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj]; simp,
        show (a * n + j) % n = j by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]]
theorem encodeEntries_eq (n : ℕ) (F : ℕ → ℕ → ℚ) :
    encodeEntries (fun u v : Fin n => F u v) =
      (List.range (n * n)).flatMap (fun e => encRat (F (e / n) (e % n))) := by
  unfold encodeEntries
  have h1 : ∀ i : Fin n, (List.finRange n).flatMap (fun j : Fin n => encRat (F i j)) =
      (List.range n).flatMap (fun j => encRat (F i j)) := fun i =>
    flatMap_finRange n (fun j => encRat (F i j))
  simp only [h1]
  rw [flatMap_finRange n (fun i => (List.range n).flatMap (fun j => encRat (F i j)))]
  exact flatMap_range_mul n (fun i j => encRat (F i j)) n
theorem sum_range_mul_eq (f : ℕ → ℤ) (b : ℕ) : ∀ a,
    ∑ k ∈ Finset.range (a * b), f k = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j)
  | 0 => by simp
  | a + 1 => by
    rw [show (a + 1) * b = a * b + b by ring, Finset.sum_range_add, sum_range_mul_eq f b a,
      Finset.sum_range_succ]
end Out
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Out
open Blk CS
theorem padN_getD (R : ℕ) (l : List ℕ) (k : ℕ) : (padN R l).getD k 0 = l.getD k 0 := by
  unfold padN
  by_cases hk : k < l.length
  · rw [List.getD_append _ _ _ _ hk]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default l 0 (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
structure Hyp (P : Prog) (x : List Bool) (slf : ℕ) (WE LE HE : E)
    (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H n : ℕ)
    (yb : ℕ → ℕ → ℕ → ℕ → Bool) : Prop where
  fW : ∀ σ, WE.eval x.length σ = W
  fL : ∀ σ, LE.eval x.length σ = L
  fH : ∀ σ, HE.eval x.length σ = H
  fW3 : 3 ≤ W
  fWL : W ≤ 2 ^ L
  fHN : x.length * x.length * (2 * W + 7) + x.length + 1 < 2 ^ H
  fLW : LoutN x.length W < 2 ^ W
  fP : P.decls[slf]? = some ((outRoot WE LE HE nOne Y).compile slf)
  fn : n ≤ x.length
  fnOne : ∀ ctx R σ (e : E), e.eval x.length σ ≤ x.length →
    ROk P x.length slf ctx R σ (nOne e) ∧
    refV P x slf ctx R σ (nOne e) = decide (e.eval x.length σ = n)
  fY : ∀ ctx R σ (eu ev ep eb : E), eu.eval x.length σ < x.length →
    ev.eval x.length σ < x.length → ep.eval x.length σ < 2 → eb.eval x.length σ < W →
    ROk P x.length slf ctx R σ (Y eu ev ep eb) ∧
    refV P x slf ctx R σ (Y eu ev ep eb) =
      yb (eu.eval x.length σ) (ev.eval x.length σ) (ep.eval x.length σ) (eb.eval x.length σ)
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.env0 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [0]) 8 3 [0, u, v]
      (csBinDims LE WE) (csBinBody 3 LE WE (fun p b => Y (.v 1) (.v 2) p b)) :=
  leafEnv_of P x.length self _ h.fP [0] [u, v] [0, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, csBin, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem Hyp.env1 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [1]) 8 3 [1, u, v]
      (sufOrDims WE LE) (sufOrBody 3 WE LE
        (fun i => rBIN (.v 1) (.v 2) (.add (.mul (.c 2) LE) (.c 2)) (.c 4) i)) :=
  leafEnv_of P x.length self _ h.fP [1] [u, v] [1, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, sufOr, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem Hyp.env2 (h : Hyp P x self WE LE HE nOne Y W L H n yb) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [2]) 8 1 [2]
      (sufOrDims (.add .N (.c 1)) HE) (sufOrBody 1 (.add .N (.c 1)) HE nOne) :=
  leafEnv_of P x.length self _ h.fP [2] [] [2] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, sufOr, InRange, InRangeL]; simpa using hdq)
theorem Hyp.env3 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [3]) 8 3 [3, u, v]
      (miscDims WE) (miscBody WE LE HE) :=
  leafEnv_of P x.length self _ h.fP [3] [u, v] [3, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem Hyp.env4 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [4]) 8 3 [4, u, v]
      (csSumDims HE WE) (csSumBody 3 HE (startS WE HE nOne)) :=
  leafEnv_of P x.length self _ h.fP [4] [u, v] [4, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, csSum, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem Hyp.env5 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [5]) 8 3 [5, u, v]
      (csBinDims LE WE) (csBinBody 3 LE WE (fun p b => rST HE (.v 1) (.v 2) p b)) :=
  leafEnv_of P x.length self _ h.fP [5] [u, v] [5, u, v] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, csBin, InRange, InRangeL, E.eval]; exact ⟨hu, hv, hdq⟩)
theorem Hyp.env6 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v j : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hj : j < LoutN x.length W) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [6]) 8 4 [6, u, v, j]
      (redDims LE) (redBody 4 LE true (oneS WE LE HE)) :=
  leafEnv_of P x.length self _ h.fP [6] [u, v, j] [6, u, v, j] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, redTree, InRange, InRangeL, LoutE, OE, E.eval, h.fW]
    exact ⟨hu, hv, by simpa [LoutN, LoutE, OE, E.eval, h.fW] using hj, hdq⟩)
theorem Hyp.env7 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (j : ℕ)
    (hj : j < LoutN x.length W) :
    LeafEnv P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [7]) 8 2 [7, j]
      (redDims HE) (redBody 2 HE false (ortS WE LE)) :=
  leafEnv_of P x.length self _ h.fP [7] [j] [7, j] _ _ rfl rfl rfl (fun dq hdq => by
    simp only [outRoot, redTree, InRange, InRangeL, LoutE, OE, E.eval, h.fW]
    exact ⟨by simpa [LoutN, LoutE, OE, E.eval, h.fW] using hj, hdq⟩)
end
theorem xref_refV (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (root : Block) (c : ℕ) (d : List E) (hctx : ctxFind ctx 0 = some root)
    (hw : walk root [c] d = .c c :: d) :
    refV P x self ctx R σ (.loc 0 [c] d) = val P x self (padN R (c :: d.map (E.eval x.length σ))) := by
  simp [refV, locTarget, hctx, hw, E.eval]
theorem xref_ROk (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (root : Block) (c : ℕ) (d : List E) (hctx : ctxFind ctx 0 = some root)
    (hw : walk root [c] d = .c c :: d)
    (hin : List.Forall₂ (· < ·) (padN R (c :: d.map (E.eval N σ))) ((declAt P self).dimsN N))
    (hlt : lexLt (padN R (c :: d.map (E.eval N σ))) σ) :
    ROk P N self ctx R σ (.loc 0 [c] d) := by
  refine ⟨_, ?_, hin, hlt⟩
  simp [locTarget, hctx, hw, E.eval]
theorem xref_refD (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (root : Block) (c : ℕ) (d : List E) (hctx : ctxFind ctx 0 = some root)
    (hw : walk root [c] d = .c c :: d) :
    refD P N self ctx R σ (.loc 0 [c] d) = dep P N self (padN R (c :: d.map (E.eval N σ))) := by
  simp [refD, locTarget, hctx, hw, E.eval]
theorem lexLt_padN_head (R a b : ℕ) (l l' : List ℕ) (h : a < b) :
    lexLt (padN R (a :: l)) (padN R (b :: l')) := by
  simp only [padN, List.cons_append, List.length_cons, lexLt]; exact Or.inl h
theorem ctx0 (WE LE HE : E) (nOne : E → BRef) (Y : E → E → E → E → BRef) (c : ℕ) :
    ctxFind (pathCtx 0 (outRoot WE LE HE nOne Y) [c]) 0 = some (outRoot WE LE HE nOne Y) := by
  simp [outRoot, pathCtx, ctxFind]
def rv (yb : ℕ → ℕ → ℕ → ℕ → Bool) (W u v : ℕ) : ℕ := csv (yb u v) W % 2 ^ W
def mv (yb : ℕ → ℕ → ℕ → ℕ → Bool) (W u v : ℕ) : ℕ :=
  if 2 ^ W ≤ 2 * rv yb W u v then 2 ^ W - rv yb W u v else rv yb W u v
theorem mv_lt (yb : ℕ → ℕ → ℕ → ℕ → Bool) (W u v : ℕ) : mv yb W u v < 2 ^ W := by
  have : rv yb W u v < 2 ^ W := Nat.mod_lt _ (by positivity)
  unfold mv; split_ifs <;> omega
section
variable {P : Prog} {x : List Bool} {self : ℕ} {WE LE HE : E}
  {nOne : E → BRef} {Y : E → E → E → E → BRef} {W L H n : ℕ}
  {yb : ℕ → ℕ → ℕ → ℕ → Bool}
theorem Hyp.val0 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    (∀ i < W, val P x self (padN 8 [0, u, v, L + 1, 3, i]) = (rv yb W u v).testBit i) ∧
    (∀ i < W, val P x self (padN 8 [0, u, v, 2 * L + 2, 4, i]) = (mv yb W u v).testBit i) := by
  have env := h.env0 u v hu hv
  have hb := csBin_val P x self _ 8 3 [0, u, v] LE WE _ L W h.fL h.fW h.fWL env (yb u v)
    (fun g i p hg hi hp => by
      have := h.fY (pathCtx 0 (outRoot WE LE HE nOne Y) [0]) 8 (padN 8 ([0, u, v] ++ [0, g, i]))
        (.v 1) (.v 2) (.c p) (.v (3 + 2))
        (by simp [E.eval, padN, hu]) (by simp [E.eval, padN, hv]) (by simp [E.eval, hp])
        (by simp [E.eval, padN, hi])
      simpa [E.eval, padN] using this)
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := bvN_eq_testBit _ W _ hb.1 i hi
    simp only [List.cons_append, List.nil_append] at this
    rw [this, rv]
  · have := bvN_eq_testBit _ W _ hb.2.2 i hi
    simp only [List.cons_append, List.nil_append] at this
    rw [this, mv, rv]
theorem Hyp.xV (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' c : ℕ) (σ : List ℕ) (d : List E)
    (hw : walk (outRoot WE LE HE nOne Y) [c] d = .c c :: d) :
    refV P x self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (.loc 0 [c] d) =
      val P x self (padN 8 (c :: d.map (E.eval x.length σ))) :=
  xref_refV P x self _ 8 σ _ c d (ctx0 WE LE HE nOne Y c') hw
theorem Hyp.xOk (h : Hyp P x self WE LE HE nOne Y W L H n yb) (c' c : ℕ) (σ : List ℕ) (d : List E)
    (hw : walk (outRoot WE LE HE nOne Y) [c] d = .c c :: d)
    (hin : List.Forall₂ (· < ·) (padN 8 (c :: d.map (E.eval x.length σ)))
      ((declAt P self).dimsN x.length))
    (l' : List ℕ) (hσ : σ = padN 8 (c' :: l')) (hlt : c < c') :
    ROk P x.length self (pathCtx 0 (outRoot WE LE HE nOne Y) [c']) 8 σ (.loc 0 [c] d) :=
  xref_ROk P x.length self _ 8 σ _ c d (ctx0 WE LE HE nOne Y c') hw hin
    (by rw [hσ]; exact lexLt_padN_head 8 c c' _ _ hlt)
theorem Hyp.inr0 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v r g i : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hr : r < 2 * L + 3) (hg : g < 5) (hi : i < W) :
    List.Forall₂ (· < ·) (padN 8 [0, u, v, r, g, i]) ((declAt P self).dimsN x.length) :=
  (h.env0 u v hu hv).inr [r, g, i] (by simp [csBinDims, E.eval, h.fL, h.fW]; omega)
theorem Hyp.inr1 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v r i : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hr : r < L + 1) (hi : i < W) :
    List.Forall₂ (· < ·) (padN 8 [1, u, v, r, i]) ((declAt P self).dimsN x.length) :=
  (h.env1 u v hu hv).inr [r, i] (by simp [sufOrDims, E.eval, h.fL, h.fW]; omega)
theorem Hyp.inr2 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (r j : ℕ) (hr : r < H + 1)
    (hj : j < x.length + 1) :
    List.Forall₂ (· < ·) (padN 8 [2, r, j]) ((declAt P self).dimsN x.length) :=
  h.env2.inr [r, j] (by simp [sufOrDims, E.eval, h.fH]; omega)
theorem Hyp.inr3 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v g i : ℕ) (hu : u < x.length)
    (hv : v < x.length) (hg : g < 6) (hi : i < 2 * W + 7) :
    List.Forall₂ (· < ·) (padN 8 [3, u, v, g, i]) ((declAt P self).dimsN x.length) :=
  (h.env3 u v hu hv).inr [g, i] (by simp [miscDims, OE, E.eval, h.fW]; omega)
theorem Hyp.val1 (h : Hyp P x self WE LE HE nOne Y W L H n yb) (u v : ℕ) (hu : u < x.length)
    (hv : v < x.length) :
    ∀ i < W, val P x self (padN 8 [1, u, v, L, i]) = decide (i < (mv yb W u v).size) := by
  have env := h.env1 u v hu hv
  have hs := sufOr_val_proof P x self _ 8 3 [1, u, v] WE LE _ W L h.fW h.fL h.fWL env
    (fun i => (mv yb W u v).testBit i) (fun i hi => by
      have hw : walk (outRoot WE LE HE nOne Y) [0]
          [.v 1, .v 2, .add (.mul (.c 2) LE) (.c 2), .c 4, .v (3 + 1)] =
          .c 0 :: [.v 1, .v 2, .add (.mul (.c 2) LE) (.c 2), .c 4, .v (3 + 1)] := rfl
      constructor
      · refine h.xOk 1 0 _ _ hw ?_ [u, v, 0, i] (by simp) (by norm_num)
        simpa [E.eval, padN, h.fL] using h.inr0 u v (2 * L + 2) 4 i hu hv (by omega) (by omega) hi
      · simp only [rBIN]
        rw [h.xV 1 0 _ _ hw]
        have := (h.val0 u v hu hv).2 i hi
        simpa [E.eval, padN, h.fL] using this)
  intro i hi
  rw [show [1, u, v, L, i] = [1, u, v] ++ [L, i] from rfl, hs i hi]
  rw [Bool.decide_congr (therm_iff _ W i (mv_lt yb W u v))]
theorem Hyp.val2 (h : Hyp P x self WE LE HE nOne Y W L H n yb) :
    ∀ j < x.length + 1, val P x self (padN 8 [2, H, j]) = decide (j ≤ n) := by
  have hs := sufOr_val_proof P x self _ 8 1 [2] (.add .N (.c 1)) HE nOne (x.length + 1) H
    (by simp [E.eval]) h.fH (by have := h.fHN; omega) h.env2 (fun j => decide (j = n))
    (fun j hj => by
      have := h.fnOne (pathCtx 0 (outRoot WE LE HE nOne Y) [2]) 8 (padN 8 ([2] ++ [0, j]))
        (.v (1 + 1)) (by simp [E.eval, padN]; omega)
      simpa [E.eval, padN] using this)
  intro j hj
  rw [show [2, H, j] = [2] ++ [H, j] from rfl, hs j hj]
  have := h.fn
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Finset.mem_Ico]
  constructor
  · rintro ⟨j', ⟨h1, h2⟩, rfl⟩; exact h1
  · intro hjn; exact ⟨n, ⟨hjn, by omega⟩, rfl⟩
end
end Out
end UC
end CommutativeRankNC.Approximation
end


