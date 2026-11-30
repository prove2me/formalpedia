-- Prove2me | Definitions.hex_c2.hex_51.Def_CommutativeRankNC_Approximation_L3_BerkA
-- name    : CommutativeRankNC_Approximation_L3_BerkA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:20:12.030051+00:00
-- url     : https://prove2.me/theorems/c251d5a2-836f-5b5e-9107-87fc6c2070b0
-- title:
--   Berkowitz circuit block: interface and subtree environments
-- statement:
--   The Berkowitz block computing all coefficients of $\det(I-XA)$ for an $s\times s$ matrix of carry-save numbers modulo $2^W$ (masked trailing submatrices, repeated squaring, vector powers, a polynomial product tree), together with subtree environments describing how a multi-leaf component sees its placement in a block tree.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_3a.hex_a5.Def_CommutativeRankNC_Approximation_L3_CSb
import Definitions.hex_a3.hex_39.Def_CommutativeRankNC_Approximation_L3_CSd
import Definitions.hex_ff.hex_12.Def_CommutativeRankNC_Approximation_L3_BerkMath
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
structure SubEnv (P : Prog) (N self : ℕ) (top : List (ℕ × Block)) (R t : ℕ) (pfx : List ℕ)
    (blk : Block) : Prop where
  len : pfx.length = t
  topLt : ∀ e ∈ top, e.1 < t
  leaf : ∀ (q dpre cs : List ℕ) (dims : List E) (body : BBody), leafAt blk q = some (dims, body) →
    coords blk q dpre = some cs → cs.length = ldepth blk q →
    (∀ dq, List.Forall₂ (· < ·) dq (dims.map (E.eval N [])) → InRange N blk q (dpre ++ dq)) →
    LeafEnv P N self (top ++ pathCtx t blk q) R (t + ldepth blk q) (pfx ++ cs) dims body
def eqE (a b : E) : E := .lt a b (.c 0) (.lt b a (.c 0) (.c 1))
def andE (a b : E) : E := .lt (.c 0) a b (.c 0)
def ltE (a b : E) : E := .lt a b (.c 1) (.c 0)
def leE (a b : E) : E := .lt b a (.c 0) (.c 1)
def loop2 (a b : E) (blk : Block) : Block := .loop a (.loop b blk)
def loop3 (a b c : E) (blk : Block) : Block := .loop a (.loop b (.loop c blk))
def loop4 (a b c d : E) (blk : Block) : Block := .loop a (.loop b (.loop c (.loop d blk)))
section
variable (t : ℕ) (sE GE LE WE : E) (X : E → E → E → E → BRef)
def hM : E := dotH GE LE
def hQ : E := dotH (.add GE (.c 1)) LE
def rMX (g i l u w p b : E) : BRef := .loc t [0, 1] [g, i, l, u, w, p, b]
def rPRD (g i l u w p b : E) : BRef :=
  .loc t [0, 0] [g, i, l, u, w, hM GE LE, .c 1, .c 0, .add (.c 8) p, b]
def rWV (i l w p b : E) : BRef := .loc t [1] [i, l, w, hM GE LE, .c 1, .c 0, .add (.c 8) p, b]
def rTT (i l p b : E) : BRef := .loc t [2] [i, l, hM GE LE, .c 1, .c 0, .add (.c 8) p, b]
def rNG1 (i p b : E) : BRef := .loc t [3] [i, .c 1, .c 1, .c 0, .add (.c 8) p, b]
def rNG2 (i l p b : E) : BRef := .loc t [4] [i, l, .c 1, .c 1, .c 0, .add (.c 8) p, b]
def rPM (g k d p b : E) : BRef := .loc t [5, 1] [g, k, d, p, b]
def rPP (g k d p b : E) : BRef :=
  .loc t [5, 0] [g, k, d, hQ GE LE, .c 1, .c 0, .add (.c 8) p, b]
def prdLeaf : Block :=
  csSum (t + 7) (hM GE LE) WE (dotS LE (fun w => ltE w sE)
    (fun w p b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
      (.div (.add (.v (t + 4)) (.c 1)) (.c 2)) (.v (t + 5)) w p b)
    (fun w q b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
      (.div (.v (t + 4)) (.c 2)) w (.v (t + 6)) q b))
def mxBody : BBody :=
  let g := E.v (t + 1); let i := E.v (t + 3); let l := E.v (t + 4)
  let u := E.v (t + 5); let w := E.v (t + 6); let p := E.v (t + 7); let b := E.v (t + 8)
  .ite g (.c 1)
    (.ite l (.c 1) (bconst (andE (eqE p (.c 0)) (andE (eqE b (.c 0)) (eqE u w))))
      (.ite i u (.ite i w (cpy (X u w p b)) (.const false)) (.const false)))
    (cpy (rPRD t GE LE g i l u w p b))
def mxLeaf : Block := .leaf (csDims WE) (mxBody t GE LE X)
def powBlk : Block :=
  .loop (.add GE (.c 1)) (.seq [loop4 sE sE sE sE (prdLeaf t sE GE LE WE),
    loop4 sE sE sE sE (mxLeaf t GE LE WE X)])
def mkR (i : E) : E → E := fun u => andE (ltE i u) (ltE u sE)
def wvLeaf : Block :=
  csSum (t + 4) (hM GE LE) WE (dotS LE (mkR sE (.v (t + 1)))
    (fun u p b => X (.v (t + 1)) u p b)
    (fun u q b => rMX t GE (.v (t + 1)) (.v (t + 2)) u (.v (t + 3)) q b))
def ttLeaf : Block :=
  csSum (t + 3) (hM GE LE) WE (dotS LE (mkR sE (.v (t + 1)))
    (fun w p b => rWV t GE LE (.v (t + 1)) (.v (t + 2)) w p b)
    (fun w q b => X w (.v (t + 1)) q b))
def ng1Leaf : Block := csSum (t + 2) (.c 1) WE (negS (fun p b => X (.v (t + 1)) (.v (t + 1)) p b))
def ng2Leaf : Block :=
  csSum (t + 3) (.c 1) WE (negS (fun p b => rTT t GE LE (.v (t + 1)) (.v (t + 2)) p b))
def ppLeaf : Block :=
  csSum (t + 5) (hQ GE LE) WE (dotS LE (fun e => leE e (.v (t + 4)))
    (fun e p b => rPM t (.sub (.v (t + 1)) (.c 1)) (.mul (.c 2) (.v (t + 3))) e p b)
    (fun e q b => rPM t (.sub (.v (t + 1)) (.c 1)) (.add (.mul (.c 2) (.v (t + 3))) (.c 1))
      (.sub (.v (t + 4)) e) q b))
def pmBody : BBody :=
  let g := E.v (t + 1); let k := E.v (t + 3); let d := E.v (t + 4)
  let p := E.v (t + 5); let b := E.v (t + 6)
  .ite g (.c 1)
    (.ite k sE
      (.ite d (.c 1) (bconst (andE (eqE p (.c 0)) (eqE b (.c 0))))
        (.ite d (.c 2) (cpy (rNG1 t k p b)) (cpy (rNG2 t k (.sub d (.c 2)) p b))))
      (bconst (andE (eqE p (.c 0)) (andE (eqE b (.c 0)) (eqE d (.c 0))))))
    (cpy (rPP t GE LE g k d p b))
def pmLeaf : Block := .leaf (csDims WE) (pmBody t sE GE LE)
def polyBlk : Block :=
  .loop (.add GE (.c 1)) (.seq [loop2 (.pow2 GE) (.add sE (.c 1)) (ppLeaf t GE LE WE),
    loop2 (.pow2 GE) (.add sE (.c 1)) (pmLeaf t sE GE LE WE)])
def binLeaf : Block := csBin (t + 2) LE WE (fun p i => rPM t GE (.c 0) (.v (t + 1)) p i)
def berk : Block :=
  .seq [powBlk t sE GE LE WE X,
    loop3 sE sE sE (wvLeaf t sE GE LE WE X),
    loop2 sE sE (ttLeaf t sE GE LE WE X),
    .loop sE (ng1Leaf t WE X),
    loop2 sE sE (ng2Leaf t GE LE WE),
    polyBlk t sE GE LE WE,
    .loop (.add sE (.c 1)) (binLeaf t GE LE WE)]
end
def coefIdx (G d p b : ℕ) : List ℕ := [5, G, 1, 0, d, p, b]
def nzIdx (L W d : ℕ) : List ℕ := [6, d, 2 * L + 1, 3, W - 1]
end Berk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
theorem leafAtL_eq (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b) (q : List ℕ) :
    leafAtL bs c q = leafAt b q := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [leafAtL]
    | succ c => simp at hc; simp [leafAtL, ih c hc]
theorem coordsL_eq (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b) (q d : List ℕ) :
    coordsL bs c q d = coords b q d := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [coordsL]
    | succ c => simp at hc; simp [coordsL, ih c hc]
theorem InRangeL_eq (N : ℕ) (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b)
    (q d : List ℕ) : InRangeL N bs c q d = InRange N b q d := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [InRangeL]
    | succ c => simp at hc; simp [InRangeL, ih c hc]
theorem pathCtxL_eq (d : ℕ) (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b)
    (q : List ℕ) : pathCtxL d bs c q = pathCtx d b q := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [pathCtxL]
    | succ c => simp at hc; simp [pathCtxL, ih c hc]
theorem ldepthL_eq (bs : List Block) (c : ℕ) (b : Block) (hc : bs[c]? = some b) (q : List ℕ) :
    ldepthL bs c q = ldepth b q := by
  induction bs generalizing c with
  | nil => simp at hc
  | cons a bs ih =>
    cases c with
    | zero => simp at hc; subst hc; simp [ldepthL]
    | succ c => simp at hc; simp [ldepthL, ih c hc]
theorem subEnv_root_proof (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) :
    SubEnv P N self [] (rank root) 0 [] root := by
  refine ⟨rfl, by simp, ?_⟩
  intro q dpre cs dims body hl hc hlen hin
  have := leafEnv_of P N self root hP q dpre cs dims body hl hc hlen hin
  simpa using this
theorem subEnv_seq_proof {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {bs : List Block} (h : SubEnv P N self top R t pfx (.seq bs)) (c : ℕ) (b : Block)
    (hc : bs[c]? = some b) :
    SubEnv P N self (top ++ [(t, .seq bs)]) R (t + 1) (pfx ++ [c]) b := by
  refine ⟨by simp [(SubEnv.len h)], ?_, ?_⟩
  · intro e he
    simp at he
    rcases he with he | he
    · have := SubEnv.topLt h e he; omega
    · subst he; simp
  · intro q dpre cs dims body hl hcs hlen hin
    have := SubEnv.leaf h (c :: q) dpre (c :: cs) dims body
      (by simp [leafAt, leafAtL_eq bs c b hc, hl])
      (by simp [coords, coordsL_eq bs c b hc, hcs])
      (by simp [ldepth, ldepthL_eq bs c b hc, hlen])
      (by intro dq hdq; simp only [InRange, InRangeL_eq N bs c b hc]; exact hin dq hdq)
    have e1 : t + ldepth (.seq bs) (c :: q) = t + 1 + ldepth b q := by
      simp [ldepth, ldepthL_eq bs c b hc]; omega
    rw [e1] at this
    simpa [pathCtx, pathCtxL_eq (t + 1) bs c b hc, List.append_assoc] using this
theorem subEnv_loop_proof {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {cnt : E} {b : Block} (h : SubEnv P N self top R t pfx (.loop cnt b)) (i : ℕ)
    (hi : i < cnt.eval N []) :
    SubEnv P N self (top ++ [(t, .loop cnt b)]) R (t + 1) (pfx ++ [i]) b := by
  refine ⟨by simp [(SubEnv.len h)], ?_, ?_⟩
  · intro e he
    simp at he
    rcases he with he | he
    · have := SubEnv.topLt h e he; omega
    · subst he; simp
  · intro q dpre cs dims body hl hcs hlen hin
    have := SubEnv.leaf h q (i :: dpre) (i :: cs) dims body
      (by simp [leafAt, hl])
      (by simp [coords, hcs])
      (by simp [ldepth, hlen])
      (by intro dq hdq; simp only [List.cons_append, InRange]; exact ⟨hi, hin dq hdq⟩)
    have e1 : t + ldepth (.loop cnt b) q = t + 1 + ldepth b q := by
      simp [ldepth]; omega
    rw [e1] at this
    simpa [pathCtx, List.append_assoc] using this
theorem subEnv_leaf_proof {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {dims : List E} {body : BBody} (h : SubEnv P N self top R t pfx (.leaf dims body)) :
    LeafEnv P N self (top ++ [(t, .leaf dims body)]) R t pfx dims body := by
  have := SubEnv.leaf h [] [] [] dims body (by simp [leafAt]) (by simp [coords]) (by simp [ldepth])
    (by intro dq hdq; simpa [InRange] using hdq)
  simpa [pathCtx, ldepth] using this
theorem getD_padN_add (R t : ℕ) (pfx l : List ℕ) (hlen : pfx.length = t) (j : ℕ) :
    (padN R (pfx ++ l)).getD (t + j) 0 = l.getD j 0 := by
  subst hlen
  simp only [padN, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (l := l) (by omega)]
    simp [List.getElem?_replicate]
    split_ifs <;> rfl
theorem getD_padN_t (R t : ℕ) (pfx l : List ℕ) (hlen : pfx.length = t) :
    (padN R (pfx ++ l)).getD t 0 = l.getD 0 0 := by
  simpa using getD_padN_add R t pfx l hlen 0
theorem getD_padN_lt (R : ℕ) (pfx l : List ℕ) (i : ℕ) (hi : i < pfx.length) :
    (padN R (pfx ++ l)).getD i 0 = pfx.getD i 0 := by
  simp only [padN, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hi]
theorem range_map_padN (R t : ℕ) (pfx l : List ℕ) (hlen : pfx.length = t) :
    (List.range t).map (fun i => (padN R (pfx ++ l)).getD i 0) = pfx := by
  subst hlen
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_padN_lt R pfx l n (by simpa using h1)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
def GoodCtx (top : List (ℕ × Block)) (t : ℕ) (Bk : Block) (ctx : List (ℕ × Block)) : Prop :=
  ∃ c3, ctx = top ++ (t, Bk) :: c3
theorem ctxFind_good {top : List (ℕ × Block)} {t : ℕ} {Bk : Block} {ctx : List (ℕ × Block)}
    (htop : ∀ e ∈ top, e.1 < t) (h : GoodCtx top t Bk ctx) : ctxFind ctx t = some Bk := by
  obtain ⟨c3, rfl⟩ := h
  have : top.find? (fun q => q.1 == t) = none := by
    rw [List.find?_eq_none]
    intro e he
    have := htop e he
    simp; omega
  simp [ctxFind, List.find?_append, this]
theorem locTarget_eq (ctx : List (ℕ × Block)) (R N t : ℕ) (pfx rest : List ℕ) (Bk : Block)
    (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk) (p : List ℕ) (d : List E) :
    locTarget ctx R N (padN R (pfx ++ rest)) t p d =
      some (padN R (pfx ++ (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))))) := by
  simp only [locTarget, hc, range_map_padN R t pfx rest hlen]
theorem refV_loc (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) :
    refV P x self ctx R (padN R (pfx ++ rest)) (.loc t p d) =
      val P x self (padN R (pfx ++ (walk Bk p d).map (E.eval x.length (padN R (pfx ++ rest))))) := by
  simp only [refV, locTarget_eq ctx R x.length t pfx rest Bk hlen hc]
theorem refD_loc (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) :
    refD P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) =
      dep P N self (padN R (pfx ++ (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))))) := by
  simp only [refD, locTarget_eq ctx R N t pfx rest Bk hlen hc]
def lexS : List ℕ → List ℕ → Prop
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexS as bs)
  | _, _ => False
theorem lexLt_append_of_lexS : ∀ (a b z1 z2 : List ℕ), lexS a b → lexLt (a ++ z1) (b ++ z2)
  | [], _, _, _, h => by simp [lexS] at h
  | _ :: _, [], _, _, h => by simp [lexS] at h
  | x :: as, y :: bs, z1, z2, h => by
    simp only [lexS] at h
    simp only [List.cons_append, lexLt]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, lexLt_append_of_lexS as bs z1 z2 h2⟩
theorem lexLt_padN (R : ℕ) (pfx a b : List ℕ) (h : lexS a b) :
    lexLt (padN R (pfx ++ a)) (padN R (pfx ++ b)) := by
  simp only [padN, List.append_assoc]
  generalize R - (pfx ++ a).length = r1
  generalize R - (pfx ++ b).length = r2
  induction pfx with
  | nil => exact lexLt_append_of_lexS a b _ _ h
  | cons c pfx ih =>
    simp only [List.cons_append, lexLt, lt_irrefl, true_and, false_or]; exact ih
theorem ROk_loc (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN N))
    (hlex : lexS tg rest) :
    ROk P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) := by
  refine ⟨_, locTarget_eq ctx R N t pfx rest Bk hlen hc p d, ?_, ?_⟩
  · rw [htg]; exact hin
  · rw [htg]; exact lexLt_padN R pfx tg rest hlex
section envs
variable {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {sE GE LE WE : E} {X : E → E → E → E → BRef}
theorem envMX (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (g i l u w : ℕ)
    (hg : g < (E.add GE (.c 1)).eval N []) (hi : i < sE.eval N []) (hl : l < sE.eval N [])
    (hu : u < sE.eval N []) (hw : w < sE.eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 7) (pfx ++ [0, g, 1, i, l, u, w]) (csDims WE) (mxBody t GE LE X) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_loop_proof (subEnv_seq_proof (subEnv_loop_proof (subEnv_seq_proof env 0 _ rfl) g hg)
      1 _ rfl) i hi) l hl) u hu) w hw)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envPRD (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (g i l u w : ℕ)
    (hg : g < (E.add GE (.c 1)).eval N []) (hi : i < sE.eval N []) (hl : l < sE.eval N [])
    (hu : u < sE.eval N []) (hw : w < sE.eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 7) (pfx ++ [0, g, 0, i, l, u, w])
        (csSumDims (dotH GE LE) WE) (csSumBody (t + 7) (dotH GE LE) (dotS LE (fun w => ltE w sE)
    (fun w p b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
      (.div (.add (.v (t + 4)) (.c 1)) (.c 2)) (.v (t + 5)) w p b)
    (fun w q b => rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3))
      (.div (.v (t + 4)) (.c 2)) w (.v (t + 6)) q b))) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_loop_proof (subEnv_seq_proof (subEnv_loop_proof (subEnv_seq_proof env 0 _ rfl) g hg)
      0 _ rfl) i hi) l hl) u hu) w hw)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envWV (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (i l w : ℕ)
    (hi : i < sE.eval N []) (hl : l < sE.eval N []) (hw : w < sE.eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 4) (pfx ++ [1, i, l, w])
        (csSumDims (dotH GE LE) WE) (csSumBody (t + 4) (dotH GE LE) (dotS LE (mkR sE (.v (t + 1)))
    (fun u p b => X (.v (t + 1)) u p b)
    (fun u q b => rMX t GE (.v (t + 1)) (.v (t + 2)) u (.v (t + 3)) q b))) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_seq_proof env 1 _ rfl) i hi) l hl) w hw)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envTT (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (i l : ℕ)
    (hi : i < sE.eval N []) (hl : l < sE.eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 3) (pfx ++ [2, i, l])
        (csSumDims (dotH GE LE) WE) (csSumBody (t + 3) (dotH GE LE) (dotS LE (mkR sE (.v (t + 1)))
    (fun w p b => rWV t GE LE (.v (t + 1)) (.v (t + 2)) w p b)
    (fun w q b => X w (.v (t + 1)) q b))) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_seq_proof env 2 _ rfl) i hi) l hl)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envNG1 (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (i : ℕ)
    (hi : i < sE.eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 2) (pfx ++ [3, i])
        (csSumDims (.c 1) WE) (csSumBody (t + 2) (.c 1) (negS (fun p b => X (.v (t + 1)) (.v (t + 1)) p b))) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_seq_proof env 3 _ rfl) i hi)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envNG2 (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (i l : ℕ)
    (hi : i < sE.eval N []) (hl : l < sE.eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 3) (pfx ++ [4, i, l])
        (csSumDims (.c 1) WE)
        (csSumBody (t + 3) (.c 1) (negS (fun p b => rTT t GE LE (.v (t + 1)) (.v (t + 2)) p b))) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_seq_proof env 4 _ rfl) i hi) l hl)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envPP (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (g k d : ℕ)
    (hg : g < (E.add GE (.c 1)).eval N []) (hk : k < (E.pow2 GE).eval N [])
    (hd : d < (E.add sE (.c 1)).eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 5) (pfx ++ [5, g, 0, k, d])
        (csSumDims (dotH (.add GE (.c 1)) LE) WE)
        (csSumBody (t + 5) (dotH (.add GE (.c 1)) LE) (dotS LE (fun e => leE e (.v (t + 4)))
    (fun e p b => rPM t (.sub (.v (t + 1)) (.c 1)) (.mul (.c 2) (.v (t + 3))) e p b)
    (fun e q b => rPM t (.sub (.v (t + 1)) (.c 1)) (.add (.mul (.c 2) (.v (t + 3))) (.c 1))
      (.sub (.v (t + 4)) e) q b))) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_seq_proof (subEnv_loop_proof (subEnv_seq_proof env 5 _ rfl) g hg) 0 _ rfl) k hk) d hd)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envPM (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (g k d : ℕ)
    (hg : g < (E.add GE (.c 1)).eval N []) (hk : k < (E.pow2 GE).eval N [])
    (hd : d < (E.add sE (.c 1)).eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 5) (pfx ++ [5, g, 1, k, d]) (csDims WE) (pmBody t sE GE LE) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_loop_proof
    (subEnv_seq_proof (subEnv_loop_proof (subEnv_seq_proof env 5 _ rfl) g hg) 1 _ rfl) k hk) d hd)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
theorem envBIN (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X)) (d : ℕ)
    (hd : d < (E.add sE (.c 1)).eval N []) :
    ∃ ctx, GoodCtx top t (berk t sE GE LE WE X) ctx ∧
      LeafEnv P N self ctx R (t + 2) (pfx ++ [6, d]) (csBinDims LE WE)
        (csBinBody (t + 2) LE WE (fun p i => rPM t GE (.c 0) (.v (t + 1)) p i)) := by
  have e := subEnv_leaf_proof (subEnv_loop_proof (subEnv_seq_proof env 6 _ rfl) d hd)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e
  exact ⟨_, ⟨_, rfl⟩, e⟩
end envs
theorem ref_ok (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval x.length (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN x.length))
    (hlex : lexS tg rest) :
    ROk P x.length self ctx R (padN R (pfx ++ rest)) (.loc t p d) ∧
      refV P x self ctx R (padN R (pfx ++ rest)) (.loc t p d) = val P x self (padN R (pfx ++ tg)) :=
  ⟨ROk_loc P x.length self ctx R t pfx rest Bk hlen hc p d tg htg hin hlex, by
    rw [refV_loc P x self ctx R t pfx rest Bk hlen hc, htg]⟩
theorem ref_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx rest : List ℕ) (Bk : Block) (hlen : pfx.length = t) (hc : ctxFind ctx t = some Bk)
    (p : List ℕ) (d : List E) (tg : List ℕ)
    (htg : (walk Bk p d).map (E.eval N (padN R (pfx ++ rest))) = tg)
    (hin : List.Forall₂ (· < ·) (padN R (pfx ++ tg)) ((declAt P self).dimsN N))
    (hlex : lexS tg rest) :
    ROk P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) ∧
      refD P N self ctx R (padN R (pfx ++ rest)) (.loc t p d) = dep P N self (padN R (pfx ++ tg)) :=
  ⟨ROk_loc P N self ctx R t pfx rest Bk hlen hc p d tg htg hin hlex, by
    rw [refD_loc P N self ctx R t pfx rest Bk hlen hc, htg]⟩
section inr
variable {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {sE GE LE WE : E} {X : E → E → E → E → BRef} {s G L W : ℕ}
  (hs : ∀ σ, sE.eval N σ = s) (hG : ∀ σ, GE.eval N σ = G)
  (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W)
  (env : SubEnv P N self top R t pfx (berk t sE GE LE WE X))
include hs hG hW env
theorem inrMX (g i l u w p b : ℕ) (hg : g ≤ G) (hi : i < s) (hl : l < s) (hu : u < s) (hw : w < s)
    (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [0, g, 1, i, l, u, w, p, b])) ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envMX env g i l u w (by simp [E.eval, hG]; omega) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  have := LeafEnv.inr e [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
include hL in
theorem inrPRD (g i l u w p b : ℕ) (hg : g ≤ G) (hi : i < s) (hl : l < s) (hu : u < s) (hw : w < s)
    (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b]))
      ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envPRD env g i l u w (by simp [E.eval, hG]; omega) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  have := LeafEnv.inr e _ (csSumOut_inr N (G + 1 + L) W p b _ _
    (by simp [dotH, E.eval, hG, hL]; omega) (hW []) hp hb)
  simpa only [csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hL in
theorem inrWV (i l w p b : ℕ) (hi : i < s) (hl : l < s) (hw : w < s) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [1, i, l, w, G + 1 + L, 1, 0, 8 + p, b]))
      ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envWV env i l w (by simp [hs, hi]) (by simp [hs, hl]) (by simp [hs, hw])
  have := LeafEnv.inr e _ (csSumOut_inr N (G + 1 + L) W p b _ _
    (by simp [dotH, E.eval, hG, hL]; omega) (hW []) hp hb)
  simpa only [csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hL in
theorem inrTT (i l p b : ℕ) (hi : i < s) (hl : l < s) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [2, i, l, G + 1 + L, 1, 0, 8 + p, b]))
      ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envTT env i l (by simp [hs, hi]) (by simp [hs, hl])
  have := LeafEnv.inr e _ (csSumOut_inr N (G + 1 + L) W p b _ _
    (by simp [dotH, E.eval, hG, hL]; omega) (hW []) hp hb)
  simpa only [csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
theorem inrNG1 (i p b : ℕ) (hi : i < s) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [3, i, 1, 1, 0, 8 + p, b])) ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envNG1 env i (by simp [hs, hi])
  have := LeafEnv.inr e _ (csSumOut_inr N 1 W p b _ _ (by simp [E.eval]) (hW []) hp hb)
  simpa only [csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
theorem inrNG2 (i l p b : ℕ) (hi : i < s) (hl : l < s) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [4, i, l, 1, 1, 0, 8 + p, b])) ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envNG2 env i l (by simp [hs, hi]) (by simp [hs, hl])
  have := LeafEnv.inr e _ (csSumOut_inr N 1 W p b _ _ (by simp [E.eval]) (hW []) hp hb)
  simpa only [csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
theorem inrPM (g k d p b : ℕ) (hg : g ≤ G) (hk : k < 2 ^ G) (hd : d ≤ s) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [5, g, 1, k, d, p, b])) ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envPM env g k d (by simp [E.eval, hG]; omega) (by simp [E.eval, hG, hk])
    (by simp [E.eval, hs]; omega)
  have := LeafEnv.inr e [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
include hL in
theorem inrPP (g k d p b : ℕ) (hg : g ≤ G) (hk : k < 2 ^ G) (hd : d ≤ s) (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [5, g, 0, k, d, G + 2 + L, 1, 0, 8 + p, b]))
      ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envPP env g k d (by simp [E.eval, hG]; omega) (by simp [E.eval, hG, hk])
    (by simp [E.eval, hs]; omega)
  have := LeafEnv.inr e _ (csSumOut_inr N (G + 2 + L) W p b _ _
    (by simp [dotH, E.eval, hG, hL]; omega) (hW []) hp hb)
  simpa only [csSumOut, List.append_assoc, List.cons_append, List.nil_append] using this
include hL in
theorem inrNZ (d : ℕ) (hd : d ≤ s) (hW0 : 0 < W) :
    List.Forall₂ (· < ·) (padN R (pfx ++ [6, d, 2 * L + 1, 3, W - 1])) ((declAt P self).dimsN N) := by
  obtain ⟨ctx, -, e⟩ := envBIN env d (by simp [E.eval, hs]; omega)
  have := LeafEnv.inr e [2 * L + 1, 3, W - 1] (by simp [csBinDims, E.eval, hW, hL]; omega)
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using this
end inr
end Berk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Berk
open Blk CS
theorem subEnv_root (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) :
    SubEnv P N self [] (rank root) 0 [] root  :=
  @CommutativeRankNC.Approximation.UC.Berk.subEnv_root_proof P N self root hP
theorem subEnv_seq {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {bs : List Block} (h : SubEnv P N self top R t pfx (.seq bs)) (c : ℕ) (b : Block)
    (hc : bs[c]? = some b) :
    SubEnv P N self (top ++ [(t, .seq bs)]) R (t + 1) (pfx ++ [c]) b  :=
  @CommutativeRankNC.Approximation.UC.Berk.subEnv_seq_proof P N self top R t pfx bs h c b hc
theorem subEnv_loop {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {cnt : E} {b : Block} (h : SubEnv P N self top R t pfx (.loop cnt b)) (i : ℕ)
    (hi : i < cnt.eval N []) :
    SubEnv P N self (top ++ [(t, .loop cnt b)]) R (t + 1) (pfx ++ [i]) b  :=
  @CommutativeRankNC.Approximation.UC.Berk.subEnv_loop_proof P N self top R t pfx cnt b h i hi
theorem subEnv_leaf {P : Prog} {N self : ℕ} {top : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
    {dims : List E} {body : BBody} (h : SubEnv P N self top R t pfx (.leaf dims body)) :
    LeafEnv P N self (top ++ [(t, .leaf dims body)]) R t pfx dims body  :=
  @CommutativeRankNC.Approximation.UC.Berk.subEnv_leaf_proof P N self top R t pfx dims body h
end CommutativeRankNC.Approximation.UC.Berk
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
theorem modEq_iff_zmod (a b : ℤ) (W : ℕ) : a ≡ b [ZMOD 2 ^ W] ↔ (a : ZMod (2 ^ W)) = b := by
  rw [ZMod.intCast_eq_intCast_iff]; push_cast; rfl
theorem csv_congr (f g : ℕ → ℕ → Bool) (W : ℕ) (h : ∀ p < 2, ∀ b < W, f p b = g p b) :
    csv f W = csv g W := by
  simp only [csv, bvN]
  congr 1 <;> refine Finset.sum_congr rfl fun b hb => ?_ <;> rw [h _ (by omega) b (Finset.mem_range.1 hb)]
theorem csv_unit (W : ℕ) (hW : 0 < W) (c : Bool) :
    csv (fun p b => decide (p = 0 ∧ b = 0) && c) W = if c then 1 else 0 := by
  simp only [csv, bvN]
  rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp; omega)]
  rw [Finset.sum_eq_zero (fun b _ => by simp)]
  cases c <;> simp
section vals
variable (P : Prog) (x : List Bool) (self : ℕ) (R : ℕ) (pfx : List ℕ)
def vl (rel : List ℕ) : Bool := val P x self (padN R (pfx ++ rel))
end vals
section mx
variable {P : Prog} {x : List Bool} {self : ℕ} {top : List (ℕ × Block)} {R t : ℕ}
  {pfx : List ℕ} {sE GE LE WE : E} {X : E → E → E → E → BRef} {s G L W : ℕ}
  (hs : ∀ σ, sE.eval x.length σ = s) (hG : ∀ σ, GE.eval x.length σ = G)
  (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W)
  (env : SubEnv P x.length self top R t pfx (berk t sE GE LE WE X))
  {xb : ℕ → ℕ → ℕ → ℕ → Bool}
  (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval x.length (padN R (pfx ++ rest)) < s → ev.eval x.length (padN R (pfx ++ rest)) < s →
      ep.eval x.length (padN R (pfx ++ rest)) < 2 → eb.eval x.length (padN R (pfx ++ rest)) < W →
      ROk P x.length self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refV P x self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) =
        xb (eu.eval x.length (padN R (pfx ++ rest))) (ev.eval x.length (padN R (pfx ++ rest)))
          (ep.eval x.length (padN R (pfx ++ rest))) (eb.eval x.length (padN R (pfx ++ rest))))
include hs hG hL hW env hX in
theorem mx0_bit (i l u w p b : ℕ) (hi : i < s) (hl : l < s) (hu : u < s) (hw : w < s) (hl1 : l ≤ 1)
    (hp : p < 2) (hb : b < W) :
    vl P x self R pfx [0, 0, 1, i, l, u, w, p, b] =
      if l = 0 then decide (p = 0 ∧ b = 0 ∧ u = w) else (decide (i < u ∧ i < w) && xb u w p b) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envMX env 0 i l u w (by simp [E.eval, hG]) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  obtain ⟨c3, rfl⟩ := hgood
  have hv := LeafEnv.hval e x rfl [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hXa := fun ep eb => hX ((t, berk t sE GE LE WE X) :: c3) [0, 0, 1, i, l, u, w, p, b] (.v (t + 5)) (.v (t + 6)) ep eb
  simp only [E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ, List.getD_cons_zero, hu, hw,
    true_imp_iff] at hXa
  have hXp := hXa (.v (t + 7)) (.v (t + 8))
  simp only [E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ, List.getD_cons_zero, hp, hb,
    true_imp_iff] at hXp
  have ev : ∀ j, (E.v (t + j)).eval x.length (padN R (pfx ++ [0, 0, 1, i, l, u, w, p, b])) =
      [0, 0, 1, i, l, u, w, p, b].getD j 0 := fun j => getD_padN_add R t pfx _ hlen j
  unfold vl
  rw [hv]
  · simp only [mxBody, bv, cpy, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen,
      List.getD_cons_succ, List.getD_cons_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl1 with rfl | rfl
    · simp
      by_cases h1 : p = 0 <;> by_cases h2 : b = 0 <;> simp [h1, h2] <;>
        rcases lt_trichotomy u w with h3 | h3 | h3 <;> simp [h3] <;> omega
    · simp
      rw [hXp.2, Bool.and_assoc]
  · simp only [mxBody, BOk, cpy, bconst, eqE, andE, E.eval, getD_padN_add R t pfx _ hlen,
      List.getD_cons_succ, List.getD_cons_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl1 with rfl | rfl
    · simp [BOk]
    · simp only [Nat.lt_irrefl, if_false, Nat.zero_lt_one, if_true]
      split_ifs <;> first | trivial | exact ⟨hXp.1, hXp.1⟩
def Dn {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (i l u w : ℕ) : ℤ :=
  if h : u < s ∧ w < s then (Dm A i ^ l) ⟨u, h.1⟩ ⟨w, h.2⟩ else 0
include hs hG hL hW env hX in
theorem prd_ref_X (g i l u w : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hi : i < s) (hl : l < s) (hu : u < s)
    (hw : w < s) (ctx : List (ℕ × Block)) (hgood : GoodCtx top t (berk t sE GE LE WE X) ctx)
    (s' k p b : ℕ) (hp : p < 2) (hb : b < W) (hkb : k % 2 ^ L ≤ b) (hm : k / (2 * 2 ^ L) < s) :
    ROk P x.length self ctx R (lv0 R (pfx ++ [0, g, 0, i, l, u, w]) s' k p b)
        (rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3)) (.div (.add (.v (t + 4)) (.c 1)) (.c 2))
          (.v (t + 5)) (dotI LE (.v (t + 7 + 2))) (.c p) (dotJ LE (.v (t + 7 + 2)))) ∧
    refV P x self ctx R (lv0 R (pfx ++ [0, g, 0, i, l, u, w]) s' k p b)
        (rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3)) (.div (.add (.v (t + 4)) (.c 1)) (.c 2))
          (.v (t + 5)) (dotI LE (.v (t + 7 + 2))) (.c p) (dotJ LE (.v (t + 7 + 2)))) =
      vl P x self R pfx [0, g - 1, 1, i, (l + 1) / 2, u, k / (2 * 2 ^ L), p, k % 2 ^ L] := by
  have hlen := SubEnv.len env
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
  refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
    (inrMX hs hG hW env _ _ _ _ _ _ _ (by omega) hi (by omega) hu hm hp (by omega)) ?_
  · simp only [rMX, berk, powBlk, loop4, walk, walkL, mxLeaf, List.map, E.eval, dotI, dotJ, hL,
      getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
      List.getD_cons_zero]
  · simp [lexS]; omega
include hs hG hL hW env hX in
theorem prd_ref_Y (g i l w : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hi : i < s) (hl : l < s)
    (hw : w < s) (u : ℕ) (ctx : List (ℕ × Block)) (hgood : GoodCtx top t (berk t sE GE LE WE X) ctx)
    (s' k p b : ℕ) (hb : b < W) (hkb : k % 2 ^ L ≤ b) (hm : k / (2 * 2 ^ L) < s) :
    ROk P x.length self ctx R (lv0 R (pfx ++ [0, g, 0, i, l, u, w]) s' k p b)
        (rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3)) (.div (.v (t + 4)) (.c 2))
          (dotI LE (.v (t + 7 + 2))) (.v (t + 6)) (dotQ LE (.v (t + 7 + 2)))
          (.sub (.v (t + 7 + 4)) (dotJ LE (.v (t + 7 + 2))))) ∧
    refV P x self ctx R (lv0 R (pfx ++ [0, g, 0, i, l, u, w]) s' k p b)
        (rMX t (.sub (.v (t + 1)) (.c 1)) (.v (t + 3)) (.div (.v (t + 4)) (.c 2))
          (dotI LE (.v (t + 7 + 2))) (.v (t + 6)) (dotQ LE (.v (t + 7 + 2)))
          (.sub (.v (t + 7 + 4)) (dotJ LE (.v (t + 7 + 2))))) =
      vl P x self R pfx [0, g - 1, 1, i, l / 2, k / (2 * 2 ^ L), w, k / 2 ^ L % 2, b - k % 2 ^ L] := by
  have hlen := SubEnv.len env
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
  refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
    (inrMX hs hG hW env _ _ _ _ _ _ _ (by omega) hi (by omega) hm hw (Nat.mod_lt _ (by omega))
      (by omega)) ?_
  · simp only [rMX, berk, powBlk, loop4, walk, walkL, mxLeaf, List.map, E.eval, dotI, dotJ, dotQ, hL,
      getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
      List.getD_cons_zero]
  · simp [lexS]; omega
theorem sum_range_mask {M : Type} [AddCommMonoid M] (n m : ℕ) (h : m ≤ n) (f : ℕ → M) :
    ∑ j ∈ Finset.range n, (if j < m then f j else 0) = ∑ j ∈ Finset.range m, f j := by
  rw [← Finset.sum_range_add_sum_Ico _ h]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => by simp at hj; simp; omega), add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp at hj; simp [hj]
theorem Dn_mul {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (i a b u w : ℕ) (hu : u < s) (hw : w < s) :
    ∑ j ∈ Finset.range s, Dn A i a u j * Dn A i b j w = Dn A i (a + b) u w := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => Dn A i a u j * Dn A i b j w)]
  simp only [Dn, dif_pos (And.intro hu hw), pow_add, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos (And.intro hu j.isLt), dif_pos (And.intro j.isLt hw)]
include hs hG hL hW env hX in
theorem prd_val (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L) (A : Matrix (Fin s) (Fin s) ℤ) (g i : ℕ)
    (hg1 : 1 ≤ g) (hg : g ≤ G) (hi : i < s)
    (IH : ∀ l u w, l < s → u < s → w < s → l ≤ 2 ^ (g - 1) →
      ((csv (fun p b => vl P x self R pfx [0, g - 1, 1, i, l, u, w, p, b]) W : ℕ) : ZMod (2 ^ W)) =
        (Dn A i l u w : ZMod (2 ^ W)))
    (l u w : ℕ) (hl : l < s) (hu : u < s) (hw : w < s) (hl2 : l ≤ 2 ^ g) :
    ((csv (fun p b => vl P x self R pfx [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b]) W : ℕ) :
      ZMod (2 ^ W)) = (Dn A i l u w : ZMod (2 ^ W)) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envPRD env g i l u w (by simp [E.eval, hG]; omega) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  have key := csDot_val P x self ctx R (t + 7) (pfx ++ [0, g, 0, i, l, u, w]) GE LE WE _ _ _ G L W
    hG hL hW hWL e
    (fun w' p j => vl P x self R pfx [0, g - 1, 1, i, (l + 1) / 2, u, w', p, j])
    (fun w' q j => vl P x self R pfx [0, g - 1, 1, i, l / 2, w', w, q, j])
    (fun w' => decide (w' < s))
    (by
      intro s' k p b _ _ _ _
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, ltE, dotI, E.eval, hL, hs,
        getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
        List.getD_cons_zero]
      split_ifs <;> simp_all)
    (by
      intro s' k p b _ _ hp hb hkb hm
      exact prd_ref_X hs hG hL hW env hX g i l u w hg1 hg hi hl hu hw ctx hgood s' k p b hp hb hkb
        (by simpa using hm))
    (by
      intro s' k p b _ _ hp hb hkb hm
      exact prd_ref_Y hs hG hL hW env hX g i l w hg1 hg hi hl hw u ctx hgood s' k p b hb hkb
        (by simpa using hm))
  rw [modEq_iff_zmod] at key
  have e1 : (fun p b => val P x self (padN R ((pfx ++ [0, g, 0, i, l, u, w]) ++ csSumOut (G + 1 + L) p b))) =
      (fun p b => vl P x self R pfx [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut, List.append_assoc]
  rw [e1] at key
  push_cast at key
  rw [key]
  have hrw : ∀ j ∈ Finset.range (2 ^ G),
      (if decide (j < s) = true then
        ((csv (fun p j' => vl P x self R pfx [0, g - 1, 1, i, (l + 1) / 2, u, j, p, j']) W : ℕ) :
          ZMod (2 ^ W)) *
        ((csv (fun q j' => vl P x self R pfx [0, g - 1, 1, i, l / 2, j, w, q, j']) W : ℕ) :
          ZMod (2 ^ W)) else 0) =
      (if j < s then ((Dn A i ((l + 1) / 2) u j * Dn A i (l / 2) j w : ℤ) : ZMod (2 ^ W)) else 0) := by
    intro j _
    by_cases hj : j < s
    · have h2 : 2 ^ g = 2 * 2 ^ (g - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [if_pos (by simpa using hj), if_pos hj,
        IH _ _ _ (by omega) hu hj (by omega), IH _ _ _ (by omega) hj hw (by omega)]
      push_cast; ring
    · rw [if_neg (by simpa using hj), if_neg hj]
  rw [Finset.sum_congr rfl hrw, sum_range_mask _ _ hsG]
  rw [← Int.cast_sum, Dn_mul A i _ _ u w hu hw]
  congr 3
  omega
include hs hG hL hW env hX in
theorem mxS_bit (g i l u w p b : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ G) (hi : i < s) (hl : l < s)
    (hu : u < s) (hw : w < s) (hp : p < 2) (hb : b < W) :
    vl P x self R pfx [0, g, 1, i, l, u, w, p, b] =
      vl P x self R pfx [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b] := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envMX env g i l u w (by simp [E.eval, hG]; omega) (by simp [hs, hi])
    (by simp [hs, hl]) (by simp [hs, hu]) (by simp [hs, hw])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have hv := LeafEnv.hval e x rfl [p, b] (by simp [csDims, E.eval, hW, hp, hb])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hv
  have hr := ref_ok P x self ctx R t pfx [0, g, 1, i, l, u, w, p, b] _ hlen hc [0, 0]
    [.v (t + 1), .v (t + 3), .v (t + 4), .v (t + 5), .v (t + 6), hM GE LE, .c 1, .c 0,
      .add (.c 8) (.v (t + 7)), .v (t + 8)]
    [0, g, 0, i, l, u, w, G + 1 + L, 1, 0, 8 + p, b]
    (by simp only [berk, powBlk, loop4, walk, walkL, prdLeaf, csSum, List.map, E.eval, hM, dotH, hL,
          hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero])
    (inrPRD hs hG hL hW env _ _ _ _ _ _ _ hg hi hl hu hw hp hb) (by simp [lexS])
  have ng : ¬ g < 1 := by omega
  unfold vl
  rw [hv]
  · simp only [mxBody, bv, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false, Bool.or_self]
    exact hr.2
  · simp only [mxBody, BOk, cpy, E.eval, getD_padN_add R t pfx _ hlen, List.getD_cons_succ,
      List.getD_cons_zero, ng, if_false]
    exact ⟨hr.1, hr.1⟩
include hs hG hL hW env hX in
theorem mx0_val (A : Matrix (Fin s) (Fin s) ℤ)
    (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W])
    (i l u w : ℕ) (hi : i < s) (hl : l < s) (hu : u < s) (hw : w < s) (hl1 : l ≤ 1) :
    ((csv (fun p b => vl P x self R pfx [0, 0, 1, i, l, u, w, p, b]) W : ℕ) : ZMod (2 ^ W)) =
      (Dn A i l u w : ZMod (2 ^ W)) := by
  rw [csv_congr _ _ W (fun p hp b hb => mx0_bit hs hG hL hW env hX i l u w p b hi hl hu hw hl1 hp hb)]
  rcases Nat.eq_zero_or_pos W with hW0 | hW0
  · subst hW0; exact @Subsingleton.elim (ZMod 1) _ _ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl1 with rfl | rfl
  · simp only [if_true]
    have : (fun p b => decide (p = 0 ∧ b = 0 ∧ u = w)) =
        (fun p b => decide (p = 0 ∧ b = 0) && decide (u = w)) := by
      funext p b; simp [and_assoc, Bool.and_assoc]
    rw [this, csv_unit W hW0]
    simp only [Dn, dif_pos (And.intro hu hw), pow_zero, Matrix.one_apply, Fin.mk.injEq]
    by_cases huw : u = w <;> simp [huw]
  · simp only [one_ne_zero, if_false]
    simp only [Dn, dif_pos (And.intro hu hw), pow_one, Dm]
    by_cases h : i < u ∧ i < w
    · simp only [h, decide_true, Bool.true_and, and_self, if_true]
      have := (modEq_iff_zmod _ _ W).1 (hA ⟨u, hu⟩ ⟨w, hw⟩)
      push_cast at this; exact this
    · simp only [h, decide_false, Bool.false_and, if_false]
      simp [csv, bvN]
include hs hG hL hW env hX in
theorem mx_val (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L) (A : Matrix (Fin s) (Fin s) ℤ)
    (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W]) (i : ℕ) (hi : i < s) :
    ∀ g ≤ G, ∀ l u w, l < s → u < s → w < s → l ≤ 2 ^ g →
      ((csv (fun p b => vl P x self R pfx [0, g, 1, i, l, u, w, p, b]) W : ℕ) : ZMod (2 ^ W)) =
        (Dn A i l u w : ZMod (2 ^ W)) := by
  intro g
  induction g with
  | zero =>
    intro _ l u w hl hu hw hl2
    exact mx0_val hs hG hL hW env hX A hA i l u w hi hl hu hw (by simpa using hl2)
  | succ g ih =>
    intro hg l u w hl hu hw hl2
    rw [csv_congr _ _ W (fun p hp b hb =>
      mxS_bit hs hG hL hW env hX (g + 1) i l u w p b (by omega) hg hi hl hu hw hp hb)]
    exact prd_val hs hG hL hW env hX hsG hWL A (g + 1) i (by omega) hg hi
      (fun l' u' w' h1 h2 h3 h4 => ih (by omega) l' u' w' h1 h2 h3 (by simpa using h4)) l u w hl hu hw hl2
end mx
end Berk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Berk
open Blk CS
def An {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (u v : ℕ) : ℤ :=
  if h : u < s ∧ v < s then A ⟨u, h.1⟩ ⟨v, h.2⟩ else 0
def wvval {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (i l w : ℕ) : ℤ :=
  ∑ u ∈ Finset.range s, (if i < u then An A i u else 0) * Dn A i l u w
theorem tval_eq {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (i : ℕ) (hi : i < s) (l : ℕ) :
    tval A ⟨i, hi⟩ l = ∑ w ∈ Finset.range s, wvval A i l w * (if i < w then An A w i else 0) := by
  rw [tval, ← Fin.sum_univ_eq_sum_range (fun w => wvval A i l w * (if i < w then An A w i else 0))]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  · rw [wvval, ← Fin.sum_univ_eq_sum_range (fun u => (if i < u then An A i u else 0) * Dn A i l u w)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [rv, An, Dn, dif_pos (And.intro hi u.isLt), dif_pos (And.intro u.isLt w.isLt)]
  · simp only [cv, An, dif_pos (And.intro w.isLt hi)]
theorem eval_dotI (N : ℕ) (σ : List ℕ) (LW k : E) :
    (dotI LW k).eval N σ = k.eval N σ / (2 * 2 ^ LW.eval N σ) := by simp [dotI, E.eval]
theorem eval_dotJ (N : ℕ) (σ : List ℕ) (LW k : E) :
    (dotJ LW k).eval N σ = k.eval N σ % 2 ^ LW.eval N σ := by simp [dotJ, E.eval]
theorem eval_dotQ (N : ℕ) (σ : List ℕ) (LW k : E) :
    (dotQ LW k).eval N σ = k.eval N σ / 2 ^ LW.eval N σ % 2 := by simp [dotQ, E.eval]
section m3
variable {P : Prog} {x : List Bool} {self : ℕ} {top : List (ℕ × Block)} {R t : ℕ}
  {pfx : List ℕ} {sE GE LE WE : E} {X : E → E → E → E → BRef} {s G L W : ℕ}
  (hs : ∀ σ, sE.eval x.length σ = s) (hG : ∀ σ, GE.eval x.length σ = G)
  (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W)
  (env : SubEnv P x.length self top R t pfx (berk t sE GE LE WE X))
  {xb : ℕ → ℕ → ℕ → ℕ → Bool}
  (hX : ∀ (ctx2 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E),
      eu.eval x.length (padN R (pfx ++ rest)) < s → ev.eval x.length (padN R (pfx ++ rest)) < s →
      ep.eval x.length (padN R (pfx ++ rest)) < 2 → eb.eval x.length (padN R (pfx ++ rest)) < W →
      ROk P x.length self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refV P x self (top ++ ctx2) R (padN R (pfx ++ rest)) (X eu ev ep eb) =
        xb (eu.eval x.length (padN R (pfx ++ rest))) (ev.eval x.length (padN R (pfx ++ rest)))
          (ep.eval x.length (padN R (pfx ++ rest))) (eb.eval x.length (padN R (pfx ++ rest))))
  (hsG : s ≤ 2 ^ G) (hWL : W ≤ 2 ^ L) (A : Matrix (Fin s) (Fin s) ℤ)
  (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W])
theorem hA_zmod (hA : ∀ u v : Fin s, (csv (xb u v) W : ℤ) ≡ A u v [ZMOD 2 ^ W]) (u v : ℕ)
    (hu : u < s) (hv : v < s) :
    ((csv (xb u v) W : ℕ) : ZMod (2 ^ W)) = (An A u v : ZMod (2 ^ W)) := by
  have := (modEq_iff_zmod _ _ W).1 (hA ⟨u, hu⟩ ⟨v, hv⟩)
  push_cast at this
  simp only [An, dif_pos (And.intro hu hv)]
  exact this
include hs hG hL hW env hX hsG hWL hA in
theorem wv_val (i l w : ℕ) (hi : i < s) (hl : l < s) (hw : w < s) :
    ((csv (fun p b => vl P x self R pfx [1, i, l, w, G + 1 + L, 1, 0, 8 + p, b]) W : ℕ) :
      ZMod (2 ^ W)) = (wvval A i l w : ZMod (2 ^ W)) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envWV env i l w (by simp [hs, hi]) (by simp [hs, hl]) (by simp [hs, hw])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  obtain ⟨c3, hctx⟩ := hgood
  have key := csDot_val P x self ctx R (t + 4) (pfx ++ [1, i, l, w]) GE LE WE _ _ _ G L W
    hG hL hW hWL e
    (fun u p j => xb i u p j)
    (fun u q j => vl P x self R pfx [0, G, 1, i, l, u, w, q, j])
    (fun u => decide (i < u ∧ u < s))
    (by
      intro s' k p b _ _ _ _
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, mkR, andE, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> simp_all)
    (by
      intro s' k p b _ _ hp hb hkb hm
      simp only [decide_eq_true_eq] at hm
      have hσ : lv0 R (pfx ++ [1, i, l, w]) s' k p b =
          padN R (pfx ++ [1, i, l, w, 0, s', k, 8 + p, b]) := by simp [lv0]
      rw [hσ, hctx]
      have e1 : (E.v (t + 1)).eval x.length (padN R (pfx ++ [1, i, l, w, 0, s', k, 8 + p, b])) = i := by
        simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; rfl
      have e2 : (dotI LE (.v (t + 4 + 2))).eval x.length
          (padN R (pfx ++ [1, i, l, w, 0, s', k, 8 + p, b])) = k / (2 * 2 ^ L) := by
        simp only [eval_dotI, E.eval, hL, Nat.add_assoc, Nat.reduceAdd, getD_padN_add R t pfx _ hlen]
        rfl
      have e3 : (E.c p).eval x.length (padN R (pfx ++ [1, i, l, w, 0, s', k, 8 + p, b])) = p := rfl
      have e4 : (dotJ LE (.v (t + 4 + 2))).eval x.length
          (padN R (pfx ++ [1, i, l, w, 0, s', k, 8 + p, b])) = k % 2 ^ L := by
        simp only [eval_dotJ, E.eval, hL, Nat.add_assoc, Nat.reduceAdd, getD_padN_add R t pfx _ hlen]
        rfl
      have h := hX ((t, berk t sE GE LE WE X) :: c3) [1, i, l, w, 0, s', k, 8 + p, b]
        (.v (t + 1)) (dotI LE (.v (t + 4 + 2))) (.c p) (dotJ LE (.v (t + 4 + 2)))
        (by rw [e1]; exact hi) (by rw [e2]; exact hm.2) (by rw [e3]; exact hp)
        (by rw [e4]; omega)
      rw [e1, e2, e3, e4] at h
      exact h)
    (by
      intro s' k p b _ _ hp hb hkb hm
      simp only [decide_eq_true_eq] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrMX hs hG hW env G i l (k / (2 * 2 ^ L)) w (k / 2 ^ L % 2) (b - k % 2 ^ L) le_rfl hi hl
          hm.2 hw (Nat.mod_lt _ (by omega)) (by omega)) ?_
      · simp only [rMX, berk, powBlk, loop4, walk, walkL, mxLeaf, List.map, E.eval, dotI, dotJ, dotQ,
          hL, hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd, List.getD_cons_succ,
          List.getD_cons_zero]
      · simp [lexS])
  rw [modEq_iff_zmod] at key
  have e1 : (fun p b => val P x self (padN R ((pfx ++ [1, i, l, w]) ++ csSumOut (G + 1 + L) p b))) =
      (fun p b => vl P x self R pfx [1, i, l, w, G + 1 + L, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut, List.append_assoc]
  rw [e1] at key
  push_cast at key
  rw [key]
  have hrw : ∀ j ∈ Finset.range (2 ^ G),
      (if decide (i < j ∧ j < s) = true then
        ((csv (fun p j' => xb i j p j') W : ℕ) : ZMod (2 ^ W)) *
        ((csv (fun q j' => vl P x self R pfx [0, G, 1, i, l, j, w, q, j']) W : ℕ) :
          ZMod (2 ^ W)) else 0) =
      (if j < s then (((if i < j then An A i j else 0) * Dn A i l j w : ℤ) : ZMod (2 ^ W)) else 0) := by
    intro j _
    by_cases hj : j < s
    · rw [if_pos hj]
      by_cases hij : i < j
      · rw [if_pos (by simp [hij, hj]), if_pos hij, hA_zmod A hA i j hi hj,
          mx_val hs hG hL hW env hX hsG hWL A hA i hi G le_rfl l j w hl hj hw (by omega)]
        push_cast; ring
      · rw [if_neg (by simp [hij]), if_neg hij]; simp
    · rw [if_neg (by simp [hj]), if_neg hj]
  rw [Finset.sum_congr rfl hrw, sum_range_mask _ _ hsG, wvval]
  push_cast; rfl
include hX in
theorem useX (c3 : List (ℕ × Block)) (rest : List ℕ) (eu ev ep eb : E) (vu vv vp vb : ℕ)
    (e1 : eu.eval x.length (padN R (pfx ++ rest)) = vu) (e2 : ev.eval x.length (padN R (pfx ++ rest)) = vv)
    (e3 : ep.eval x.length (padN R (pfx ++ rest)) = vp) (e4 : eb.eval x.length (padN R (pfx ++ rest)) = vb)
    (hu : vu < s) (hv : vv < s) (hp : vp < 2) (hb : vb < W) :
    ROk P x.length self (top ++ (t, berk t sE GE LE WE X) :: c3) R (padN R (pfx ++ rest)) (X eu ev ep eb) ∧
      refV P x self (top ++ (t, berk t sE GE LE WE X) :: c3) R (padN R (pfx ++ rest)) (X eu ev ep eb) =
        xb vu vv vp vb := by
  have h := hX ((t, berk t sE GE LE WE X) :: c3) rest eu ev ep eb (by rw [e1]; exact hu)
    (by rw [e2]; exact hv) (by rw [e3]; exact hp) (by rw [e4]; exact hb)
  rw [e1, e2, e3, e4] at h
  exact h
include hs hG hL hW env hX hsG hWL hA in
theorem tt_val (i l : ℕ) (hi : i < s) (hl : l < s) :
    ((csv (fun p b => vl P x self R pfx [2, i, l, G + 1 + L, 1, 0, 8 + p, b]) W : ℕ) :
      ZMod (2 ^ W)) = (tval A ⟨i, hi⟩ l : ZMod (2 ^ W)) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envTT env i l (by simp [hs, hi]) (by simp [hs, hl])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  obtain ⟨c3, hctx⟩ := hgood
  have key := csDot_val P x self ctx R (t + 3) (pfx ++ [2, i, l]) GE LE WE _ _ _ G L W
    hG hL hW hWL e
    (fun w p j => vl P x self R pfx [1, i, l, w, G + 1 + L, 1, 0, 8 + p, j])
    (fun w q j => xb w i q j)
    (fun w => decide (i < w ∧ w < s))
    (by
      intro s' k p b _ _ _ _
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append, mkR, andE, ltE, eval_dotI,
        E.eval, hL, hs, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
        List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> simp_all)
    (by
      intro s' k p b _ _ hp hb hkb hm
      simp only [decide_eq_true_eq] at hm
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrWV hs hG hL hW env i l (k / (2 * 2 ^ L)) p (k % 2 ^ L) hi hl hm.2 hp (by omega)) ?_
      · simp only [rWV, berk, loop3, walk, walkL, wvLeaf, csSum, List.map, E.eval, dotI, dotJ, hM,
          dotH, hL, hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
          List.getD_cons_succ, List.getD_cons_zero]
      · simp [lexS])
    (by
      intro s' k p b _ _ hp hb hkb hm
      simp only [decide_eq_true_eq] at hm
      have hσ : lv0 R (pfx ++ [2, i, l]) s' k p b = padN R (pfx ++ [2, i, l, 0, s', k, 8 + p, b]) := by
        simp [lv0]
      rw [hσ, hctx]
      refine useX hX c3 _ _ _ _ _ (k / (2 * 2 ^ L)) i (k / 2 ^ L % 2) (b - k % 2 ^ L) ?_ ?_ ?_ ?_
        hm.2 hi (Nat.mod_lt _ (by omega)) (by omega)
      · simp only [eval_dotI, E.eval, hL, Nat.add_assoc, Nat.reduceAdd, getD_padN_add R t pfx _ hlen]; rfl
      · simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; rfl
      · simp only [eval_dotQ, E.eval, hL, Nat.add_assoc, Nat.reduceAdd, getD_padN_add R t pfx _ hlen]; rfl
      · simp only [eval_dotJ, E.eval, hL, Nat.add_assoc, Nat.reduceAdd, getD_padN_add R t pfx _ hlen]; rfl)
  rw [modEq_iff_zmod] at key
  have e1 : (fun p b => val P x self (padN R ((pfx ++ [2, i, l]) ++ csSumOut (G + 1 + L) p b))) =
      (fun p b => vl P x self R pfx [2, i, l, G + 1 + L, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut, List.append_assoc]
  rw [e1] at key
  push_cast at key
  rw [key]
  have hrw : ∀ j ∈ Finset.range (2 ^ G),
      (if decide (i < j ∧ j < s) = true then
        ((csv (fun p j' => vl P x self R pfx [1, i, l, j, G + 1 + L, 1, 0, 8 + p, j']) W : ℕ) :
          ZMod (2 ^ W)) * ((csv (fun q j' => xb j i q j') W : ℕ) : ZMod (2 ^ W)) else 0) =
      (if j < s then ((wvval A i l j * (if i < j then An A j i else 0) : ℤ) : ZMod (2 ^ W)) else 0) := by
    intro j _
    by_cases hj : j < s
    · rw [if_pos hj]
      by_cases hij : i < j
      · rw [if_pos (by simp [hij, hj]), if_pos hij, hA_zmod A hA j i hj hi,
          wv_val hs hG hL hW env hX hsG hWL A hA i l j hi hl hj]
        push_cast; ring
      · rw [if_neg (by simp [hij]), if_neg hij]; simp
    · rw [if_neg (by simp [hj]), if_neg hj]
  rw [Finset.sum_congr rfl hrw, sum_range_mask _ _ hsG, tval_eq A i hi l]
  push_cast; rfl
include hs hG hL hW env hX hA in
theorem ng1_val (i : ℕ) (hi : i < s) :
    ((csv (fun p b => vl P x self R pfx [3, i, 1, 1, 0, 8 + p, b]) W : ℕ) : ZMod (2 ^ W)) =
      (-(An A i i) : ℤ) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envNG1 env i (by simp [hs, hi])
  obtain ⟨c3, hctx⟩ := hgood
  have key := csNeg_val P x self ctx R (t + 2) (pfx ++ [3, i]) WE _ W hW e (fun p b => xb i i p b)
    (by
      intro s' p b _ hp hb
      have hσ : lv0 R (pfx ++ [3, i]) s' 0 p b = padN R (pfx ++ [3, i, 0, s', 0, 8 + p, b]) := by
        simp [lv0]
      rw [hσ, hctx]
      refine useX hX c3 _ _ _ _ _ i i p b ?_ ?_ rfl ?_ hi hi hp hb
      · simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; rfl
      · simp only [E.eval]; rw [getD_padN_add R t pfx _ hlen]; rfl
      · simp only [E.eval, Nat.add_assoc, Nat.reduceAdd]; rw [getD_padN_add R t pfx _ hlen]; rfl)
  rw [modEq_iff_zmod] at key
  have e1 : (fun p b => val P x self (padN R ((pfx ++ [3, i]) ++ csSumOut 1 p b))) =
      (fun p b => vl P x self R pfx [3, i, 1, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut, List.append_assoc]
  rw [e1] at key
  push_cast at key
  rw [key, hA_zmod A hA i i hi hi]
  push_cast; rfl
include hs hG hL hW env hX hsG hWL hA in
theorem ng2_val (i l : ℕ) (hi : i < s) (hl : l < s) :
    ((csv (fun p b => vl P x self R pfx [4, i, l, 1, 1, 0, 8 + p, b]) W : ℕ) : ZMod (2 ^ W)) =
      (-(tval A ⟨i, hi⟩ l) : ℤ) := by
  have hlen := SubEnv.len env
  obtain ⟨ctx, hgood, e⟩ := envNG2 env i l (by simp [hs, hi]) (by simp [hs, hl])
  have hc := ctxFind_good (SubEnv.topLt env) hgood
  have key := csNeg_val P x self ctx R (t + 3) (pfx ++ [4, i, l]) WE _ W hW e
    (fun p b => vl P x self R pfx [2, i, l, G + 1 + L, 1, 0, 8 + p, b])
    (by
      intro s' p b _ hp hb
      simp only [lv0, List.append_assoc, List.cons_append, List.nil_append]
      refine ref_ok P x self ctx R t pfx _ _ hlen hc _ _ _ ?_
        (inrTT hs hG hL hW env i l p b hi hl hp hb) ?_
      · simp only [rTT, berk, loop2, walk, walkL, ttLeaf, csSum, List.map, E.eval, hM,
          dotH, hL, hG, getD_padN_add R t pfx _ hlen, Nat.add_assoc, Nat.reduceAdd,
          List.getD_cons_succ, List.getD_cons_zero]
      · simp [lexS])
  rw [modEq_iff_zmod] at key
  have e1 : (fun p b => val P x self (padN R ((pfx ++ [4, i, l]) ++ csSumOut 1 p b))) =
      (fun p b => vl P x self R pfx [4, i, l, 1, 1, 0, 8 + p, b]) := by
    funext p b; simp [vl, csSumOut, List.append_assoc]
  rw [e1] at key
  push_cast at key
  rw [key, tt_val hs hG hL hW env hX hsG hWL A hA i l hi hl]
  push_cast; rfl
end m3
end Berk
end UC
end CommutativeRankNC.Approximation
end


