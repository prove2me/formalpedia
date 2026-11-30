-- Prove2me | Definitions.hex_ff.hex_1a.Def_CommutativeRankNC_Approximation_L3_CSa
-- name    : CommutativeRankNC_Approximation_L3_CSa
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:57:16.353412+00:00
-- url     : https://prove2.me/theorems/ff1ac1d9-ebe6-582e-94f5-e40d79cb1c32
-- title:
--   Carry-save arithmetic blocks (part 1): leaf environments and the carry-save adder tree
-- statement:
--   Carry-save (CS) arithmetic for circuits given as block trees. An integer modulo $2^W$ is represented by two $W$-bit binary numbers whose sum is its value. This part introduces leaf environments (how a leaf of a block tree sees its own coordinates and neighbours), full adders, and the adder tree `csSum` which adds $2^h$ CS numbers modulo $2^W$ with depth $O(h)$: its output is congruent to the sum of the summands modulo $2^W$.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_8f.hex_a7.Def_CommutativeRankNC_Approximation_UC_Blk
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace CS
open Blk
def bvN (f : ℕ → Bool) (W : ℕ) : ℕ := ∑ b ∈ Finset.range W, if f b then 2 ^ b else 0
def csv (f : ℕ → ℕ → Bool) (W : ℕ) : ℕ := bvN (f 0) W + bvN (f 1) W
mutual
def ldepth : Block → List ℕ → ℕ
  | .leaf _ _, _ => 0
  | .seq _, [] => 0
  | .seq bs, c :: p => ldepthL bs c p + 1
  | .loop _ b, p => ldepth b p + 1
def ldepthL : List Block → ℕ → List ℕ → ℕ
  | [], _, _ => 0
  | b :: _, 0, p => ldepth b p
  | _ :: bs, c + 1, p => ldepthL bs c p
end
structure LeafEnv (P : Prog) (N slf : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ) (pfx : List ℕ)
    (dims : List E) (body : BBody) : Prop where
  len : pfx.length = t
  room : t + dims.length ≤ R
  find : ctxFind ctx t = some (.leaf dims body)
  inr : ∀ dq, List.Forall₂ (· < ·) dq (dims.map (E.eval N [])) →
    List.Forall₂ (· < ·) (padN R (pfx ++ dq)) ((declAt P slf).dimsN N)
  hval : ∀ x : List Bool, x.length = N → ∀ dq, List.Forall₂ (· < ·) dq (dims.map (E.eval N [])) →
    BOk P N slf ctx R (padN R (pfx ++ dq)) body →
    val P x slf (padN R (pfx ++ dq)) = bv P x slf ctx R (padN R (pfx ++ dq)) body
  hdep : ∀ dq, List.Forall₂ (· < ·) dq (dims.map (E.eval N [])) →
    BOk P N slf ctx R (padN R (pfx ++ dq)) body →
    dep P N slf (padN R (pfx ++ dq)) ≤ bd P N slf ctx R (padN R (pfx ++ dq)) body
def cpy (r : BRef) : BBody := .or r r
def bconst (e : E) : BBody := .ite (.c 0) e (.const true) (.const false)
def pw2c (a cap : E) : E := .pow2 (.lt a cap a cap)
def faBody (t : ℕ) (pre : List E) (g b : E) (A B C : BRef) : BBody :=
  let me : ℕ → E → BRef := fun j bb => .loc t [] (pre ++ [.c j, bb])
  .ite g (.c 1) (.or A B) <|
  .ite g (.c 2) (.and A B) <|
  .ite g (.c 3) (.not (me 1 b)) <|
  .ite g (.c 4) (.and (me 0 b) (me 2 b)) <|
  .ite g (.c 5) (.or (me 3 b) C) <|
  .ite g (.c 6) (.and (me 3 b) C) <|
  .ite g (.c 7) (.not (me 5 b)) <|
  .ite g (.c 8) (.or (me 1 b) (me 5 b)) <|
  .ite g (.c 9) (.and (me 4 b) (me 6 b)) <|
  .ite b (.c 1) (.const false) (cpy (me 7 (.sub b (.c 1))))
def csSumDims (hE WE : E) : List E := [.add hE (.c 1), .c 2, .pow2 hE, .c 10, WE]
def csSumBody (t : ℕ) (hE : E) (S : E → E → E → BBody) : BBody :=
  let l := E.v t
  let s := E.v (t + 1)
  let k := E.v (t + 2)
  let g := E.v (t + 3)
  let b := E.v (t + 4)
  let lm := E.sub l (.c 1)
  let nd : E → E → E → ℕ → BRef := fun l' s' k' p => .loc t [] [l', s', k', .c (8 + p), b]
  let k0 := E.mul (.c 2) k
  let k1 := E.add (.mul (.c 2) k) (.c 1)
  .ite l (.c 1)
    (.ite g (.c 8) (.const false) (.ite g (.c 9) (S k (.c 0) b) (S k (.c 1) b)))
    (.ite k (.div (.pow2 hE) (pw2c l hE))
      (.ite s (.c 1)
        (faBody t [l, s, k] g b (nd lm (.c 1) k0 0) (nd lm (.c 1) k0 1) (nd lm (.c 1) k1 0))
        (faBody t [l, s, k] g b (nd l (.c 0) k 0) (nd l (.c 0) k 1) (nd lm (.c 1) k1 1)))
      (.const false))
def csSum (t : ℕ) (hE WE : E) (S : E → E → E → BBody) : Block :=
  .leaf (csSumDims hE WE) (csSumBody t hE S)
def csSumOut (h p b : ℕ) : List ℕ := [h, 1, 0, 8 + p, b]
def lv0 (R : ℕ) (pfx : List ℕ) (s k p b : ℕ) : List ℕ := padN R (pfx ++ [0, s, k, 8 + p, b])
def dotH (hK LW : E) : E := .add hK (.add (.c 1) LW)
def dotI (LW k : E) : E := .div k (.mul (.c 2) (.pow2 LW))
def dotQ (LW k : E) : E := .mod (.div k (.pow2 LW)) (.c 2)
def dotJ (LW k : E) : E := .mod k (.pow2 LW)
def dotS (LW : E) (mk : E → E) (X Y : E → E → E → BRef) : E → E → E → BBody := fun k p b =>
  .ite (.c 0) (mk (dotI LW k))
    (.ite b (dotJ LW k) (.const false)
      (.and (X (dotI LW k) p (dotJ LW k)) (Y (dotI LW k) (dotQ LW k) (.sub b (dotJ LW k)))))
    (.const false)
def selS (mk : E → E) (sel : E → BRef) (X : E → E → E → BRef) : E → E → E → BBody := fun k p b =>
  .ite (.c 0) (mk k) (.and (sel k) (X k p b)) (.const false)
def sgnS (hE WE : E) (mk ng : E → E) (cE : E) (X : E → E → E → BRef) : E → E → E → BBody :=
  fun k p b =>
    .ite k (.sub (.pow2 hE) (.c 1))
      (.ite (.c 0) (mk k) (.ite (.c 0) (ng k) (.not (X k p b)) (cpy (X k p b))) (.const false))
      (.ite p (.c 1) (bconst (.mod (.div cE (pw2c b WE)) (.c 2))) (.const false))
def negS (X : E → E → BRef) : E → E → E → BBody := fun k p b =>
  .ite k (.c 1) (.not (X p b))
    (bconst (.lt p (.c 1) (.lt (.c 0) b (.lt b (.c 2) (.c 1) (.c 0)) (.c 0)) (.c 0)))
def csDims (WE : E) : List E := [.c 2, WE]
def csMaskBody (t : ℕ) (mk : E) (X : E → E → BRef) : BBody :=
  .ite (.c 0) mk (cpy (X (.v t) (.v (t + 1)))) (.const false)
def csConstBody (t : ℕ) (WE VE : E) : BBody :=
  .ite (.v t) (.c 1) (bconst (.mod (.div VE (pw2c (.v (t + 1)) WE)) (.c 2))) (.const false)
def csBinDims (LE WE : E) : List E := [.add (.mul (.c 2) LE) (.c 3), .c 5, WE]
def csBinBody (t : ℕ) (LE WE : E) (X : E → E → BRef) : BBody :=
  let r := E.v t
  let g := E.v (t + 1)
  let i := E.v (t + 2)
  let me : E → ℕ → E → BRef := fun rr gg ii => .loc t [] [rr, .c gg, ii]
  let rm := E.sub r (.c 1)
  let sh := pw2c rm LE
  let sh' := pw2c (.sub r (.add LE (.c 2))) LE
  let im := E.sub i (.c 1)
  let L1 := E.add LE (.c 1)
  let L2 := E.add (.mul (.c 2) LE) (.c 1)
  let row0 : BBody :=
    .ite g (.c 1) (.or (X (.c 0) i) (X (.c 1) i)) <|
    .ite g (.c 2) (.and (X (.c 0) i) (X (.c 1) i)) <|
    .ite g (.c 3) (.not (me r 1 i)) <|
    .ite g (.c 4) (.and (me r 0 i) (me r 2 i)) (.const false)
  let scanRow : BBody :=
    .ite i sh
      (.ite g (.c 1) (.const false) <| .ite g (.c 2) (cpy (me rm 1 i)) <|
        .ite g (.c 3) (.const false) <| .ite g (.c 4) (cpy (me rm 3 i)) (.const false))
      (.ite g (.c 1) (.and (me rm 3 i) (me rm 1 (.sub i sh))) <|
        .ite g (.c 2) (.or (me rm 1 i) (me r 0 i)) <|
        .ite g (.c 3) (.const false) <|
        .ite g (.c 4) (.and (me rm 3 i) (me rm 3 (.sub i sh))) (.const false))
  let sumRow : BBody :=
    .ite i (.c 1)
      (.ite g (.c 3) (.const false) <| .ite g (.c 4) (cpy (me (.c 0) 3 i)) (.const false))
      (.ite g (.c 1) (.or (me (.c 0) 3 i) (me LE 1 im)) <|
        .ite g (.c 2) (.and (me (.c 0) 3 i) (me LE 1 im)) <|
        .ite g (.c 3) (.not (me r 1 i)) <|
        .ite g (.c 4) (.and (me r 0 i) (me r 2 i)) (.const false))
  let orRow : BBody :=
    .ite g (.c 3) (.const false) <| .ite g (.c 4)
      (.ite i sh' (cpy (me rm 3 i)) (.or (me rm 3 i) (me rm 3 (.sub i sh')))) (.const false)
  let magRow : BBody :=
    .ite i (.c 1)
      (.ite g (.c 4) (.const false) (cpy (me L1 3 i)))
      (.ite g (.c 1) (.and (me L1 3 (.sub WE (.c 1))) (me L2 3 im)) <|
        .ite g (.c 2) (.or (me L1 3 i) (me r 0 i)) <|
        .ite g (.c 3) (.and (me L1 3 i) (me r 0 i)) <|
        .ite g (.c 4) (.not (me r 2 i)) (.and (me r 1 i) (me r 3 i)))
  .ite r (.c 1) row0 <|
  .ite r L1 scanRow <|
  .ite r (.add LE (.c 2)) sumRow <|
  .ite r (.add (.mul (.c 2) LE) (.c 2)) orRow magRow
def csBin (t : ℕ) (LE WE : E) (X : E → E → BRef) : Block :=
  .leaf (csBinDims LE WE) (csBinBody t LE WE X)
end CS
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem padN_eq (R : ℕ) (l : List ℕ) : padN R l = l ++ List.replicate (R - l.length) 0 := rfl
theorem padN_getD_lt_proof (R : ℕ) (pfx l : List ℕ) (i : ℕ) (hi : i < pfx.length) :
    (padN R (pfx ++ l)).getD i 0 = pfx.getD i 0 := by
  simp only [padN, List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left hi]
theorem padN_getD_add_proof (R : ℕ) (pfx l : List ℕ) (j : ℕ) :
    (padN R (pfx ++ l)).getD (pfx.length + j) 0 = l.getD j 0 := by
  simp only [padN, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  by_cases hj : j < l.length
  · rw [List.getD_append _ _ _ _ hj]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default l 0 (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
theorem eval_v_pad (N R : ℕ) (pfx l : List ℕ) (j : ℕ) :
    (E.v (pfx.length + j)).eval N (padN R (pfx ++ l)) = l.getD j 0 := by
  simp only [E.eval]; exact padN_getD_add_proof R pfx l j
theorem eval_v_pad0 (N R : ℕ) (pfx l : List ℕ) :
    (E.v pfx.length).eval N (padN R (pfx ++ l)) = l.getD 0 0 := by
  simpa using eval_v_pad N R pfx l 0
mutual
theorem coords_append : ∀ (b : Block) (p dpre pfx dq : List ℕ), coords b p dpre = some pfx →
    coords b p (dpre ++ dq) = some (pfx ++ dq)
  | .leaf _ _, [], dpre, pfx, dq, h => by simp [coords] at h ⊢; exact h ▸ rfl
  | .leaf _ _, _ :: _, _, _, _, h => by simp [coords] at h
  | .seq _, [], _, _, _, h => by simp [coords] at h
  | .seq bs, c :: p, dpre, pfx, dq, h => by
    simp only [coords, Option.map_eq_some_iff] at h ⊢
    obtain ⟨cs, h1, rfl⟩ := h
    exact ⟨cs ++ dq, coordsL_append bs c p dpre cs dq h1, rfl⟩
  | .loop _ _, _, [], _, _, h => by simp [coords] at h
  | .loop _ b, p, i :: dpre, pfx, dq, h => by
    simp only [coords, Option.map_eq_some_iff, List.cons_append] at h ⊢
    obtain ⟨cs, h1, rfl⟩ := h
    exact ⟨cs ++ dq, coords_append b p dpre cs dq h1, rfl⟩
theorem coordsL_append : ∀ (bs : List Block) (c : ℕ) (p dpre pfx dq : List ℕ),
    coordsL bs c p dpre = some pfx → coordsL bs c p (dpre ++ dq) = some (pfx ++ dq)
  | [], _, _, _, _, _, h => by simp [coordsL] at h
  | b :: _, 0, p, dpre, pfx, dq, h => by
    simp only [coordsL] at h ⊢; exact coords_append b p dpre pfx dq h
  | _ :: bs, c + 1, p, dpre, pfx, dq, h => by
    simp only [coordsL] at h ⊢; exact coordsL_append bs c p dpre pfx dq h
end
theorem fidx_eq_proof (root : Block) (path dpre pfx dq : List ℕ)
    (hc : coords root path dpre = some pfx) :
    fidx root path (dpre ++ dq) = padN (rank root) (pfx ++ dq) := by
  simp [fidx, coords_append root path dpre pfx dq hc]
mutual
theorem leaf_room : ∀ (b : Block) (p : List ℕ) (dims : List E) (body : BBody),
    leafAt b p = some (dims, body) → ldepth b p + dims.length ≤ rank b
  | .leaf d bo, [], dims, body, h => by
    simp only [leafAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [ldepth, rank]
  | .leaf _ _, _ :: _, _, _, h => by simp [leafAt] at h
  | .seq _, [], _, _, h => by simp [leafAt] at h
  | .seq bs, c :: p, dims, body, h => by
    simp only [leafAt] at h
    have := leafL_room bs c p dims body h
    simp only [ldepth, rank]; omega
  | .loop _ b, p, dims, body, h => by
    simp only [leafAt] at h
    have := leaf_room b p dims body h
    simp only [ldepth, rank]; omega
theorem leafL_room : ∀ (bs : List Block) (c : ℕ) (p : List ℕ) (dims : List E) (body : BBody),
    leafAtL bs c p = some (dims, body) → ldepthL bs c p + dims.length ≤ rankL bs
  | [], _, _, _, _, h => by simp [leafAtL] at h
  | b :: bs, 0, p, dims, body, h => by
    simp only [leafAtL] at h
    have := leaf_room b p dims body h
    simp only [ldepthL, rankL]; omega
  | b :: bs, c + 1, p, dims, body, h => by
    simp only [leafAtL] at h
    have := leafL_room bs c p dims body h
    simp only [ldepthL, rankL]; omega
end
theorem ctxFind_cons (d t : ℕ) (nd : Block) (ctx : List (ℕ × Block)) :
    ctxFind ((d, nd) :: ctx) t = if d = t then some nd else ctxFind ctx t := by
  unfold ctxFind
  rw [List.find?_cons]
  by_cases h : d = t
  · simp [h]
  · have : (d == t) = false := by simp [h]
    simp [h, this]
mutual
theorem ctxFind_pathCtx : ∀ (d : ℕ) (b : Block) (p : List ℕ) (dims : List E) (body : BBody),
    leafAt b p = some (dims, body) → ctxFind (pathCtx d b p) (d + ldepth b p) = some (.leaf dims body)
  | d, .leaf d' bo, [], dims, body, h => by
    simp only [leafAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [pathCtx, ldepth, ctxFind_cons]
  | _, .leaf _ _, _ :: _, _, _, h => by simp [leafAt] at h
  | _, .seq _, [], _, _, h => by simp [leafAt] at h
  | d, .seq bs, c :: p, dims, body, h => by
    simp only [leafAt] at h
    have := ctxFindL_pathCtx (d + 1) bs c p dims body h
    simp only [pathCtx, ldepth, ctxFind_cons]
    rw [if_neg (by omega), show d + (ldepthL bs c p + 1) = d + 1 + ldepthL bs c p by omega]
    exact this
  | d, .loop cnt b, p, dims, body, h => by
    simp only [leafAt] at h
    have := ctxFind_pathCtx (d + 1) b p dims body h
    simp only [pathCtx, ldepth, ctxFind_cons]
    rw [if_neg (by omega), show d + (ldepth b p + 1) = d + 1 + ldepth b p by omega]
    exact this
theorem ctxFindL_pathCtx : ∀ (d : ℕ) (bs : List Block) (c : ℕ) (p : List ℕ) (dims : List E)
    (body : BBody), leafAtL bs c p = some (dims, body) →
    ctxFind (pathCtxL d bs c p) (d + ldepthL bs c p) = some (.leaf dims body)
  | _, [], _, _, _, _, h => by simp [leafAtL] at h
  | d, b :: _, 0, p, dims, body, h => by
    simp only [leafAtL] at h; simp only [pathCtxL, ldepthL]; exact ctxFind_pathCtx d b p dims body h
  | d, _ :: bs, c + 1, p, dims, body, h => by
    simp only [leafAtL] at h; simp only [pathCtxL, ldepthL]; exact ctxFindL_pathCtx d bs c p dims body h
end
theorem leafEnv_of_proof (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (path dpre pfx : List ℕ) (dims : List E)
    (body : BBody) (hleaf : leafAt root path = some (dims, body))
    (hc : coords root path dpre = some pfx) (hlen : pfx.length = ldepth root path)
    (hin : ∀ dq, List.Forall₂ (· < ·) dq (dims.map (E.eval N [])) →
      InRange N root path (dpre ++ dq)) :
    LeafEnv P N self (pathCtx 0 root path) (rank root) (ldepth root path) pfx dims body := by
  have hd : declAt P self = root.compile self := by simp [declAt, List.getD, hP]
  refine ⟨hlen, leaf_room root path dims body hleaf, ?_, ?_, ?_, ?_⟩
  · simpa using ctxFind_pathCtx 0 root path dims body hleaf
  · intro dq hdq
    rw [← fidx_eq_proof root path dpre pfx dq hc, hd]
    exact fidx_forall₂ root self N path _ (hin dq hdq)
  · intro x hx dq hdq hok
    subst hx
    rw [← fidx_eq_proof root path dpre pfx dq hc] at hok ⊢
    exact blk_val P x self root hP path _ (hin dq hdq) dims body hleaf hok
  · intro dq hdq hok
    rw [← fidx_eq_proof root path dpre pfx dq hc] at hok ⊢
    exact blk_dep P N self root hP path _ (hin dq hdq) dims body hleaf hok
def red (N : ℕ) (σ : List ℕ) : BBody → BBody
  | .ite e₁ e₂ t f => if e₁.eval N σ < e₂.eval N σ then red N σ t else red N σ f
  | b => b
section
variable (P : Prog) (self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ)
theorem bok_red (N : ℕ) : ∀ b : BBody, BOk P N self ctx R σ b ↔ BOk P N self ctx R σ (red N σ b)
  | .const _ => Iff.rfl
  | .not _ => Iff.rfl
  | .and _ _ => Iff.rfl
  | .or _ _ => Iff.rfl
  | .ite e₁ e₂ t f => by
    simp only [BOk, red]
    split_ifs
    · exact bok_red N t
    · exact bok_red N f
theorem bv_red (x : List Bool) : ∀ b : BBody, bv P x self ctx R σ b = bv P x self ctx R σ (red x.length σ b)
  | .const _ => rfl
  | .not _ => rfl
  | .and _ _ => rfl
  | .or _ _ => rfl
  | .ite e₁ e₂ t f => by
    simp only [bv, red]
    split_ifs
    · exact bv_red x t
    · exact bv_red x f
theorem bd_red (N : ℕ) : ∀ b : BBody, bd P N self ctx R σ b = bd P N self ctx R σ (red N σ b)
  | .const _ => rfl
  | .not _ => rfl
  | .and _ _ => rfl
  | .or _ _ => rfl
  | .ite e₁ e₂ t f => by
    simp only [bd, red]
    split_ifs
    · exact bd_red N t
    · exact bd_red N f
end
theorem lexLt_app_left : ∀ (p a b : List ℕ), lexLt a b → lexLt (p ++ a) (p ++ b)
  | [], _, _, h => h
  | i :: p, a, b, h => Or.inr ⟨rfl, lexLt_app_left p a b h⟩
theorem lexLt_app_right : ∀ (a b u v : List ℕ), lexLt a b → a.length = b.length →
    lexLt (a ++ u) (b ++ v)
  | _, [], _, _, h, _ => by simp [lexLt] at h
  | [], _ :: _, _, _, _, hl => by simp at hl
  | i :: a, j :: b, u, v, h, hl => by
    simp only [lexLt, List.cons_append] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, lexLt_app_right a b u v h (by simpa using hl)⟩
theorem lexLt_pad (R : ℕ) (pfx a b : List ℕ) (h : lexLt a b) (hl : a.length = b.length) :
    lexLt (padN R (pfx ++ a)) (padN R (pfx ++ b)) := by
  simp only [padN, List.append_assoc]
  exact lexLt_app_left pfx _ _ (lexLt_app_right a b _ _ h hl)
abbrev InD (N : ℕ) (dims : List E) (dq : List ℕ) : Prop :=
  List.Forall₂ (· < ·) dq (dims.map (E.eval N []))
section env
variable {P : Prog} {N self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {dims : List E} {body : BBody}
theorem range_pfx (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) :
    (List.range t).map (fun i => (padN R (pfx ++ dq)).getD i 0) = pfx := by
  apply List.ext_getElem
  · simp [env.len]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [padN_getD_lt_proof R pfx dq i (by simpa [env.len] using h1)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem locTarget_self (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (d : List E) :
    locTarget ctx R N (padN R (pfx ++ dq)) t [] d =
      some (padN R (pfx ++ d.map (E.eval N (padN R (pfx ++ dq))))) := by
  simp only [locTarget, env.find, walk, range_pfx env dq]
theorem refV_self (env : LeafEnv P N self ctx R t pfx dims body) (x : List Bool) (hx : x.length = N)
    (dq : List ℕ) (d : List E) :
    refV P x self ctx R (padN R (pfx ++ dq)) (.loc t [] d) =
      val P x self (padN R (pfx ++ d.map (E.eval N (padN R (pfx ++ dq))))) := by
  subst hx
  simp only [refV, locTarget_self env dq d]
theorem refD_self (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (d : List E) :
    refD P N self ctx R (padN R (pfx ++ dq)) (.loc t [] d) =
      dep P N self (padN R (pfx ++ d.map (E.eval N (padN R (pfx ++ dq))))) := by
  simp only [refD, locTarget_self env dq d]
theorem rok_self (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (d : List E)
    (e : List ℕ) (he : d.map (E.eval N (padN R (pfx ++ dq))) = e) (hdq : InD N dims dq)
    (hi : InD N dims e) (hl : lexLt e dq) :
    ROk P N self ctx R (padN R (pfx ++ dq)) (.loc t [] d) := by
  refine ⟨_, locTarget_self env dq d, ?_, ?_⟩
  · rw [he]; exact env.inr e hi
  · rw [he]; exact lexLt_pad R pfx e dq hl (by rw [hi.length_eq, hdq.length_eq])
theorem gate_ext (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (b' : BBody) (hred : red N (padN R (pfx ++ dq)) body = red N (padN R (pfx ++ dq)) b')
    (hok : BOk P N self ctx R (padN R (pfx ++ dq)) b') :
    (∀ x : List Bool, x.length = N →
      val P x self (padN R (pfx ++ dq)) = bv P x self ctx R (padN R (pfx ++ dq)) b') ∧
    dep P N self (padN R (pfx ++ dq)) ≤ bd P N self ctx R (padN R (pfx ++ dq)) b' := by
  have hok' : BOk P N self ctx R (padN R (pfx ++ dq)) body := by
    rw [bok_red, hred, ← bok_red]; exact hok
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [env.hval x hx dq hdq hok', bv_red, hx, hred, ← hx, ← bv_red]
  · calc dep P N self (padN R (pfx ++ dq)) ≤ bd P N self ctx R (padN R (pfx ++ dq)) body :=
          env.hdep dq hdq hok'
      _ = _ := by rw [bd_red, hred, ← bd_red]
theorem gate_false (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (hred : red N (padN R (pfx ++ dq)) body = .const false) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) = false) ∧
    dep P N self (padN R (pfx ++ dq)) = 0 := by
  have := gate_ext env dq hdq (.const false) (by rw [hred]; rfl) trivial
  exact ⟨fun x hx => by rw [this.1 x hx]; rfl, Nat.le_zero.1 this.2⟩
theorem gate_or (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (d1 d2 : List E) (hred : red N (padN R (pfx ++ dq)) body = .or (.loc t [] d1) (.loc t [] d2))
    (e1 e2 : List ℕ) (h1 : d1.map (E.eval N (padN R (pfx ++ dq))) = e1)
    (h2 : d2.map (E.eval N (padN R (pfx ++ dq))) = e2) (hi1 : InD N dims e1) (hi2 : InD N dims e2)
    (hl1 : lexLt e1 dq) (hl2 : lexLt e2 dq) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) =
      (val P x self (padN R (pfx ++ e1)) || val P x self (padN R (pfx ++ e2)))) ∧
    dep P N self (padN R (pfx ++ dq)) ≤
      max (dep P N self (padN R (pfx ++ e1))) (dep P N self (padN R (pfx ++ e2))) + 1 := by
  have := gate_ext env dq hdq (.or (.loc t [] d1) (.loc t [] d2)) (by rw [hred]; rfl)
    ⟨rok_self env dq d1 e1 h1 hdq hi1 hl1, rok_self env dq d2 e2 h2 hdq hi2 hl2⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [this.1 x hx]; simp only [bv, refV_self env x hx, h1, h2]
  · have h := this.2; simp only [bd, refD_self env, h1, h2] at h; exact h
theorem gate_and (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (d1 d2 : List E) (hred : red N (padN R (pfx ++ dq)) body = .and (.loc t [] d1) (.loc t [] d2))
    (e1 e2 : List ℕ) (h1 : d1.map (E.eval N (padN R (pfx ++ dq))) = e1)
    (h2 : d2.map (E.eval N (padN R (pfx ++ dq))) = e2) (hi1 : InD N dims e1) (hi2 : InD N dims e2)
    (hl1 : lexLt e1 dq) (hl2 : lexLt e2 dq) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) =
      (val P x self (padN R (pfx ++ e1)) && val P x self (padN R (pfx ++ e2)))) ∧
    dep P N self (padN R (pfx ++ dq)) ≤
      max (dep P N self (padN R (pfx ++ e1))) (dep P N self (padN R (pfx ++ e2))) + 1 := by
  have := gate_ext env dq hdq (.and (.loc t [] d1) (.loc t [] d2)) (by rw [hred]; rfl)
    ⟨rok_self env dq d1 e1 h1 hdq hi1 hl1, rok_self env dq d2 e2 h2 hdq hi2 hl2⟩
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [this.1 x hx]; simp only [bv, refV_self env x hx, h1, h2]
  · have h := this.2; simp only [bd, refD_self env, h1, h2] at h; exact h
theorem gate_not (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (d1 : List E) (hred : red N (padN R (pfx ++ dq)) body = .not (.loc t [] d1))
    (e1 : List ℕ) (h1 : d1.map (E.eval N (padN R (pfx ++ dq))) = e1) (hi1 : InD N dims e1)
    (hl1 : lexLt e1 dq) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) =
      !(val P x self (padN R (pfx ++ e1)))) ∧
    dep P N self (padN R (pfx ++ dq)) ≤ dep P N self (padN R (pfx ++ e1)) + 1 := by
  have := gate_ext env dq hdq (.not (.loc t [] d1)) (by rw [hred]; rfl)
    (rok_self env dq d1 e1 h1 hdq hi1 hl1)
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [this.1 x hx]; simp only [bv, refV_self env x hx, h1]
  · have h := this.2; simp only [bd, refD_self env, h1] at h; exact h
theorem gate_cpy (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (d1 : List E) (hred : red N (padN R (pfx ++ dq)) body = cpy (.loc t [] d1))
    (e1 : List ℕ) (h1 : d1.map (E.eval N (padN R (pfx ++ dq))) = e1) (hi1 : InD N dims e1)
    (hl1 : lexLt e1 dq) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) =
      val P x self (padN R (pfx ++ e1))) ∧
    dep P N self (padN R (pfx ++ dq)) ≤ dep P N self (padN R (pfx ++ e1)) + 1 := by
  have := gate_or env dq hdq d1 d1 hred e1 e1 h1 h1 hi1 hi1 hl1 hl1
  exact ⟨fun x hx => by rw [this.1 x hx]; simp, by simpa using this.2⟩
end env
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem leafEnv_of (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (path dpre pfx : List ℕ) (dims : List E)
    (body : BBody) (hleaf : leafAt root path = some (dims, body))
    (hc : coords root path dpre = some pfx) (hlen : pfx.length = ldepth root path)
    (hin : ∀ dq, List.Forall₂ (· < ·) dq (dims.map (E.eval N [])) →
      InRange N root path (dpre ++ dq)) :
    LeafEnv P N self (pathCtx 0 root path) (rank root) (ldepth root path) pfx dims body  :=
  @CommutativeRankNC.Approximation.UC.CS.leafEnv_of_proof P N self root hP path dpre pfx dims body hleaf hc hlen hin
theorem fidx_eq (root : Block) (path dpre pfx dq : List ℕ) (hc : coords root path dpre = some pfx) :
    fidx root path (dpre ++ dq) = padN (rank root) (pfx ++ dq)  :=
  @CommutativeRankNC.Approximation.UC.CS.fidx_eq_proof root path dpre pfx dq hc
theorem padN_getD_lt (R : ℕ) (pfx l : List ℕ) (i : ℕ) (hi : i < pfx.length) :
    (padN R (pfx ++ l)).getD i 0 = pfx.getD i 0  :=
  @CommutativeRankNC.Approximation.UC.CS.padN_getD_lt_proof R pfx l i hi
theorem padN_getD_add (R : ℕ) (pfx l : List ℕ) (j : ℕ) :
    (padN R (pfx ++ l)).getD (pfx.length + j) 0 = l.getD j 0  :=
  @CommutativeRankNC.Approximation.UC.CS.padN_getD_add_proof R pfx l j
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem bvN_succ (f : ℕ → Bool) (W : ℕ) :
    bvN f (W + 1) = bvN f W + (if f W then 2 ^ W else 0) := by
  simp [bvN, Finset.sum_range_succ]
theorem bvN_congr (f g : ℕ → Bool) (W : ℕ) (h : ∀ b < W, f b = g b) : bvN f W = bvN g W := by
  unfold bvN
  exact Finset.sum_congr rfl (fun b hb => by rw [h b (Finset.mem_range.1 hb)])
theorem fa_arith (F : ℕ → ℕ → Bool) (A B C : ℕ → Bool) (W0 : ℕ)
    (h8 : ∀ b < W0, F 8 b = xor (xor (A b) (B b)) (C b))
    (h7 : ∀ b < W0, F 7 b = ((A b && B b) || (xor (A b) (B b) && C b)))
    (h9 : ∀ b < W0, F 9 b = if b < 1 then false else F 7 (b - 1)) :
    ∀ W ≤ W0, bvN (F 8) W + bvN (F 9) W + (if W = 0 then 0 else if F 7 (W - 1) then 2 ^ W else 0) =
      bvN A W + bvN B W + bvN C W := by
  intro W
  induction W with
  | zero => intro _; simp [bvN]
  | succ W ih =>
    intro hW
    have ih := ih (by omega)
    rw [bvN_succ, bvN_succ, bvN_succ, bvN_succ, bvN_succ, h8 W (by omega), h9 W (by omega),
      if_neg (by omega : W + 1 ≠ 0), Nat.add_sub_cancel, h7 W (by omega)]
    have hp : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [pow_succ]; ring
    rw [hp]
    rcases Nat.eq_zero_or_pos W with rfl | hpos
    · simp only [bvN, Finset.range_zero, Finset.sum_empty, zero_add] at ih ⊢
      cases A 0 <;> cases B 0 <;> cases C 0 <;> simp
    · rw [if_neg (by omega : ¬ W < 1)]
      rw [if_neg (by omega : W ≠ 0)] at ih
      generalize F 7 (W - 1) = m at ih ⊢
      cases A W <;> cases B W <;> cases C W <;> cases m <;> simp at ih ⊢ <;> omega
theorem fa_modeq (F : ℕ → ℕ → Bool) (A B C : ℕ → Bool) (W : ℕ)
    (h0 : ∀ b < W, F 0 b = (A b || B b)) (h1 : ∀ b < W, F 1 b = (A b && B b))
    (h2 : ∀ b < W, F 2 b = !F 1 b) (h3 : ∀ b < W, F 3 b = (F 0 b && F 2 b))
    (h4 : ∀ b < W, F 4 b = (F 3 b || C b)) (h5 : ∀ b < W, F 5 b = (F 3 b && C b))
    (h6 : ∀ b < W, F 6 b = !F 5 b) (h7 : ∀ b < W, F 7 b = (F 1 b || F 5 b))
    (h8 : ∀ b < W, F 8 b = (F 4 b && F 6 b))
    (h9 : ∀ b < W, F 9 b = if b < 1 then false else F 7 (b - 1)) :
    (csv (fun p b => F (8 + p) b) W : ℤ) ≡ bvN A W + bvN B W + bvN C W [ZMOD 2 ^ W] := by
  have h8' : ∀ b < W, F 8 b = xor (xor (A b) (B b)) (C b) := by
    intro b hb
    rw [h8 b hb, h4 b hb, h6 b hb, h5 b hb, h3 b hb, h0 b hb, h2 b hb, h1 b hb]
    cases A b <;> cases B b <;> cases C b <;> rfl
  have h7' : ∀ b < W, F 7 b = ((A b && B b) || (xor (A b) (B b) && C b)) := by
    intro b hb
    rw [h7 b hb, h5 b hb, h3 b hb, h0 b hb, h2 b hb, h1 b hb]
    cases A b <;> cases B b <;> cases C b <;> rfl
  have key := fa_arith F A B C W h8' h7' h9 W le_rfl
  have e : csv (fun p b => F (8 + p) b) W = bvN (F 8) W + bvN (F 9) W := rfl
  rw [e, Int.modEq_iff_dvd]
  have : ((bvN A W + bvN B W + bvN C W : ℕ) : ℤ) - ((bvN (F 8) W + bvN (F 9) W : ℕ) : ℤ) =
      ((if W = 0 then 0 else if F 7 (W - 1) then 2 ^ W else 0 : ℕ) : ℤ) := by
    rw [← key]; push_cast; ring
  push_cast at this ⊢
  rw [this]
  split_ifs <;> simp
theorem fa_depth (Fd : ℕ → ℕ → ℕ) (Ad Bd Cd : ℕ → ℕ) (W E0 : ℕ)
    (hA : ∀ b < W, Ad b ≤ E0) (hB : ∀ b < W, Bd b ≤ E0) (hC : ∀ b < W, Cd b ≤ E0)
    (d0 : ∀ b < W, Fd 0 b ≤ max (Ad b) (Bd b) + 1) (d1 : ∀ b < W, Fd 1 b ≤ max (Ad b) (Bd b) + 1)
    (d2 : ∀ b < W, Fd 2 b ≤ Fd 1 b + 1) (d3 : ∀ b < W, Fd 3 b ≤ max (Fd 0 b) (Fd 2 b) + 1)
    (d4 : ∀ b < W, Fd 4 b ≤ max (Fd 3 b) (Cd b) + 1) (d5 : ∀ b < W, Fd 5 b ≤ max (Fd 3 b) (Cd b) + 1)
    (d6 : ∀ b < W, Fd 6 b ≤ Fd 5 b + 1) (d7 : ∀ b < W, Fd 7 b ≤ max (Fd 1 b) (Fd 5 b) + 1)
    (d8 : ∀ b < W, Fd 8 b ≤ max (Fd 4 b) (Fd 6 b) + 1)
    (d9 : ∀ b < W, Fd 9 b ≤ if b < 1 then 0 else Fd 7 (b - 1) + 1) :
    ∀ b < W, Fd 7 b ≤ E0 + 5 ∧ Fd 8 b ≤ E0 + 6 ∧ Fd 9 b ≤ E0 + 6 := by
  have g7 : ∀ b < W, Fd 7 b ≤ E0 + 5 := by
    intro b hb
    have := hA b hb; have := hB b hb; have := hC b hb
    have := d0 b hb; have := d1 b hb; have := d2 b hb; have := d3 b hb; have := d5 b hb
    have := d7 b hb
    omega
  intro b hb
  refine ⟨g7 b hb, ?_, ?_⟩
  · have := hA b hb; have := hB b hb; have := hC b hb
    have := d0 b hb; have := d1 b hb; have := d2 b hb; have := d3 b hb; have := d4 b hb
    have := d5 b hb; have := d6 b hb; have := d8 b hb
    omega
  · have := d9 b hb
    split_ifs at this with h
    · omega
    · have := g7 (b - 1) (by omega); omega
section fagen
variable {P : Prog} {N self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {dims : List E} {body : BBody}
theorem fa_gen (env : LeafEnv P N self ctx R t pfx dims body) (u : List ℕ) (pre : List E)
    (gE bE : E) (W : ℕ) (dA dB dC : List E) (eA eB eC : ℕ → List ℕ)
    (hpre : ∀ g b, g < 10 → b < W → pre.map (E.eval N (padN R (pfx ++ (u ++ [g, b])))) = u)
    (hgE : ∀ g b, g < 10 → b < W → gE.eval N (padN R (pfx ++ (u ++ [g, b]))) = g)
    (hbE : ∀ g b, g < 10 → b < W → bE.eval N (padN R (pfx ++ (u ++ [g, b]))) = b)
    (hin : ∀ g b, g < 10 → b < W → InD N dims (u ++ [g, b]))
    (hred : ∀ g b, g < 10 → b < W → red N (padN R (pfx ++ (u ++ [g, b]))) body =
      red N (padN R (pfx ++ (u ++ [g, b])))
        (faBody t pre gE bE (.loc t [] dA) (.loc t [] dB) (.loc t [] dC)))
    (hA : ∀ g b, g < 10 → b < W → dA.map (E.eval N (padN R (pfx ++ (u ++ [g, b])))) = eA b)
    (hB : ∀ g b, g < 10 → b < W → dB.map (E.eval N (padN R (pfx ++ (u ++ [g, b])))) = eB b)
    (hC : ∀ g b, g < 10 → b < W → dC.map (E.eval N (padN R (pfx ++ (u ++ [g, b])))) = eC b)
    (hiA : ∀ b < W, InD N dims (eA b)) (hiB : ∀ b < W, InD N dims (eB b))
    (hiC : ∀ b < W, InD N dims (eC b))
    (hlA : ∀ g b, g < 10 → b < W → lexLt (eA b) (u ++ [g, b]))
    (hlB : ∀ g b, g < 10 → b < W → lexLt (eB b) (u ++ [g, b]))
    (hlC : ∀ g b, g < 10 → b < W → lexLt (eC b) (u ++ [g, b])) :
    (∀ x : List Bool, x.length = N →
      (csv (fun p b => val P x self (padN R (pfx ++ (u ++ [8 + p, b])))) W : ℤ) ≡
        bvN (fun b => val P x self (padN R (pfx ++ eA b))) W +
        bvN (fun b => val P x self (padN R (pfx ++ eB b))) W +
        bvN (fun b => val P x self (padN R (pfx ++ eC b))) W [ZMOD 2 ^ W]) ∧
    (∀ E0, (∀ b < W, dep P N self (padN R (pfx ++ eA b)) ≤ E0 ∧
        dep P N self (padN R (pfx ++ eB b)) ≤ E0 ∧ dep P N self (padN R (pfx ++ eC b)) ≤ E0) →
      ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ (u ++ [8 + p, b]))) ≤ E0 + 6) := by
  have hme : ∀ g b (j : ℕ), g < 10 → b < W →
      (pre ++ [.c j, bE]).map (E.eval N (padN R (pfx ++ (u ++ [g, b])))) = u ++ [j, b] := by
    intro g b j hg hb
    simp [List.map_append, hpre g b hg hb, E.eval, hbE g b hg hb]
  have hme' : ∀ g b, g < 10 → b < W →
      (pre ++ [E.c 7, E.sub bE (E.c 1)]).map (E.eval N (padN R (pfx ++ (u ++ [g, b])))) =
        u ++ [7, b - 1] := by
    intro g b hg hb
    simp [List.map_append, hpre g b hg hb, E.eval, hbE g b hg hb]
  have hlt : ∀ (j g b b' : ℕ), j < g → lexLt (u ++ [j, b']) (u ++ [g, b]) :=
    fun j g b b' h => lexLt_app_left u _ _ (Or.inl h)
  have rd : ∀ g b, g < 10 → b < W → red N (padN R (pfx ++ (u ++ [g, b]))) body =
      red N (padN R (pfx ++ (u ++ [g, b])))
        (if g = 0 then .or (.loc t [] dA) (.loc t [] dB)
         else if g = 1 then .and (.loc t [] dA) (.loc t [] dB)
         else if g = 2 then .not (.loc t [] (pre ++ [.c 1, bE]))
         else if g = 3 then .and (.loc t [] (pre ++ [.c 0, bE])) (.loc t [] (pre ++ [.c 2, bE]))
         else if g = 4 then .or (.loc t [] (pre ++ [.c 3, bE])) (.loc t [] dC)
         else if g = 5 then .and (.loc t [] (pre ++ [.c 3, bE])) (.loc t [] dC)
         else if g = 6 then .not (.loc t [] (pre ++ [.c 5, bE]))
         else if g = 7 then .or (.loc t [] (pre ++ [.c 1, bE])) (.loc t [] (pre ++ [.c 5, bE]))
         else if g = 8 then .and (.loc t [] (pre ++ [.c 4, bE])) (.loc t [] (pre ++ [.c 6, bE]))
         else if b < 1 then .const false else cpy (.loc t [] (pre ++ [E.c 7, E.sub bE (E.c 1)]))) := by
    intro g b hg hb
    rw [hred g b hg hb]
    have h1 := hgE g b hg hb
    have h2 := hbE g b hg hb
    interval_cases g <;> simp [faBody, red, E.eval, h1, h2] <;> split_ifs <;> simp_all [red]
  have G0 := fun b (hb : b < W) => gate_or env _ (hin 0 b (by norm_num) hb) dA dB
    (by simpa [red] using rd 0 b (by norm_num) hb) _ _ (hA 0 b (by norm_num) hb) (hB 0 b (by norm_num) hb)
    (hiA b hb) (hiB b hb) (hlA 0 b (by norm_num) hb) (hlB 0 b (by norm_num) hb)
  have G1 := fun b (hb : b < W) => gate_and env _ (hin 1 b (by norm_num) hb) dA dB
    (by simpa [red] using rd 1 b (by norm_num) hb) _ _ (hA 1 b (by norm_num) hb) (hB 1 b (by norm_num) hb)
    (hiA b hb) (hiB b hb) (hlA 1 b (by norm_num) hb) (hlB 1 b (by norm_num) hb)
  have G2 := fun b (hb : b < W) => gate_not env _ (hin 2 b (by norm_num) hb) _
    (by simpa [red] using rd 2 b (by norm_num) hb) _ (hme 2 b 1 (by norm_num) hb)
    (hin 1 b (by norm_num) hb) (hlt 1 2 b b (by norm_num))
  have G3 := fun b (hb : b < W) => gate_and env _ (hin 3 b (by norm_num) hb) _ _
    (by simpa [red] using rd 3 b (by norm_num) hb) _ _ (hme 3 b 0 (by norm_num) hb) (hme 3 b 2 (by norm_num) hb)
    (hin 0 b (by norm_num) hb) (hin 2 b (by norm_num) hb) (hlt 0 3 b b (by norm_num))
    (hlt 2 3 b b (by norm_num))
  have G4 := fun b (hb : b < W) => gate_or env _ (hin 4 b (by norm_num) hb) _ dC
    (by simpa [red] using rd 4 b (by norm_num) hb) _ _ (hme 4 b 3 (by norm_num) hb) (hC 4 b (by norm_num) hb)
    (hin 3 b (by norm_num) hb) (hiC b hb) (hlt 3 4 b b (by norm_num)) (hlC 4 b (by norm_num) hb)
  have G5 := fun b (hb : b < W) => gate_and env _ (hin 5 b (by norm_num) hb) _ dC
    (by simpa [red] using rd 5 b (by norm_num) hb) _ _ (hme 5 b 3 (by norm_num) hb) (hC 5 b (by norm_num) hb)
    (hin 3 b (by norm_num) hb) (hiC b hb) (hlt 3 5 b b (by norm_num)) (hlC 5 b (by norm_num) hb)
  have G6 := fun b (hb : b < W) => gate_not env _ (hin 6 b (by norm_num) hb) _
    (by simpa [red] using rd 6 b (by norm_num) hb) _ (hme 6 b 5 (by norm_num) hb)
    (hin 5 b (by norm_num) hb) (hlt 5 6 b b (by norm_num))
  have G7 := fun b (hb : b < W) => gate_or env _ (hin 7 b (by norm_num) hb) _ _
    (by simpa [red] using rd 7 b (by norm_num) hb) _ _ (hme 7 b 1 (by norm_num) hb) (hme 7 b 5 (by norm_num) hb)
    (hin 1 b (by norm_num) hb) (hin 5 b (by norm_num) hb) (hlt 1 7 b b (by norm_num))
    (hlt 5 7 b b (by norm_num))
  have G8 := fun b (hb : b < W) => gate_and env _ (hin 8 b (by norm_num) hb) _ _
    (by simpa [red] using rd 8 b (by norm_num) hb) _ _ (hme 8 b 4 (by norm_num) hb) (hme 8 b 6 (by norm_num) hb)
    (hin 4 b (by norm_num) hb) (hin 6 b (by norm_num) hb) (hlt 4 8 b b (by norm_num))
    (hlt 6 8 b b (by norm_num))
  have G9 : ∀ b < W,
      (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ (u ++ [9, b]))) =
        if b < 1 then false else val P x self (padN R (pfx ++ (u ++ [7, b - 1])))) ∧
      dep P N self (padN R (pfx ++ (u ++ [9, b]))) ≤
        if b < 1 then 0 else dep P N self (padN R (pfx ++ (u ++ [7, b - 1]))) + 1 := by
    intro b hb
    by_cases h0 : b < 1
    · have := gate_false env _ (hin 9 b (by norm_num) hb) (by simpa [h0, red, cpy] using rd 9 b (by norm_num) hb)
      simp only [h0, if_true]
      exact ⟨this.1, this.2.le⟩
    · have := gate_cpy env _ (hin 9 b (by norm_num) hb) _
        (by simpa [h0, red, cpy] using rd 9 b (by norm_num) hb) _ (hme' 9 b (by norm_num) hb)
        (hin 7 (b - 1) (by norm_num) (by omega)) (hlt 7 9 b (b - 1) (by norm_num))
      simp only [h0, if_false]
      exact this
  refine ⟨fun x hx => ?_, fun E0 hE0 => ?_⟩
  · exact fa_modeq (fun g b => val P x self (padN R (pfx ++ (u ++ [g, b])))) _ _ _ W
      (fun b hb => (G0 b hb).1 x hx) (fun b hb => (G1 b hb).1 x hx) (fun b hb => (G2 b hb).1 x hx)
      (fun b hb => (G3 b hb).1 x hx) (fun b hb => (G4 b hb).1 x hx) (fun b hb => (G5 b hb).1 x hx)
      (fun b hb => (G6 b hb).1 x hx) (fun b hb => (G7 b hb).1 x hx) (fun b hb => (G8 b hb).1 x hx)
      (fun b hb => (G9 b hb).1 x hx)
  · have := fa_depth (fun g b => dep P N self (padN R (pfx ++ (u ++ [g, b]))))
      (fun b => dep P N self (padN R (pfx ++ eA b))) (fun b => dep P N self (padN R (pfx ++ eB b)))
      (fun b => dep P N self (padN R (pfx ++ eC b))) W E0
      (fun b hb => (hE0 b hb).1) (fun b hb => (hE0 b hb).2.1) (fun b hb => (hE0 b hb).2.2)
      (fun b hb => (G0 b hb).2) (fun b hb => (G1 b hb).2) (fun b hb => (G2 b hb).2)
      (fun b hb => (G3 b hb).2) (fun b hb => (G4 b hb).2) (fun b hb => (G5 b hb).2)
      (fun b hb => (G6 b hb).2) (fun b hb => (G7 b hb).2) (fun b hb => (G8 b hb).2)
      (fun b hb => (G9 b hb).2)
    intro p hp b hb
    interval_cases p
    · exact (this b hb).2.1
    · exact (this b hb).2.2
end fagen
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem pad_get_add (R : ℕ) (pfx l : List ℕ) (j : ℕ) :
    (padN R (pfx ++ l))[pfx.length + j]?.getD 0 = l.getD j 0 := by
  have := padN_getD_add_proof R pfx l j
  rwa [List.getD_eq_getElem?_getD] at this
theorem pad_get_zero (R : ℕ) (pfx l : List ℕ) :
    (padN R (pfx ++ l))[pfx.length]?.getD 0 = l.getD 0 0 := by
  simpa using pad_get_add R pfx l 0
section csSum
variable {P : Prog} {N self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {hE WE : E} {S : E → E → E → BBody} {h W : ℕ}
theorem inD_sum (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W) (l s k g b : ℕ) :
    InD N (csSumDims hE WE) [l, s, k, g, b] ↔ l < h + 1 ∧ s < 2 ∧ k < 2 ^ h ∧ g < 10 ∧ b < W := by
  simp [InD, csSumDims, E.eval, hh, hW]
theorem pow_node (l k : ℕ) (hl1 : 1 ≤ l) (hlh : l ≤ h) (hk : k < 2 ^ (h - l)) :
    2 * k + 1 < 2 ^ (h - (l - 1)) ∧ 2 ^ (h - (l - 1)) ≤ 2 ^ h ∧ 2 ^ (h - l) ≤ 2 ^ h := by
  have e : h - (l - 1) = h - l + 1 := by omega
  refine ⟨?_, Nat.pow_le_pow_right (by norm_num) (by omega), Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  rw [e, pow_succ]; omega
theorem kcond (l k : ℕ) (hlh : l ≤ h) (hk : k < 2 ^ (h - l)) :
    k < 2 ^ h / 2 ^ (if l < h then l else h) := by
  have : (if l < h then l else h) = l := by split_ifs <;> omega
  rw [this, Nat.pow_div hlh (by norm_num)]; exact hk
theorem csSum_lv0 (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S))
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W) (s k p b : ℕ) (hs : s < 2)
    (hk : k < 2 ^ h) (hp : p < 2) (hb : b < W)
    (hok : BOk P N self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4)))) :
    (∀ x : List Bool, x.length = N → val P x self (lv0 R pfx s k p b) =
      bv P x self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4)))) ∧
    dep P N self (lv0 R pfx s k p b) ≤ bd P N self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) := by
  have ht := env.len; subst ht
  refine gate_ext env [0, s, k, 8 + p, b] ((inD_sum hh hW _ _ _ _ _).2 ⟨by omega, hs, hk, by omega, hb⟩)
    _ ?_ hok
  interval_cases p <;> simp [csSumBody, red, E.eval, pad_get_add, pad_get_zero]
theorem csSum_fa0 (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S))
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W) (l k : ℕ) (hl1 : 1 ≤ l) (hlh : l ≤ h)
    (hk : k < 2 ^ (h - l)) :
    (∀ x : List Bool, x.length = N →
      (csv (fun p b => val P x self (padN R (pfx ++ [l, 0, k, 8 + p, b]))) W : ℤ) ≡
        bvN (fun b => val P x self (padN R (pfx ++ [l - 1, 1, 2 * k, 8, b]))) W +
        bvN (fun b => val P x self (padN R (pfx ++ [l - 1, 1, 2 * k, 9, b]))) W +
        bvN (fun b => val P x self (padN R (pfx ++ [l - 1, 1, 2 * k + 1, 8, b]))) W [ZMOD 2 ^ W]) ∧
    (∀ E0, (∀ b < W, dep P N self (padN R (pfx ++ [l - 1, 1, 2 * k, 8, b])) ≤ E0 ∧
        dep P N self (padN R (pfx ++ [l - 1, 1, 2 * k, 9, b])) ≤ E0 ∧
        dep P N self (padN R (pfx ++ [l - 1, 1, 2 * k + 1, 8, b])) ≤ E0) →
      ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ [l, 0, k, 8 + p, b])) ≤ E0 + 6) := by
  have ht := env.len; subst ht
  obtain ⟨n1, n2, n3⟩ := pow_node l k hl1 hlh hk
  have hkc := kcond l k hlh hk
  have hkc2 : ¬ (2 ^ h / (if l < h then 2 ^ l else 2 ^ h) ≤ k) := by
    have : (if l < h then 2 ^ l else 2 ^ h) = 2 ^ (if l < h then l else h) := by split_ifs <;> rfl
    rw [this]; omega
  have hin : ∀ s k' g b, s < 2 → k' < 2 ^ h → g < 10 → b < W →
      InD N (csSumDims hE WE) ([l - 1, s, k'] ++ [g, b]) := fun s k' g b h1 h2 h3 h4 =>
    (inD_sum hh hW _ _ _ _ _).2 ⟨by omega, h1, h2, h3, h4⟩
  have := fa_gen env [l, 0, k] [.v pfx.length, .v (pfx.length + 1), .v (pfx.length + 2)]
    (.v (pfx.length + 3)) (.v (pfx.length + 4)) W
    [.sub (.v pfx.length) (.c 1), .c 1, .mul (.c 2) (.v (pfx.length + 2)), .c 8, .v (pfx.length + 4)]
    [.sub (.v pfx.length) (.c 1), .c 1, .mul (.c 2) (.v (pfx.length + 2)), .c 9, .v (pfx.length + 4)]
    [.sub (.v pfx.length) (.c 1), .c 1, .add (.mul (.c 2) (.v (pfx.length + 2))) (.c 1), .c 8,
      .v (pfx.length + 4)]
    (fun b => [l - 1, 1, 2 * k, 8, b]) (fun b => [l - 1, 1, 2 * k, 9, b])
    (fun b => [l - 1, 1, 2 * k + 1, 8, b])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b hg hb => (inD_sum hh hW _ _ _ _ _).2 ⟨by omega, by omega, by omega, hg, hb⟩)
    (fun g b hg hb => by
      simp [csSumBody, red, E.eval, pad_get_add, pad_get_zero, lv0, pw2c, hh, show ¬ l < 1 by omega, hkc2])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun b hb => hin 1 _ 8 b (by norm_num) (by omega) (by norm_num) hb)
    (fun b hb => hin 1 _ 9 b (by norm_num) (by omega) (by norm_num) hb)
    (fun b hb => hin 1 _ 8 b (by norm_num) (by omega) (by norm_num) hb)
    (fun g b _ _ => Or.inl (by omega)) (fun g b _ _ => Or.inl (by omega))
    (fun g b _ _ => Or.inl (by omega))
  simpa using this
theorem csSum_fa1 (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S))
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W) (l k : ℕ) (hl1 : 1 ≤ l) (hlh : l ≤ h)
    (hk : k < 2 ^ (h - l)) :
    (∀ x : List Bool, x.length = N →
      (csv (fun p b => val P x self (padN R (pfx ++ [l, 1, k, 8 + p, b]))) W : ℤ) ≡
        bvN (fun b => val P x self (padN R (pfx ++ [l, 0, k, 8, b]))) W +
        bvN (fun b => val P x self (padN R (pfx ++ [l, 0, k, 9, b]))) W +
        bvN (fun b => val P x self (padN R (pfx ++ [l - 1, 1, 2 * k + 1, 9, b]))) W [ZMOD 2 ^ W]) ∧
    (∀ E0, (∀ b < W, dep P N self (padN R (pfx ++ [l, 0, k, 8, b])) ≤ E0 ∧
        dep P N self (padN R (pfx ++ [l, 0, k, 9, b])) ≤ E0 ∧
        dep P N self (padN R (pfx ++ [l - 1, 1, 2 * k + 1, 9, b])) ≤ E0) →
      ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ [l, 1, k, 8 + p, b])) ≤ E0 + 6) := by
  have ht := env.len; subst ht
  obtain ⟨n1, n2, n3⟩ := pow_node l k hl1 hlh hk
  have hkc := kcond l k hlh hk
  have hkc2 : ¬ (2 ^ h / (if l < h then 2 ^ l else 2 ^ h) ≤ k) := by
    have : (if l < h then 2 ^ l else 2 ^ h) = 2 ^ (if l < h then l else h) := by split_ifs <;> rfl
    rw [this]; omega
  have := fa_gen env [l, 1, k] [.v pfx.length, .v (pfx.length + 1), .v (pfx.length + 2)]
    (.v (pfx.length + 3)) (.v (pfx.length + 4)) W
    [.v pfx.length, .c 0, .v (pfx.length + 2), .c 8, .v (pfx.length + 4)]
    [.v pfx.length, .c 0, .v (pfx.length + 2), .c 9, .v (pfx.length + 4)]
    [.sub (.v pfx.length) (.c 1), .c 1, .add (.mul (.c 2) (.v (pfx.length + 2))) (.c 1), .c 9,
      .v (pfx.length + 4)]
    (fun b => [l, 0, k, 8, b]) (fun b => [l, 0, k, 9, b])
    (fun b => [l - 1, 1, 2 * k + 1, 9, b])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b hg hb => (inD_sum hh hW _ _ _ _ _).2 ⟨by omega, by omega, by omega, hg, hb⟩)
    (fun g b hg hb => by
      simp [csSumBody, red, E.eval, pad_get_add, pad_get_zero, lv0, pw2c, hh, show ¬ l < 1 by omega, hkc2])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun g b _ _ => by simp [E.eval, pad_get_add, pad_get_zero])
    (fun b hb => (inD_sum hh hW _ _ _ _ _).2 ⟨by omega, by omega, by omega, by omega, hb⟩)
    (fun b hb => (inD_sum hh hW _ _ _ _ _).2 ⟨by omega, by omega, by omega, by omega, hb⟩)
    (fun b hb => (inD_sum hh hW _ _ _ _ _).2 ⟨by omega, by omega, by omega, by omega, hb⟩)
    (fun g b _ _ => Or.inr ⟨rfl, Or.inl (by omega)⟩) (fun g b _ _ => Or.inr ⟨rfl, Or.inl (by omega)⟩)
    (fun g b _ _ => Or.inl (by omega))
  simpa using this
end csSum
theorem csSum_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (S : E → E → E → BBody) (h W : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S))
    (bit : ℕ → ℕ → ℕ → Bool) (z : ℕ → ℤ)
    (hS : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      BOk P x.length self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      bv P x self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) = bit k p b)
    (hz : ∀ k < 2 ^ h, (csv (bit k) W : ℤ) ≡ z k [ZMOD 2 ^ W]) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut h p b))) W : ℤ) ≡
      ∑ k ∈ Finset.range (2 ^ h), z k [ZMOD 2 ^ W] := by
  have key : ∀ l, l ≤ h → ∀ k < 2 ^ (h - l),
      (csv (fun p b => val P x self (padN R (pfx ++ [l, 1, k, 8 + p, b]))) W : ℤ) ≡
        ∑ j ∈ Finset.range (2 ^ l), z (k * 2 ^ l + j) [ZMOD 2 ^ W] := by
    intro l
    induction l with
    | zero =>
      intro _ k hk
      simp only [Nat.sub_zero] at hk
      have e : csv (fun p b => val P x self (padN R (pfx ++ [0, 1, k, 8 + p, b]))) W =
          csv (bit k) W := by
        unfold csv
        congr 1 <;> apply bvN_congr <;> intro b hb
        · have h1 := hS 1 k 0 b (by norm_num) hk (by norm_num) hb
          have := (csSum_lv0 env hh hW 1 k 0 b (by norm_num) hk (by norm_num) hb h1.1).1 x rfl
          exact this.trans h1.2
        · have h1 := hS 1 k 1 b (by norm_num) hk (by norm_num) hb
          have := (csSum_lv0 env hh hW 1 k 1 b (by norm_num) hk (by norm_num) hb h1.1).1 x rfl
          exact this.trans h1.2
      rw [e]; simpa using hz k hk
    | succ l ih =>
      intro hl k hk
      have f0 := (csSum_fa0 env hh hW (l + 1) k (by omega) hl hk).1 x rfl
      have f1 := (csSum_fa1 env hh hW (l + 1) k (by omega) hl hk).1 x rfl
      have hk2 : 2 * k + 1 < 2 ^ (h - l) := by
        have := (pow_node (h := h) (l + 1) k (by omega) hl hk).1
        simpa using this
      have i0 := ih (by omega) (2 * k) (by omega)
      have i1 := ih (by omega) (2 * k + 1) hk2
      simp only [Nat.add_sub_cancel] at f0 f1
      simp only [csv, Nat.add_zero, Nat.reduceAdd, Nat.cast_add] at f0 f1 i0 i1 ⊢
      have hs : ∑ j ∈ Finset.range (2 ^ (l + 1)), z (k * 2 ^ (l + 1) + j) =
          ∑ j ∈ Finset.range (2 ^ l), z (2 * k * 2 ^ l + j) +
            ∑ j ∈ Finset.range (2 ^ l), z ((2 * k + 1) * 2 ^ l + j) := by
        rw [show 2 ^ (l + 1) = 2 ^ l + 2 ^ l by ring, Finset.sum_range_add]
        congr 1
        · apply Finset.sum_congr rfl; intro j _; congr 1; ring
        · apply Finset.sum_congr rfl; intro j _; congr 1; ring
      rw [hs]
      refine f1.trans ?_
      refine (Int.ModEq.add_right _ f0).trans ?_
      have := Int.ModEq.add i0 i1
      refine Int.ModEq.trans ?_ this
      apply Int.modEq_iff_dvd.2; ring_nf; simp
  have := key h le_rfl 0 (by simp)
  simpa [csSumOut] using this
theorem csSum_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (S : E → E → E → BBody) (h W : ℕ)
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S)) (D : ℕ)
    (hS : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      BOk P N self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      bd P N self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut h p b)) ≤ D + 12 * h := by
  have key : ∀ l, l ≤ h → ∀ k < 2 ^ (h - l), ∀ p < 2, ∀ b < W,
      dep P N self (padN R (pfx ++ [l, 1, k, 8 + p, b])) ≤ D + 12 * l := by
    intro l
    induction l with
    | zero =>
      intro _ k hk p hp b hb
      simp only [Nat.sub_zero] at hk
      have h1 := hS 1 k p b (by norm_num) hk hp hb
      have := (csSum_lv0 env hh hW 1 k p b (by norm_num) hk hp hb h1.1).2
      simp only [lv0] at this h1; omega
    | succ l ih =>
      intro hl k hk
      have hk2 : 2 * k + 1 < 2 ^ (h - l) := by
        have := (pow_node (h := h) (l + 1) k (by omega) hl hk).1
        simpa using this
      have f0 := (csSum_fa0 env hh hW (l + 1) k (by omega) hl hk).2 (D + 12 * l)
        (fun b hb => by
          simp only [Nat.add_sub_cancel]
          exact ⟨ih (by omega) (2 * k) (by omega) 0 (by norm_num) b hb,
            ih (by omega) (2 * k) (by omega) 1 (by norm_num) b hb,
            ih (by omega) (2 * k + 1) hk2 0 (by norm_num) b hb⟩)
      have f1 := (csSum_fa1 env hh hW (l + 1) k (by omega) hl hk).2 (D + 12 * l + 6)
        (fun b hb => by
          simp only [Nat.add_sub_cancel]
          refine ⟨f0 0 (by norm_num) b hb, f0 1 (by norm_num) b hb, ?_⟩
          have := ih (by omega) (2 * k + 1) hk2 1 (by norm_num) b hb
          simp only [Nat.reduceAdd] at this ⊢
          omega)
      intro p hp b hb
      have := f1 p hp b hb
      omega
  intro p hp b hb
  simpa [csSumOut] using key h le_rfl 0 (by simp) p hp b hb
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csSum_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (S : E → E → E → BBody) (h W : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S))
    (bit : ℕ → ℕ → ℕ → Bool) (z : ℕ → ℤ)
    (hS : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      BOk P x.length self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      bv P x self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) = bit k p b)
    (hz : ∀ k < 2 ^ h, (csv (bit k) W : ℤ) ≡ z k [ZMOD 2 ^ W]) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut h p b))) W : ℤ) ≡
      ∑ k ∈ Finset.range (2 ^ h), z k [ZMOD 2 ^ W]  :=
  @CommutativeRankNC.Approximation.UC.CS.csSum_val_proof P x self ctx R t pfx hE WE S h W hh hW env bit z hS hz
theorem csSum_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (S : E → E → E → BBody) (h W : ℕ)
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE S)) (D : ℕ)
    (hS : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      BOk P N self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      bd P N self ctx R (lv0 R pfx s k p b) (S (.v (t + 2)) (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut h p b)) ≤ D + 12 * h  :=
  @CommutativeRankNC.Approximation.UC.CS.csSum_dep_proof P N self ctx R t pfx hE WE S h W hh hW env D hS
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
theorem bvN_zero (f : ℕ → Bool) : bvN f 0 = 0 := by simp [bvN]
theorem bvN_false (W : ℕ) : bvN (fun _ => false) W = 0 := by simp [bvN]
theorem bvN_add (f : ℕ → Bool) (m d : ℕ) :
    bvN f (m + d) = bvN f m + 2 ^ m * bvN (fun c => f (m + c)) d := by
  simp only [bvN, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro c _
  split_ifs <;> simp [pow_add]
theorem bvN_lt (f : ℕ → Bool) (W : ℕ) : bvN f W < 2 ^ W := by
  induction W with
  | zero => simp [bvN]
  | succ W ih => rw [bvN_succ, pow_succ]; split_ifs <;> omega
theorem bvN_not (f : ℕ → Bool) (W : ℕ) : bvN (fun b => !f b) W + bvN f W + 1 = 2 ^ W := by
  induction W with
  | zero => simp [bvN]
  | succ W ih => rw [bvN_succ, bvN_succ, pow_succ]; cases f W <;> simp <;> omega
theorem bvN_divmod (C W : ℕ) : bvN (fun b => decide (C / 2 ^ b % 2 = 1)) W = C % 2 ^ W := by
  induction W with
  | zero => simp [bvN, Nat.mod_one]
  | succ W ih =>
    rw [bvN_succ, ih, Nat.mod_pow_succ]
    have : C / 2 ^ W % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : C / 2 ^ W % 2 = 1 <;> simp [h]
    omega
theorem bvN_mod (f : ℕ → Bool) (W d : ℕ) : (bvN f (W + d) : ℤ) ≡ bvN f W [ZMOD 2 ^ W] := by
  rw [bvN_add, Int.modEq_iff_dvd]; push_cast; exact ⟨-(bvN (fun c => f (W + c)) d : ℤ), by ring⟩
theorem bvN_shift (f : ℕ → Bool) (a : Bool) (j W : ℕ) :
    (bvN (fun b => decide (j ≤ b) && a && f (b - j)) W : ℤ) ≡
      (if a then 2 ^ j * (bvN f W : ℤ) else 0) [ZMOD 2 ^ W] := by
  by_cases hj : W ≤ j
  · have : bvN (fun b => decide (j ≤ b) && a && f (b - j)) W = 0 := by
      unfold bvN; apply Finset.sum_eq_zero; intro b hb
      simp only [Finset.mem_range] at hb; simp [show ¬ j ≤ b by omega]
    rw [this, Int.modEq_iff_dvd]
    split_ifs
    · rw [Nat.cast_zero, sub_zero]
      exact Dvd.dvd.mul_right (pow_dvd_pow (2 : ℤ) hj) _
    · simp
  · obtain ⟨d, rfl⟩ : ∃ d, W = j + d := ⟨W - j, by omega⟩
    rw [bvN_add]
    have h0 : bvN (fun b => decide (j ≤ b) && a && f (b - j)) j = 0 := by
      unfold bvN; apply Finset.sum_eq_zero; intro b hb
      simp only [Finset.mem_range] at hb; simp [show ¬ j ≤ b by omega]
    have h1 : bvN (fun c => decide (j ≤ j + c) && a && f (j + c - j)) d =
        if a then bvN f d else 0 := by
      cases a
      · simp [bvN_false]
      · simp
    rw [h0, h1]
    cases a
    · simp
    · simp only [if_true, zero_add]
      push_cast
      have := bvN_mod f d j
      rw [add_comm d j] at this
      rw [Int.modEq_iff_dvd] at this ⊢
      obtain ⟨c, hc⟩ := this
      refine ⟨-c, ?_⟩
      rw [pow_add, ← mul_sub, show (bvN f (j + d) : ℤ) - bvN f d = -(2 ^ d * c) by linarith]; ring
theorem sum_range_mul' (f : ℕ → ℤ) (a b : ℕ) :
    ∑ k ∈ Finset.range (a * b), f k = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
theorem modEq_sum (n : ℤ) (s : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Int.ModEq.add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))
end CommutativeRankNC.Approximation.UC.CS
end


