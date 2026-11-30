-- Prove2me | Definitions.hex_8f.hex_a7.Def_CommutativeRankNC_Approximation_UC_Blk
-- name    : CommutativeRankNC_Approximation_UC_Blk
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:21:25.582057+00:00
-- url     : https://prove2.me/theorems/8fa72829-51c9-5fe4-adc2-147944c5ce50
-- title:
--   Block trees: nested loops of arrays compiled into one array
-- statement:
--   Block trees (leaves with dimensions and gate bodies, sequences, and loops with a counted index) are compiled into a single flat array of an array program, coordinates being padded with zeros.
--
--   The value of an element is the body of its leaf evaluated on the referenced elements (references may point to the same leaf, an earlier leaf, an earlier loop iteration, another array, or the input), and its depth is bounded in the same way. Size bounds for `BoundedBy` follow from bounds on the leaf expressions. This lets iterative algorithms (loops of rounds) be written as one array.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_6c.hex_a1.Def_CommutativeRankNC_Approximation_UC_Sem
section
namespace CommutativeRankNC.Approximation
namespace UC
inductive BRef where
  | inp : E → BRef
  | ext : ℕ → List E → BRef
  | loc : ℕ → List ℕ → List E → BRef
inductive BBody where
  | const : Bool → BBody
  | not : BRef → BBody
  | and : BRef → BRef → BBody
  | or : BRef → BRef → BBody
  | ite : E → E → BBody → BBody → BBody
inductive Block where
  | leaf : List E → BBody → Block
  | seq : List Block → Block
  | loop : E → Block → Block
namespace Blk
def emax (a b : E) : E := .lt a b b a
def zipMax : List E → List E → List E
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => emax x y :: zipMax xs ys
mutual
def rank : Block → ℕ
  | .leaf dims _ => dims.length
  | .seq bs => rankL bs + 1
  | .loop _ b => rank b + 1
def rankL : List Block → ℕ
  | [] => 0
  | b :: bs => max (rank b) (rankL bs)
end
mutual
def fdims : Block → List E
  | .leaf dims _ => dims
  | .seq bs => .c bs.length :: fdimsL bs
  | .loop cnt b => cnt :: fdims b
def fdimsL : List Block → List E
  | [] => []
  | b :: bs => zipMax (fdims b) (fdimsL bs)
end
def flatDims (root : Block) : List E := (fdims root).map fun e => emax e (.c 1)
def padE (R : ℕ) (es : List E) : List E := es ++ List.replicate (R - es.length) (.c 0)
def padN (R : ℕ) (l : List ℕ) : List ℕ := l ++ List.replicate (R - l.length) 0
mutual
def walk : Block → List ℕ → List E → List E
  | .leaf _ _, _, dyn => dyn
  | .seq _, [], _ => []
  | .seq bs, c :: p, dyn => .c c :: walkL bs c p dyn
  | .loop _ _, _, [] => []
  | .loop _ b, p, i :: dyn => i :: walk b p dyn
def walkL : List Block → ℕ → List ℕ → List E → List E
  | [], _, _, _ => []
  | b :: _, 0, p, dyn => walk b p dyn
  | _ :: bs, c + 1, p, dyn => walkL bs c p dyn
end
def ctxFind (ctx : List (ℕ × Block)) (t : ℕ) : Option Block :=
  (ctx.find? fun q => q.1 == t).map Prod.snd
def cref (self R : ℕ) (ctx : List (ℕ × Block)) : BRef → Ref
  | .inp e => .inp e
  | .ext a es => .arr a es
  | .loc t p d =>
    match ctxFind ctx t with
    | some nd => .arr self (padE R ((List.range t).map E.v ++ walk nd p d))
    | none => .arr self (List.replicate (R + 1) (.c 0))
def cbody (self R : ℕ) (ctx : List (ℕ × Block)) : BBody → Body
  | .const b => .const b
  | .not r => .not (cref self R ctx r)
  | .and r s => .and (cref self R ctx r) (cref self R ctx s)
  | .or r s => .or (cref self R ctx r) (cref self R ctx s)
  | .ite e₁ e₂ t f => .ite e₁ e₂ (cbody self R ctx t) (cbody self R ctx f)
def disp (d i : ℕ) : List Body → Body
  | [] => .const false
  | [b] => b
  | b :: b' :: bs => .ite (.v d) (.c (i + 1)) b (disp d (i + 1) (b' :: bs))
mutual
def go (self R : ℕ) (ctx : List (ℕ × Block)) (d : ℕ) : Block → Body
  | .leaf dims body => cbody self R (ctx ++ [(d, .leaf dims body)]) body
  | .seq bs => disp d 0 (goL self R (ctx ++ [(d, .seq bs)]) (d + 1) bs)
  | .loop cnt b => go self R (ctx ++ [(d, .loop cnt b)]) (d + 1) b
def goL (self R : ℕ) (ctx : List (ℕ × Block)) (d : ℕ) : List Block → List Body
  | [] => []
  | b :: bs => go self R ctx d b :: goL self R ctx d bs
end
end Blk
open Blk in
def Block.compile (root : Block) (self : ℕ) : Decl :=
  ⟨flatDims root, go self (rank root) [] 0 root⟩
namespace Blk
mutual
def leafAt : Block → List ℕ → Option (List E × BBody)
  | .leaf dims body, [] => some (dims, body)
  | .leaf _ _, _ :: _ => none
  | .seq _, [] => none
  | .seq bs, c :: p => leafAtL bs c p
  | .loop _ b, p => leafAt b p
def leafAtL : List Block → ℕ → List ℕ → Option (List E × BBody)
  | [], _, _ => none
  | b :: _, 0, p => leafAt b p
  | _ :: bs, c + 1, p => leafAtL bs c p
end
mutual
def coords : Block → List ℕ → List ℕ → Option (List ℕ)
  | .leaf _ _, [], dyn => some dyn
  | .leaf _ _, _ :: _, _ => none
  | .seq _, [], _ => none
  | .seq bs, c :: p, dyn => (coordsL bs c p dyn).map (c :: ·)
  | .loop _ _, _, [] => none
  | .loop _ b, p, i :: dyn => (coords b p dyn).map (i :: ·)
def coordsL : List Block → ℕ → List ℕ → List ℕ → Option (List ℕ)
  | [], _, _, _ => none
  | b :: _, 0, p, dyn => coords b p dyn
  | _ :: bs, c + 1, p, dyn => coordsL bs c p dyn
end
mutual
def InRange (N : ℕ) : Block → List ℕ → List ℕ → Prop
  | .leaf dims _, [], dyn => List.Forall₂ (· < ·) dyn (dims.map (E.eval N []))
  | .leaf _ _, _ :: _, _ => False
  | .seq _, [], _ => False
  | .seq bs, c :: p, dyn => InRangeL N bs c p dyn
  | .loop _ _, _, [] => False
  | .loop cnt b, p, i :: dyn => i < cnt.eval N [] ∧ InRange N b p dyn
def InRangeL (N : ℕ) : List Block → ℕ → List ℕ → List ℕ → Prop
  | [], _, _, _ => False
  | b :: _, 0, p, dyn => InRange N b p dyn
  | _ :: bs, c + 1, p, dyn => InRangeL N bs c p dyn
end
def fidx (root : Block) (path dyn : List ℕ) : List ℕ :=
  padN (rank root) ((coords root path dyn).getD [])
mutual
def pathCtx (d : ℕ) : Block → List ℕ → List (ℕ × Block)
  | .leaf dims body, _ => [(d, .leaf dims body)]
  | .seq bs, [] => [(d, .seq bs)]
  | .seq bs, c :: p => (d, .seq bs) :: pathCtxL (d + 1) bs c p
  | .loop cnt b, p => (d, .loop cnt b) :: pathCtx (d + 1) b p
def pathCtxL (d : ℕ) : List Block → ℕ → List ℕ → List (ℕ × Block)
  | [], _, _ => []
  | b :: _, 0, p => pathCtx d b p
  | _ :: bs, c + 1, p => pathCtxL d bs c p
end
def lexLt : List ℕ → List ℕ → Prop
  | _, [] => False
  | [], _ :: _ => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexLt as bs)
def locTarget (ctx : List (ℕ × Block)) (R N : ℕ) (σ : List ℕ) (t : ℕ) (p : List ℕ)
    (d : List E) : Option (List ℕ) :=
  match ctxFind ctx t with
  | some nd => some (padN R ((List.range t).map (fun i => σ.getD i 0) ++
      (walk nd p d).map (E.eval N σ)))
  | none => none
section
variable (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ)
def refV : BRef → Bool
  | .inp e => x.getD (e.eval x.length σ) false
  | .ext a es => val P x a (es.map (E.eval x.length σ))
  | .loc t p d =>
    match locTarget ctx R x.length σ t p d with
    | some tg => val P x self tg
    | none => false
def bv : BBody → Bool
  | .const b => b
  | .not r => !(refV P x self ctx R σ r)
  | .and r s => refV P x self ctx R σ r && refV P x self ctx R σ s
  | .or r s => refV P x self ctx R σ r || refV P x self ctx R σ s
  | .ite e₁ e₂ t f => if e₁.eval x.length σ < e₂.eval x.length σ then bv t else bv f
end
section
variable (P : Prog) (N : ℕ) (self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ)
def ROk : BRef → Prop
  | .inp e => e.eval N σ < N
  | .ext a es => a < self ∧ a < P.decls.length ∧
      List.Forall₂ (· < ·) (es.map (E.eval N σ)) ((declAt P a).dimsN N)
  | .loc t p d => ∃ tg, locTarget ctx R N σ t p d = some tg ∧
      List.Forall₂ (· < ·) tg ((declAt P self).dimsN N) ∧ lexLt tg σ
def BOk : BBody → Prop
  | .const _ => True
  | .not r => ROk P N self ctx R σ r
  | .and r s => ROk P N self ctx R σ r ∧ ROk P N self ctx R σ s
  | .or r s => ROk P N self ctx R σ r ∧ ROk P N self ctx R σ s
  | .ite e₁ e₂ t f => if e₁.eval N σ < e₂.eval N σ then BOk t else BOk f
def refD : BRef → ℕ
  | .inp _ => 0
  | .ext a es => dep P N a (es.map (E.eval N σ))
  | .loc t p d =>
    match locTarget ctx R N σ t p d with
    | some tg => dep P N self tg
    | none => 0
def bd : BBody → ℕ
  | .const _ => 0
  | .not r => refD P N self ctx R σ r + 1
  | .and r s => max (refD P N self ctx R σ r) (refD P N self ctx R σ s) + 1
  | .or r s => max (refD P N self ctx R σ r) (refD P N self ctx R σ s) + 1
  | .ite e₁ e₂ t f => if e₁.eval N σ < e₂.eval N σ then bd t else bd f
end
def BRef.exprs : BRef → List E
  | .inp e => [e]
  | .ext _ es => es
  | .loc _ _ d => d
def BBody.exprs : BBody → List E
  | .const _ => []
  | .not r => BRef.exprs r
  | .and r s => BRef.exprs r ++ BRef.exprs s
  | .or r s => BRef.exprs r ++ BRef.exprs s
  | .ite a b t f => a :: b :: (BBody.exprs t ++ BBody.exprs f)
def BRef.cmax : BRef → ℕ
  | .loc _ p _ => p.foldr max 0
  | _ => 0
def BBody.cmax : BBody → ℕ
  | .const _ => 0
  | .not r => BRef.cmax r
  | .and r s => max (BRef.cmax r) (BRef.cmax s)
  | .or r s => max (BRef.cmax r) (BRef.cmax s)
  | .ite _ _ t f => max (BBody.cmax t) (BBody.cmax f)
mutual
def cmax : Block → ℕ
  | .leaf _ body => BBody.cmax body
  | .seq bs => max bs.length (cmaxL bs)
  | .loop _ b => cmax b
def cmaxL : List Block → ℕ
  | [] => 0
  | b :: bs => max (cmax b) (cmaxL bs)
end
mutual
def dimExprs : Block → List E
  | .leaf dims _ => dims
  | .seq bs => dimExprsL bs
  | .loop cnt b => cnt :: dimExprs b
def dimExprsL : List Block → List E
  | [] => []
  | b :: bs => dimExprs b ++ dimExprsL bs
end
end Blk
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation.UC.Blk
open KarpLiptonOM
@[simp] theorem eval_emax (a b : E) (N : ℕ) (σ : List ℕ) :
    (emax a b).eval N σ = max (a.eval N σ) (b.eval N σ) := by
  simp only [emax, E.eval]
  split_ifs with h <;> omega
theorem compile_dimsN_proof (root : Block) (self N : ℕ) :
    (root.compile self).dimsN N = (fdims root).map (fun e => max (e.eval N []) 1) := by
  simp [Block.compile, Decl.dimsN, flatDims, List.map_map, Function.comp_def, E.eval]
theorem zipMax_length (xs ys : List E) : (zipMax xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipMax]
  | cons x xs ih => cases ys <;> simp [zipMax, ih, Nat.succ_max_succ]
mutual
theorem fdims_length : ∀ b : Block, (fdims b).length = rank b
  | .leaf dims body => by simp [fdims, rank]
  | .seq bs => by simp [fdims, rank, fdimsL_length bs]
  | .loop cnt b => by simp [fdims, rank, fdims_length b]
theorem fdimsL_length : ∀ bs : List Block, (fdimsL bs).length = rankL bs
  | [] => by simp [fdimsL, rankL]
  | b :: bs => by simp [fdimsL, rankL, zipMax_length, fdims_length b, fdimsL_length bs]
end
def Fit : List ℕ → List ℕ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | c :: cs, d :: ds => c < d ∧ Fit cs ds
def zipMaxN : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => max x y :: zipMaxN xs ys
theorem map_zipMax (xs ys : List E) (N : ℕ) (σ : List ℕ) :
    (zipMax xs ys).map (E.eval N σ) = zipMaxN (xs.map (E.eval N σ)) (ys.map (E.eval N σ)) := by
  induction xs generalizing ys with
  | nil => simp [zipMax, zipMaxN]
  | cons x xs ih => cases ys <;> simp [zipMax, zipMaxN, ih]
theorem Fit_zipMaxN_left : ∀ (cs l₁ l₂ : List ℕ), Fit cs l₁ → Fit cs (zipMaxN l₁ l₂)
  | [], _, _, _ => by simp [Fit]
  | _ :: _, [], _, h => by simp [Fit] at h
  | c :: cs, d :: ds, [], h => by simpa [zipMaxN] using h
  | c :: cs, d :: ds, e :: es, h => by
    simp only [Fit, zipMaxN] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 (le_max_left _ _), Fit_zipMaxN_left cs ds es h.2⟩
theorem Fit_zipMaxN_right : ∀ (cs l₁ l₂ : List ℕ), Fit cs l₂ → Fit cs (zipMaxN l₁ l₂)
  | [], _, _, _ => by simp [Fit]
  | _ :: _, _, [], h => by simp [Fit] at h
  | c :: cs, [], e :: es, h => by simpa [zipMaxN] using h
  | c :: cs, d :: ds, e :: es, h => by
    simp only [Fit, zipMaxN] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 (le_max_right _ _), Fit_zipMaxN_right cs ds es h.2⟩
theorem Fit_of_forall₂ : ∀ {cs ds : List ℕ}, List.Forall₂ (· < ·) cs ds → Fit cs ds
  | [], [], _ => by simp [Fit]
  | c :: cs, d :: ds, h => by
    rw [List.forall₂_cons] at h
    exact ⟨h.1, Fit_of_forall₂ h.2⟩
theorem forall₂_padN : ∀ (cs ds : List ℕ), Fit cs ds →
    List.Forall₂ (· < ·) (padN ds.length cs) (ds.map (max · 1))
  | [], [], _ => by simp [padN]
  | [], d :: ds, _ => by
    have := forall₂_padN [] ds (by simp [Fit])
    simp only [padN, List.nil_append, List.length_cons, Nat.sub_zero, List.length_nil] at this ⊢
    rw [List.replicate_succ, List.map_cons, List.forall₂_cons]
    exact ⟨by omega, this⟩
  | _ :: _, [], h => by simp [Fit] at h
  | c :: cs, d :: ds, h => by
    simp only [Fit] at h
    have := forall₂_padN cs ds h.2
    simp only [padN, List.length_cons, List.cons_append, Nat.add_sub_add_right] at this ⊢
    rw [List.map_cons, List.forall₂_cons]
    exact ⟨by omega, this⟩
theorem Fit_length : ∀ {cs ds : List ℕ}, Fit cs ds → cs.length ≤ ds.length
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [Fit] at h
  | c :: cs, d :: ds, h => by simp only [Fit] at h; simp [Fit_length h.2]
mutual
theorem coords_fit (N : ℕ) : ∀ (b : Block) (p dyn : List ℕ), InRange N b p dyn →
    ∃ cs, coords b p dyn = some cs ∧ Fit cs ((fdims b).map (E.eval N []))
  | .leaf dims body, [], dyn, h => ⟨dyn, by simp [coords], Fit_of_forall₂ (by simpa [InRange, fdims] using h)⟩
  | .leaf _ _, _ :: _, _, h => by simp [InRange] at h
  | .seq _, [], _, h => by simp [InRange] at h
  | .seq bs, c :: p, dyn, h => by
    obtain ⟨hc, cs, h1, h2⟩ := coordsL_fit N bs c p dyn (by simpa [InRange] using h)
    exact ⟨c :: cs, by simp [coords, h1], by simp [Fit, fdims, E.eval, hc, h2]⟩
  | .loop _ _, _, [], h => by simp [InRange] at h
  | .loop cnt b, p, i :: dyn, h => by
    simp only [InRange] at h
    obtain ⟨cs, h1, h2⟩ := coords_fit N b p dyn h.2
    exact ⟨i :: cs, by simp [coords, h1], by simp [Fit, fdims, h.1, h2]⟩
theorem coordsL_fit (N : ℕ) : ∀ (bs : List Block) (c : ℕ) (p dyn : List ℕ), InRangeL N bs c p dyn →
    c < bs.length ∧ ∃ cs, coordsL bs c p dyn = some cs ∧ Fit cs ((fdimsL bs).map (E.eval N []))
  | [], _, _, _, h => by simp [InRangeL] at h
  | b :: bs, 0, p, dyn, h => by
    obtain ⟨cs, h1, h2⟩ := coords_fit N b p dyn (by simpa [InRangeL] using h)
    refine ⟨by simp, cs, by simp [coordsL, h1], ?_⟩
    simp only [fdimsL, map_zipMax]
    exact Fit_zipMaxN_left _ _ _ h2
  | b :: bs, c + 1, p, dyn, h => by
    obtain ⟨hc, cs, h1, h2⟩ := coordsL_fit N bs c p dyn (by simpa [InRangeL] using h)
    refine ⟨by simp; omega, cs, by simp [coordsL, h1], ?_⟩
    simp only [fdimsL, map_zipMax]
    exact Fit_zipMaxN_right _ _ _ h2
end
theorem fidx_forall₂_proof (root : Block) (self N : ℕ) (path dyn : List ℕ)
    (h : InRange N root path dyn) :
    List.Forall₂ (· < ·) (fidx root path dyn) ((root.compile self).dimsN N) := by
  obtain ⟨cs, h1, h2⟩ := coords_fit N root path dyn h
  rw [compile_dimsN_proof]
  have := forall₂_padN cs _ h2
  simp only [List.length_map, fdims_length, List.map_map, Function.comp_def] at this
  simpa [fidx, h1] using this
theorem mem_indices_iff : ∀ (dims idx : List ℕ), idx ∈ indices dims ↔ List.Forall₂ (· < ·) idx dims
  | [], idx => by cases idx <;> simp [indices]
  | d :: ds, idx => by
    cases idx with
    | nil => simp [indices]
    | cons i is => simp [indices, mem_indices_iff ds is, and_comm]
theorem fidx_mem_indices_proof (root : Block) (self N : ℕ) (path dyn : List ℕ)
    (h : InRange N root path dyn) :
    fidx root path dyn ∈ indices ((root.compile self).dimsN N) :=
  (mem_indices_iff _ _).2 (fidx_forall₂_proof root self N path dyn h)
theorem lin_lt_prod : ∀ {dims idx : List ℕ}, List.Forall₂ (· < ·) idx dims → lin dims idx < dims.prod
  | [], [], _ => by simp [lin]
  | d :: ds, i :: is, h => by
    rw [List.forall₂_cons] at h
    have ih := lin_lt_prod h.2
    simp only [lin, List.headD_cons, List.tail_cons, List.prod_cons]
    calc i * ds.prod + lin ds is < i * ds.prod + ds.prod := by omega
      _ = (i + 1) * ds.prod := by ring
      _ ≤ d * ds.prod := Nat.mul_le_mul_right _ h.1
theorem lin_lt_of_lexLt_proof (dims a b : List ℕ) (ha : List.Forall₂ (· < ·) a dims)
    (hb : List.Forall₂ (· < ·) b dims) (h : lexLt a b) : lin dims a < lin dims b := by
  induction dims generalizing a b with
  | nil => cases ha; cases hb; simp [lexLt] at h
  | cons d ds ih =>
    cases ha with
    | cons ha1 ha2 =>
    cases hb with
    | cons hb1 hb2 =>
    rename_i i is j js
    simp only [lexLt] at h
    simp only [lin, List.headD_cons, List.tail_cons]
    rcases h with h | ⟨rfl, h⟩
    · have h1 := lin_lt_prod ha2
      have : (i + 1) * ds.prod ≤ j * ds.prod := Nat.mul_le_mul_right _ h
      nlinarith
    · have := ih is js ha2 hb2 h
      omega
def sel (N : ℕ) (σ : List ℕ) : Body → Body
  | .ite e₁ e₂ t f => if e₁.eval N σ < e₂.eval N σ then sel N σ t else sel N σ f
  | b => b
theorem bodyVal_sel (P : Prog) (x : List Bool) (a cur : ℕ) (σ : List ℕ) :
    ∀ b : Body, bodyVal P x a cur σ (sel x.length σ b) = bodyVal P x a cur σ b
  | .const _ => rfl
  | .not _ => rfl
  | .and _ _ => rfl
  | .or _ _ => rfl
  | .ite e₁ e₂ t f => by
    simp only [sel, bodyVal]
    split_ifs <;> simp [bodyVal_sel]
theorem bodyDep_sel (P : Prog) (N a cur : ℕ) (σ : List ℕ) :
    ∀ b : Body, bodyDep P N a cur σ (sel N σ b) = bodyDep P N a cur σ b
  | .const _ => rfl
  | .not _ => rfl
  | .and _ _ => rfl
  | .or _ _ => rfl
  | .ite e₁ e₂ t f => by
    simp only [sel, bodyDep]
    split_ifs <;> simp [bodyDep_sel]
theorem sel_disp (N d : ℕ) (σ : List ℕ) :
    ∀ (l : List Body) (i c : ℕ), σ.getD d 0 = i + c → (hc : c < l.length) →
      sel N σ (disp d i l) = sel N σ (l[c]'hc)
  | [], _, _, _, hc => by simp at hc
  | [b], i, c, _, hc => by
    have : c = 0 := by simp at hc; omega
    subst this; simp [disp]
  | b :: b' :: bs, i, c, h, hc => by
    rcases c with _ | c
    · simp only [disp, sel]
      split_ifs with hh
      · simp
      · simp only [E.eval] at hh; omega
    · have := sel_disp N d σ (b' :: bs) (i + 1) c (by omega) (by simp at hc ⊢; omega)
      simp only [disp, sel]
      split_ifs with hh
      · simp only [E.eval] at hh; omega
      · rw [this]; simp
theorem goL_eq_map (self R : ℕ) (ctx : List (ℕ × Block)) (d : ℕ) :
    ∀ bs : List Block, goL self R ctx d bs = bs.map (go self R ctx d)
  | [] => by simp [goL]
  | b :: bs => by simp [goL, goL_eq_map self R ctx d bs]
def AgreeAt (σ : List ℕ) (d : ℕ) (cs : List ℕ) : Prop := ∀ i (h : i < cs.length), σ.getD (d + i) 0 = cs[i]
mutual
theorem sel_go (N self R : ℕ) (σ : List ℕ) : ∀ (b : Block) (ctx : List (ℕ × Block)) (d : ℕ)
    (p dyn cs : List ℕ) (dims : List E) (body : BBody),
    leafAt b p = some (dims, body) → coords b p dyn = some cs → AgreeAt σ d cs →
    sel N σ (go self R ctx d b) = sel N σ (cbody self R (ctx ++ pathCtx d b p) body)
  | .leaf dims' body', ctx, d, [], dyn, cs, dims, body, hl, _, _ => by
    simp only [leafAt, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    simp [go, pathCtx]
  | .leaf _ _, _, _, _ :: _, _, _, _, _, hl, _, _ => by simp [leafAt] at hl
  | .seq _, _, _, [], _, _, _, _, hl, _, _ => by simp [leafAt] at hl
  | .seq bs, ctx, d, c :: p, dyn, cs, dims, body, hl, hc, ha => by
    simp only [coords, Option.map_eq_some_iff] at hc
    obtain ⟨cs', hc', rfl⟩ := hc
    have hlen : c < bs.length := by
      clear hc' ha
      induction bs generalizing c with
      | nil => simp [leafAt, leafAtL] at hl
      | cons b bs ih =>
        rcases c with _ | c
        · simp
        · simp only [leafAt, leafAtL] at hl
          have := ih c (by simpa [leafAt] using hl)
          simp; omega
    have h0 : σ.getD d 0 = 0 + c := by
      have := ha 0 (by simp); simpa using this
    simp only [go]
    rw [sel_disp N d σ _ 0 c h0 (by simp [goL_eq_map, hlen])]
    have := selL_go N self R σ bs (ctx ++ [(d, .seq bs)]) (d + 1) c p dyn cs' dims body
      (by simpa [leafAt] using hl) hc' (fun i hi => by
        have := ha (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
    rw [List.getD_eq_getElem _ _ (by simp [goL_eq_map, hlen])] at this
    rw [this]
    simp [pathCtx]
  | .loop _ _, _, _, _, [], _, _, _, _, hc, _ => by simp [coords] at hc
  | .loop cnt b, ctx, d, p, i :: dyn, cs, dims, body, hl, hc, ha => by
    simp only [coords, Option.map_eq_some_iff] at hc
    obtain ⟨cs', hc', rfl⟩ := hc
    simp only [go]
    rw [sel_go N self R σ b (ctx ++ [(d, Block.loop cnt b)]) (d + 1) p dyn cs' dims body
      (by simpa [leafAt] using hl) hc' (fun j hj => by
        have := ha (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)]
    simp [pathCtx]
theorem selL_go (N self R : ℕ) (σ : List ℕ) : ∀ (bs : List Block) (ctx : List (ℕ × Block)) (d c : ℕ)
    (p dyn cs : List ℕ) (dims : List E) (body : BBody),
    leafAtL bs c p = some (dims, body) → coordsL bs c p dyn = some cs → AgreeAt σ d cs →
    sel N σ ((goL self R ctx d bs).getD c (.const false)) =
      sel N σ (cbody self R (ctx ++ pathCtxL d bs c p) body)
  | [], _, _, _, _, _, _, _, _, hl, _, _ => by simp [leafAtL] at hl
  | b :: bs, ctx, d, 0, p, dyn, cs, dims, body, hl, hc, ha => by
    simp only [goL, List.getD_cons_zero, pathCtxL]
    exact sel_go N self R σ b ctx d p dyn cs dims body hl hc ha
  | b :: bs, ctx, d, c + 1, p, dyn, cs, dims, body, hl, hc, ha => by
    simp only [goL, List.getD_cons_succ, pathCtxL]
    exact selL_go N self R σ bs ctx d c p dyn cs dims body hl hc ha
end
theorem getElem?_declAt (P : Prog) (a : ℕ) (h : a < P.decls.length) :
    P.decls[a]? = some (declAt P a) := by
  simp [declAt, List.getElem?_eq_getElem h]
theorem declAt_of_hP (P : Prog) (self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) : declAt P self = root.compile self := by
  simp [declAt, List.getD, hP]
theorem lt_of_hP (P : Prog) (self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) : self < P.decls.length := by
  by_contra h
  rw [List.getElem?_eq_none (by omega)] at hP
  simp at hP
theorem map_padE (R : ℕ) (es : List E) (N : ℕ) (σ : List ℕ) :
    (padE R es).map (E.eval N σ) = padN R (es.map (E.eval N σ)) := by
  simp [padE, padN, E.eval]
theorem map_range_v (t N : ℕ) (σ : List ℕ) :
    ((List.range t).map E.v).map (E.eval N σ) = (List.range t).map (fun i => σ.getD i 0) := by
  simp [List.map_map, Function.comp_def, E.eval]
section refs
variable (P : Prog) (self : ℕ) (root : Block) (hP : P.decls[self]? = some (root.compile self))
  (N R : ℕ) (ctx : List (ℕ × Block)) (σ : List ℕ)
  (hσ : List.Forall₂ (· < ·) σ ((declAt P self).dimsN N))
include hP hσ
theorem resolve_loc (t : ℕ) (p : List ℕ) (d : List E) (h : ROk P N self ctx R σ (.loc t p d)) :
    ∃ tg, locTarget ctx R N σ t p d = some tg ∧
      List.Forall₂ (· < ·) tg ((declAt P self).dimsN N) ∧
      (cref self R ctx (.loc t p d)).resolve P N self (lin ((declAt P self).dimsN N) σ) σ =
        some (offN P N self + lin ((declAt P self).dimsN N) tg) := by
  obtain ⟨tg, htg, hf, hlex⟩ := h
  refine ⟨tg, htg, hf, ?_⟩
  unfold locTarget at htg
  cases hnd : ctxFind ctx t with
  | none => simp [hnd] at htg
  | some nd =>
    simp only [hnd, Option.some.injEq] at htg
    have hd := declAt_of_hP P self root hP
    simp only [cref, hnd, Ref.resolve, hP]
    have hidx : (padE R ((List.range t).map E.v ++ walk nd p d)).map (E.eval N σ) = tg := by
      rw [map_padE, List.map_append, map_range_v, htg]
    rw [hidx, ← hd]
    split_ifs with hc
    · rfl
    · exfalso; apply hc; exact ⟨hf, Or.inr ⟨by simp, lin_lt_of_lexLt_proof _ _ _ hf hσ hlex⟩⟩
theorem refV_spec (x : List Bool) (hx : x.length = N) (r : BRef) (h : ROk P N self ctx R σ r) :
    ∃ w, (cref self R ctx r).resolve P N self (lin ((declAt P self).dimsN N) σ) σ = some w ∧
      (wires P x).getD w false = refV P x self ctx R σ r ∧
      (depths P N).getD w 0 = refD P N self ctx R σ r := by
  subst hx
  cases r with
  | inp e =>
    refine ⟨e.eval x.length σ, by simp [cref, Ref.resolve, show e.eval x.length σ < x.length from h], ?_, ?_⟩
    · rw [wires_input P x _ h]; rfl
    · rw [depths_input P _ _ h]; rfl
  | ext a es =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨offN P x.length a + lin ((declAt P a).dimsN x.length) (es.map (E.eval x.length σ)), ?_, ?_, ?_⟩
    · simp only [cref, Ref.resolve, getElem?_declAt P a h2]
      rw [if_pos ⟨h3, Or.inl h1⟩]
    · rw [wires_arr P x a _ h2 h3]; rfl
    · rw [depths_arr P _ a _ h2 h3]; rfl
  | loc t p d =>
    obtain ⟨tg, htg, hf, hres⟩ := resolve_loc P self root hP x.length R ctx σ hσ t p d h
    have hs := lt_of_hP P self root hP
    refine ⟨_, hres, ?_, ?_⟩
    · rw [wires_arr P x self tg hs hf]; simp [refV, htg]
    · rw [depths_arr P _ self tg hs hf]; simp [refD, htg]
theorem bodyVal_cbody (x : List Bool) (hx : x.length = N) :
    ∀ body : BBody, BOk P N self ctx R σ body →
      bodyVal P x self (lin ((declAt P self).dimsN N) σ) σ (cbody self R ctx body) =
        bv P x self ctx R σ body
  | .const b, _ => rfl
  | .not r, h => by
    obtain ⟨w, hw, hv, -⟩ := refV_spec P self root hP N R ctx σ hσ x hx r h
    subst hx
    simp only [cbody, bodyVal, hw, bv, hv]
  | .and r s, h => by
    obtain ⟨w, hw, hv, -⟩ := refV_spec P self root hP N R ctx σ hσ x hx r h.1
    obtain ⟨w', hw', hv', -⟩ := refV_spec P self root hP N R ctx σ hσ x hx s h.2
    subst hx
    simp only [cbody, bodyVal, hw, hw', bv, hv, hv']
  | .or r s, h => by
    obtain ⟨w, hw, hv, -⟩ := refV_spec P self root hP N R ctx σ hσ x hx r h.1
    obtain ⟨w', hw', hv', -⟩ := refV_spec P self root hP N R ctx σ hσ x hx s h.2
    subst hx
    simp only [cbody, bodyVal, hw, hw', bv, hv, hv']
  | .ite e₁ e₂ t f, h => by
    simp only [BOk] at h
    have ht := bodyVal_cbody x hx t
    have hf := bodyVal_cbody x hx f
    subst hx
    simp only [cbody, bodyVal, bv]
    split_ifs with hc
    · rw [if_pos hc] at h; exact ht h
    · rw [if_neg hc] at h; exact hf h
theorem bodyDep_cbody :
    ∀ body : BBody, BOk P N self ctx R σ body →
      bodyDep P N self (lin ((declAt P self).dimsN N) σ) σ (cbody self R ctx body) =
        bd P N self ctx R σ body
  | .const b, _ => rfl
  | .not r, h => by
    obtain ⟨w, hw, -, hd⟩ := refV_spec P self root hP N R ctx σ hσ (List.replicate N false) (by simp) r h
    simp only [cbody, bodyDep, refDep, hw, bd, hd]
  | .and r s, h => by
    obtain ⟨w, hw, -, hd⟩ := refV_spec P self root hP N R ctx σ hσ (List.replicate N false) (by simp) r h.1
    obtain ⟨w', hw', -, hd'⟩ := refV_spec P self root hP N R ctx σ hσ (List.replicate N false) (by simp) s h.2
    simp only [cbody, bodyDep, refDep, hw, hw', bd, hd, hd']
  | .or r s, h => by
    obtain ⟨w, hw, -, hd⟩ := refV_spec P self root hP N R ctx σ hσ (List.replicate N false) (by simp) r h.1
    obtain ⟨w', hw', -, hd'⟩ := refV_spec P self root hP N R ctx σ hσ (List.replicate N false) (by simp) s h.2
    simp only [cbody, bodyDep, refDep, hw, hw', bd, hd, hd']
  | .ite e₁ e₂ t f, h => by
    simp only [BOk] at h
    have ht := bodyDep_cbody t
    have hf := bodyDep_cbody f
    simp only [cbody, bodyDep, bd]
    split_ifs with hc
    · rw [if_pos hc] at h; exact ht h
    · rw [if_neg hc] at h; exact hf h
end refs
theorem agree_fidx (root : Block) (path dyn cs : List ℕ) (h : coords root path dyn = some cs) :
    AgreeAt (fidx root path dyn) 0 cs := by
  intro i hi
  simp [fidx, h, padN, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
theorem blk_val_proof (P : Prog) (x : List Bool) (self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (path dyn : List ℕ)
    (hR : InRange x.length root path dyn) (dims : List E) (body : BBody)
    (hleaf : leafAt root path = some (dims, body))
    (hok : BOk P x.length self (pathCtx 0 root path) (rank root) (fidx root path dyn) body) :
    val P x self (fidx root path dyn) =
      bv P x self (pathCtx 0 root path) (rank root) (fidx root path dyn) body := by
  have hd := declAt_of_hP P self root hP
  have hs := lt_of_hP P self root hP
  have hmem : fidx root path dyn ∈ indices ((declAt P self).dimsN x.length) := by
    rw [hd]; exact fidx_mem_indices_proof root self x.length path dyn hR
  have hσ : List.Forall₂ (· < ·) (fidx root path dyn) ((declAt P self).dimsN x.length) :=
    (mem_indices_iff _ _).1 hmem
  obtain ⟨cs, hcs, -⟩ := coords_fit x.length root path dyn hR
  rw [val_unfold P x self _ hs hmem, ← bodyVal_sel]
  have hb : (declAt P self).body = go self (rank root) [] 0 root := by rw [hd]; rfl
  rw [hb, sel_go x.length self (rank root) _ root [] 0 path dyn cs dims body hleaf hcs
    (agree_fidx root path dyn cs hcs), bodyVal_sel, List.nil_append]
  exact bodyVal_cbody P self root hP x.length _ _ _ hσ x rfl body hok
theorem blk_dep_proof (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (path dyn : List ℕ)
    (hR : InRange N root path dyn) (dims : List E) (body : BBody)
    (hleaf : leafAt root path = some (dims, body))
    (hok : BOk P N self (pathCtx 0 root path) (rank root) (fidx root path dyn) body) :
    dep P N self (fidx root path dyn) ≤
      bd P N self (pathCtx 0 root path) (rank root) (fidx root path dyn) body := by
  have hd := declAt_of_hP P self root hP
  have hs := lt_of_hP P self root hP
  have hmem : fidx root path dyn ∈ indices ((declAt P self).dimsN N) := by
    rw [hd]; exact fidx_mem_indices_proof root self N path dyn hR
  have hσ : List.Forall₂ (· < ·) (fidx root path dyn) ((declAt P self).dimsN N) :=
    (mem_indices_iff _ _).1 hmem
  obtain ⟨cs, hcs, -⟩ := coords_fit N root path dyn hR
  refine le_trans (dep_unfold_le P N self _ hs hmem) (le_of_eq ?_)
  rw [← bodyDep_sel]
  have hb : (declAt P self).body = go self (rank root) [] 0 root := by rw [hd]; rfl
  rw [hb, sel_go N self (rank root) _ root [] 0 path dyn cs dims body hleaf hcs
    (agree_fidx root path dyn cs hcs), bodyDep_sel, List.nil_append]
  exact bodyDep_cbody P self root hP N _ _ _ hσ body hok
theorem maxv_emax (a b : E) (N : ℕ) (σ : List ℕ) :
    (emax a b).maxv N σ = max (max (a.maxv N σ) (b.maxv N σ)) (max (b.maxv N σ) (a.maxv N σ)) := rfl
theorem mem_zipMax : ∀ (xs ys : List E) (e : E), e ∈ zipMax xs ys →
    e ∈ xs ∨ e ∈ ys ∨ ∃ x ∈ xs, ∃ y ∈ ys, e = emax x y
  | [], ys, e, h => by simp [zipMax] at h; exact Or.inr (Or.inl h)
  | x :: xs, [], e, h => Or.inl (by simpa [zipMax] using h)
  | x :: xs, y :: ys, e, h => by
    simp only [zipMax, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (Or.inr ⟨x, by simp, y, by simp, rfl⟩)
    · rcases mem_zipMax xs ys e h with h | h | ⟨x', hx, y', hy, rfl⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inl (by simp [h]))
      · exact Or.inr (Or.inr ⟨x', by simp [hx], y', by simp [hy], rfl⟩)
mutual
theorem fdims_maxv (N B : ℕ) : ∀ b : Block, cmax b < B → (∀ e ∈ dimExprs b, e.maxv N [] < B) →
    ∀ e ∈ fdims b, e.maxv N [] < B
  | .leaf dims body, _, hd, e, he => hd e (by simpa [dimExprs, fdims] using he)
  | .seq bs, hc, hd, e, he => by
    simp only [fdims, List.mem_cons] at he
    simp only [cmax] at hc
    rcases he with rfl | he
    · simp only [E.maxv]; omega
    · exact fdimsL_maxv N B bs (by omega) (by simpa [dimExprs] using hd) e he
  | .loop cnt b, hc, hd, e, he => by
    simp only [fdims, List.mem_cons] at he
    rcases he with rfl | he
    · exact hd _ (by simp [dimExprs])
    · exact fdims_maxv N B b (by simpa [cmax] using hc) (fun e h => hd e (by simp [dimExprs, h])) e he
theorem fdimsL_maxv (N B : ℕ) : ∀ bs : List Block, cmaxL bs < B →
    (∀ e ∈ dimExprsL bs, e.maxv N [] < B) → ∀ e ∈ fdimsL bs, e.maxv N [] < B
  | [], _, _, e, he => by simp [fdimsL] at he
  | b :: bs, hc, hd, e, he => by
    simp only [cmaxL] at hc
    have h1 := fdims_maxv N B b (by omega) (fun e h => hd e (by simp [dimExprsL, h]))
    have h2 := fdimsL_maxv N B bs (by omega) (fun e h => hd e (by simp [dimExprsL, h]))
    simp only [fdimsL] at he
    rcases mem_zipMax _ _ e he with h | h | ⟨x, hx, y, hy, rfl⟩
    · exact h1 e h
    · exact h2 e h
    · have := h1 x hx; have := h2 y hy
      rw [maxv_emax]; omega
end
theorem flatDims_maxv_lt_proof (root : Block) (self N B : ℕ) (h1 : 1 < B) (hc : cmax root < B)
    (hd : ∀ e ∈ dimExprs root, e.maxv N [] < B) :
    ∀ e ∈ (root.compile self).dims, e.maxv N [] < B := by
  intro e he
  simp only [Block.compile, flatDims, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have := fdims_maxv N B root hc hd e' he'
  rw [maxv_emax]; simp only [E.maxv]; omega
mutual
theorem mem_walk : ∀ (nd : Block) (p : List ℕ) (d : List E) (e : E), e ∈ walk nd p d →
    e ∈ d ∨ ∃ c ∈ p, e = E.c c
  | .leaf _ _, _, d, e, h => Or.inl (by simpa [walk] using h)
  | .seq _, [], _, e, h => by simp [walk] at h
  | .seq bs, c :: p, d, e, h => by
    simp only [walk, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨c, by simp, rfl⟩
    · rcases mem_walkL bs c p d e h with h | ⟨c', hc', rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨c', by simp [hc'], rfl⟩
  | .loop _ _, _, [], e, h => by simp [walk] at h
  | .loop _ b, p, i :: d, e, h => by
    simp only [walk, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl (by simp)
    · rcases mem_walk b p d e h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
theorem mem_walkL : ∀ (bs : List Block) (c : ℕ) (p : List ℕ) (d : List E) (e : E),
    e ∈ walkL bs c p d → e ∈ d ∨ ∃ c ∈ p, e = E.c c
  | [], _, _, _, e, h => by simp [walkL] at h
  | b :: _, 0, p, d, e, h => mem_walk b p d e h
  | _ :: bs, c + 1, p, d, e, h => mem_walkL bs c p d e h
end
theorem le_foldr_max : ∀ (p : List ℕ) (c : ℕ), c ∈ p → c ≤ p.foldr max 0
  | [], c, h => by simp at h
  | a :: p, c, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max p c h) (le_max_right _ _)
section bound
variable (N B : ℕ) (σ : List ℕ) (hσ : ∀ i ∈ σ, i < B) (h1 : 0 < B)
include hσ h1
theorem maxv_v (i : ℕ) : (E.v i).maxv N σ < B := by
  simp only [E.maxv, List.getD_eq_getElem?_getD]
  cases h : σ[i]? with
  | none => simpa using h1
  | some a => simpa using hσ a (List.mem_of_getElem? h)
theorem cref_maxv (self R : ℕ) (ctx : List (ℕ × Block)) (r : BRef)
    (hr : ∀ e ∈ BRef.exprs r, e.maxv N σ < B) (hc : BRef.cmax r < B) :
    ∀ e ∈ (cref self R ctx r).exprs, e.maxv N σ < B := by
  intro e he
  cases r with
  | inp e' => exact hr e (by simpa [cref, Ref.exprs, BRef.exprs] using he)
  | ext a es => exact hr e (by simpa [cref, Ref.exprs, BRef.exprs] using he)
  | loc t p d =>
    simp only [cref] at he
    cases hnd : ctxFind ctx t with
    | none =>
      simp only [hnd, Ref.exprs, List.mem_replicate] at he
      rw [he.2]; simpa [E.maxv] using h1
    | some nd =>
      simp only [hnd, Ref.exprs, padE, List.mem_append, List.mem_map, List.mem_range,
        List.mem_replicate] at he
      rcases he with (⟨i, -, rfl⟩ | he) | ⟨-, rfl⟩
      · exact maxv_v N B σ hσ h1 i
      · rcases mem_walk nd p d e he with h | ⟨c, hcp, rfl⟩
        · exact hr e h
        · simp only [E.maxv]
          exact lt_of_le_of_lt (le_foldr_max p c hcp) hc
      · simpa [E.maxv] using h1
theorem cbody_maxv (self R : ℕ) (ctx : List (ℕ × Block)) :
    ∀ body : BBody, (∀ e ∈ BBody.exprs body, e.maxv N σ < B) → BBody.cmax body < B →
      ∀ e ∈ (cbody self R ctx body).exprs, e.maxv N σ < B
  | .const _, _, _, e, he => by simp [cbody, Body.exprs] at he
  | .not r, hb, hc, e, he =>
    cref_maxv N B σ hσ h1 self R ctx r hb hc e (by simpa [cbody, Body.exprs] using he)
  | .and r s, hb, hc, e, he => by
    simp only [cbody, Body.exprs, List.mem_append] at he
    simp only [BBody.cmax] at hc
    rcases he with he | he
    · exact cref_maxv N B σ hσ h1 self R ctx r (fun e h => hb e (by simp [BBody.exprs, h])) (by omega) e he
    · exact cref_maxv N B σ hσ h1 self R ctx s (fun e h => hb e (by simp [BBody.exprs, h])) (by omega) e he
  | .or r s, hb, hc, e, he => by
    simp only [cbody, Body.exprs, List.mem_append] at he
    simp only [BBody.cmax] at hc
    rcases he with he | he
    · exact cref_maxv N B σ hσ h1 self R ctx r (fun e h => hb e (by simp [BBody.exprs, h])) (by omega) e he
    · exact cref_maxv N B σ hσ h1 self R ctx s (fun e h => hb e (by simp [BBody.exprs, h])) (by omega) e he
  | .ite a b t f, hb, hc, e, he => by
    simp only [cbody, Body.exprs, List.mem_cons, List.mem_append] at he
    simp only [BBody.cmax] at hc
    rcases he with rfl | rfl | he | he
    · exact hb _ (by simp [BBody.exprs])
    · exact hb _ (by simp [BBody.exprs])
    · exact cbody_maxv self R ctx t (fun e h => hb e (by simp [BBody.exprs, h])) (by omega) e he
    · exact cbody_maxv self R ctx f (fun e h => hb e (by simp [BBody.exprs, h])) (by omega) e he
theorem disp_maxv (d : ℕ) : ∀ (l : List Body) (i : ℕ), i + l.length ≤ B →
    (∀ b ∈ l, ∀ e ∈ b.exprs, e.maxv N σ < B) → ∀ e ∈ (disp d i l).exprs, e.maxv N σ < B
  | [], _, _, _, e, he => by simp [disp, Body.exprs] at he
  | [b], _, _, hl, e, he => hl b (by simp) e (by simpa [disp] using he)
  | b :: b' :: bs, i, hi, hl, e, he => by
    simp only [disp, Body.exprs, List.mem_cons, List.mem_append] at he
    simp only [List.length_cons] at hi
    rcases he with rfl | rfl | he | he
    · exact maxv_v N B σ hσ h1 d
    · simp only [E.maxv]; omega
    · exact hl b (by simp) e he
    · exact disp_maxv d (b' :: bs) (i + 1) (by simp; omega) (fun b h => hl b (by simp_all)) e he
mutual
theorem go_maxv (self R : ℕ) : ∀ (b : Block) (ctx : List (ℕ × Block)) (d : ℕ), cmax b < B →
    (∀ path dims body, leafAt b path = some (dims, body) → ∀ e ∈ BBody.exprs body, e.maxv N σ < B) →
    ∀ e ∈ (go self R ctx d b).exprs, e.maxv N σ < B
  | .leaf dims body, ctx, d, hc, hl, e, he =>
    cbody_maxv N B σ hσ h1 self R _ body (hl [] dims body (by simp [leafAt])) (by simpa [cmax] using hc) e
      (by simpa [go] using he)
  | .seq bs, ctx, d, hc, hl, e, he => by
    simp only [go] at he
    simp only [cmax] at hc
    refine disp_maxv N B σ hσ h1 d _ 0 (by simp [goL_eq_map]; omega) ?_ e he
    exact goL_maxv self R bs _ _ (by omega) (fun c path dims body h => hl (c :: path) dims body
      (by simpa [leafAt] using h))
  | .loop cnt b, ctx, d, hc, hl, e, he =>
    go_maxv self R b _ _ (by simpa [cmax] using hc) (fun path dims body h => hl path dims body
      (by simpa [leafAt] using h)) e (by simpa [go] using he)
theorem goL_maxv (self R : ℕ) : ∀ (bs : List Block) (ctx : List (ℕ × Block)) (d : ℕ), cmaxL bs < B →
    (∀ c path dims body, leafAtL bs c path = some (dims, body) →
      ∀ e ∈ BBody.exprs body, e.maxv N σ < B) →
    ∀ b ∈ goL self R ctx d bs, ∀ e ∈ b.exprs, e.maxv N σ < B
  | [], _, _, _, _, b, hb, _, _ => by simp [goL] at hb
  | b :: bs, ctx, d, hc, hl, b', hb', e, he => by
    simp only [goL, List.mem_cons] at hb'
    simp only [cmaxL] at hc
    rcases hb' with rfl | hb'
    · exact go_maxv self R b ctx d (by omega) (fun path dims body h => hl 0 path dims body
        (by simpa [leafAtL] using h)) e he
    · exact goL_maxv self R bs ctx d (by omega) (fun c path dims body h => hl (c + 1) path dims body
        (by simpa [leafAtL] using h)) b' hb' e he
end
end bound
theorem compile_exprs_maxv_lt_proof (root : Block) (self N B : ℕ) (σ : List ℕ)
    (hσ : ∀ i ∈ σ, i < B) (h1 : 0 < B) (hc : cmax root < B)
    (hl : ∀ path dims body, leafAt root path = some (dims, body) →
      ∀ e ∈ BBody.exprs body, e.maxv N σ < B) :
    ∀ e ∈ (root.compile self).body.exprs, e.maxv N σ < B :=
  go_maxv N B σ hσ h1 self (rank root) root [] 0 hc hl
end CommutativeRankNC.Approximation.UC.Blk
end
section
namespace CommutativeRankNC.Approximation.UC.Blk

theorem compile_dimsN (root : Block) (self N : ℕ) :
    (root.compile self).dimsN N = (fdims root).map (fun e => max (e.eval N []) 1)  :=
  @CommutativeRankNC.Approximation.UC.Blk.compile_dimsN_proof root self N
theorem fidx_forall₂ (root : Block) (self N : ℕ) (path dyn : List ℕ)
    (h : InRange N root path dyn) :
    List.Forall₂ (· < ·) (fidx root path dyn) ((root.compile self).dimsN N)  :=
  @CommutativeRankNC.Approximation.UC.Blk.fidx_forall₂_proof root self N path dyn h
theorem fidx_mem_indices (root : Block) (self N : ℕ) (path dyn : List ℕ)
    (h : InRange N root path dyn) :
    fidx root path dyn ∈ indices ((root.compile self).dimsN N)  :=
  @CommutativeRankNC.Approximation.UC.Blk.fidx_mem_indices_proof root self N path dyn h
theorem lin_lt_of_lexLt (dims a b : List ℕ) (ha : List.Forall₂ (· < ·) a dims)
    (hb : List.Forall₂ (· < ·) b dims) (h : lexLt a b) : lin dims a < lin dims b  :=
  @CommutativeRankNC.Approximation.UC.Blk.lin_lt_of_lexLt_proof dims a b ha hb h
theorem blk_val (P : Prog) (x : List Bool) (self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (path dyn : List ℕ)
    (hR : InRange x.length root path dyn) (dims : List E) (body : BBody)
    (hleaf : leafAt root path = some (dims, body))
    (hok : BOk P x.length self (pathCtx 0 root path) (rank root) (fidx root path dyn) body) :
    val P x self (fidx root path dyn) =
      bv P x self (pathCtx 0 root path) (rank root) (fidx root path dyn) body  :=
  @CommutativeRankNC.Approximation.UC.Blk.blk_val_proof P x self root hP path dyn hR dims body hleaf hok
theorem blk_dep (P : Prog) (N self : ℕ) (root : Block)
    (hP : P.decls[self]? = some (root.compile self)) (path dyn : List ℕ)
    (hR : InRange N root path dyn) (dims : List E) (body : BBody)
    (hleaf : leafAt root path = some (dims, body))
    (hok : BOk P N self (pathCtx 0 root path) (rank root) (fidx root path dyn) body) :
    dep P N self (fidx root path dyn) ≤
      bd P N self (pathCtx 0 root path) (rank root) (fidx root path dyn) body  :=
  @CommutativeRankNC.Approximation.UC.Blk.blk_dep_proof P N self root hP path dyn hR dims body hleaf hok
theorem flatDims_maxv_lt (root : Block) (self N B : ℕ) (h1 : 1 < B) (hc : cmax root < B)
    (hd : ∀ e ∈ dimExprs root, e.maxv N [] < B) :
    ∀ e ∈ (root.compile self).dims, e.maxv N [] < B  :=
  @CommutativeRankNC.Approximation.UC.Blk.flatDims_maxv_lt_proof root self N B h1 hc hd
theorem compile_exprs_maxv_lt (root : Block) (self N B : ℕ) (σ : List ℕ)
    (hσ : ∀ i ∈ σ, i < B) (h1 : 0 < B) (hc : cmax root < B)
    (hl : ∀ path dims body, leafAt root path = some (dims, body) →
      ∀ e ∈ BBody.exprs body, e.maxv N σ < B) :
    ∀ e ∈ (root.compile self).body.exprs, e.maxv N σ < B  :=
  @CommutativeRankNC.Approximation.UC.Blk.compile_exprs_maxv_lt_proof root self N B σ hσ h1 hc hl
end CommutativeRankNC.Approximation.UC.Blk
end


