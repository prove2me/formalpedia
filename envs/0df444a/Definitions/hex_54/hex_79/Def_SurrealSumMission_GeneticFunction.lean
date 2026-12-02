-- Prove2me | Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
-- name    : SurrealSumMission_GeneticFunction
-- status  : Definition
-- author  : @opfromthestart
-- created : 2026-12-01T20:14:35.265568+00:00
-- url     : https://prove2.me/theorems/54793432-801f-5e84-a1c6-d44c66257e4b
-- title:
--   Genetic functions of arbitrary arity
-- statement:
--   An $n$-ary genetic function over a surreal-like ordered field has left and right option families of $L/R/X$ move tuples and lower-birthday function options, with value the cut of option values; termination uses a lexicographic measure on argument birthdays. It includes binary addition, ternary $\delta(x,y,z)=x+y-z$, and the multiplication recursion of `surgenclass.tex` \S4.1.
-- source:
--   Conway, On Numbers and Games, ch. 2; surgenclass.tex \S2.1 and \S4.1; surreal_ai/Main/GeneticFunction.lean (unary case).

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.GameAdd
import Mathlib.Data.Fin.VecNotation
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

inductive SurrealSumMission_Move where | L | R | X
  deriving DecidableEq

def SurrealSumMission_argIdx (S : SurrealSumMission_Move) (x : F) : Type :=
  match S with
  | .L => SurrealSumMission_SurrealLike.left (F := F) x
  | .R => SurrealSumMission_SurrealLike.right (F := F) x
  | .X => PUnit

def SurrealSumMission_argGet (S : SurrealSumMission_Move) (x : F) :
    SurrealSumMission_argIdx F S x → F :=
  match S with
  | .L => SurrealSumMission_SurrealLike.leftm (F := F) x
  | .R => SurrealSumMission_SurrealLike.rightm (F := F) x
  | .X => fun _ => x

theorem rank_argGet_le (S : SurrealSumMission_Move) (x : F)
    (i : SurrealSumMission_argIdx F S x) :
    SurrealSumMission_SurrealLike.rank (F := F) (SurrealSumMission_argGet F S x i) ≤
      SurrealSumMission_SurrealLike.rank (F := F) x := by
  cases S
  · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) x i)
  · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) x i)
  · exact le_rfl

theorem rank_argGet_lt {S : SurrealSumMission_Move} (hS : S ≠ SurrealSumMission_Move.X)
    (x : F) (i : SurrealSumMission_argIdx F S x) :
    SurrealSumMission_SurrealLike.rank (F := F) (SurrealSumMission_argGet F S x i) <
      SurrealSumMission_SurrealLike.rank (F := F) x := by
  cases S
  · exact SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) x i
  · exact SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) x i
  · exact absurd rfl hS

inductive SurrealSumMission_PreGF (F : Type*) [SurrealSumMission_SurrealLike F] : ℕ → Type 1 where
  | mk {n : ℕ} (LT RT LF RF : Type)
      (lt : LT → {S : Fin n → SurrealSumMission_Move // ∃ i, S i ≠ SurrealSumMission_Move.X})
      (rt : RT → {S : Fin n → SurrealSumMission_Move // ∃ i, S i ≠ SurrealSumMission_Move.X})
      (lf : LF → SurrealSumMission_PreGF F n)
      (rf : RF → SurrealSumMission_PreGF F n) : SurrealSumMission_PreGF F n

namespace SurrealSumMission_PreGF
variable {F}

noncomputable def birthday {n : ℕ} : SurrealSumMission_PreGF F n → Ordinal.{0}
  | mk _ _ LF RF _ _ lf rf =>
      max (iSup (fun g : LF => Order.succ (birthday (lf g))))
          (iSup (fun g : RF => Order.succ (birthday (rf g))))

theorem birthday_left_fn_lt {n : ℕ} {LT RT LF RF : Type}
    {lt : LT → {S : Fin n → SurrealSumMission_Move // ∃ i, S i ≠ SurrealSumMission_Move.X}}
    {rt : RT → {S : Fin n → SurrealSumMission_Move // ∃ i, S i ≠ SurrealSumMission_Move.X}}
    {lf : LF → SurrealSumMission_PreGF F n} {rf : RF → SurrealSumMission_PreGF F n} (g : LF) :
    birthday (lf g) < birthday (mk LT RT LF RF lt rt lf rf) := by
  rw [birthday, lt_max_iff]
  apply Or.intro_left
  exact lt_of_lt_of_le (Order.lt_succ (birthday (lf g)))
    (Ordinal.le_iSup (fun g' : LF => Order.succ (birthday (lf g'))) g)

theorem birthday_right_fn_lt {n : ℕ} {LT RT LF RF : Type}
    {lt : LT → {S : Fin n → SurrealSumMission_Move // ∃ i, S i ≠ SurrealSumMission_Move.X}}
    {rt : RT → {S : Fin n → SurrealSumMission_Move // ∃ i, S i ≠ SurrealSumMission_Move.X}}
    {lf : LF → SurrealSumMission_PreGF F n} {rf : RF → SurrealSumMission_PreGF F n} (g : RF) :
    birthday (rf g) < birthday (mk LT RT LF RF lt rt lf rf) := by
  rw [birthday, lt_max_iff]
  apply Or.intro_right
  exact lt_of_lt_of_le (Order.lt_succ (birthday (rf g)))
    (Ordinal.le_iSup (fun g' : RF => Order.succ (birthday (rf g'))) g)

/-- Nested product of ordinals, ordered by game addition: one coordinate drops. -/
def OrdVec : ℕ → Type 1
  | 0 => PUnit
  | n + 1 => Ordinal.{0} × OrdVec n

def VecLex : {n : ℕ} → OrdVec n → OrdVec n → Prop
  | 0, _, _ => False
  | n + 1, x, y => Prod.Lex (fun a b : Ordinal.{0} => a < b) (@VecLex n) x y

theorem VecLex_wf : ∀ n : ℕ, WellFounded (@VecLex n)
  | 0 => ⟨fun x => Acc.intro x (fun y h => by cases h)⟩
  | n + 1 => Ordinal.lt_wf.prod_lex (VecLex_wf n)

def rankVec {n : ℕ} (x : Fin n → F) : OrdVec n :=
  match n with
  | 0 => PUnit.unit
  | n + 1 => (SurrealSumMission_SurrealLike.rank (F := F) (x 0),
              rankVec (fun i : Fin n => x i.succ))

theorem rankVec_lex {n : ℕ} {x y : Fin n → F}
    (hle : ∀ j, SurrealSumMission_SurrealLike.rank (F := F) (x j) ≤
      SurrealSumMission_SurrealLike.rank (F := F) (y j))
    (hlt : ∃ j, SurrealSumMission_SurrealLike.rank (F := F) (x j) <
      SurrealSumMission_SurrealLike.rank (F := F) (y j)) :
    VecLex (rankVec (F := F) x) (rankVec (F := F) y) := by
  induction n with
  | zero =>
      rcases hlt with ⟨j, _⟩
      exact Fin.elim0 j
  | succ n ih =>
      change Prod.Lex (fun a b : Ordinal.{0} => a < b) (@VecLex n)
        (SurrealSumMission_SurrealLike.rank (F := F) (x 0),
          rankVec (F := F) (fun i : Fin n => x i.succ))
        (SurrealSumMission_SurrealLike.rank (F := F) (y 0),
          rankVec (F := F) (fun i : Fin n => y i.succ))
      by_cases h0 : SurrealSumMission_SurrealLike.rank (F := F) (x 0) <
          SurrealSumMission_SurrealLike.rank (F := F) (y 0)
      · exact Prod.Lex.left _ _ h0
      · have eq0 : SurrealSumMission_SurrealLike.rank (F := F) (x 0) =
            SurrealSumMission_SurrealLike.rank (F := F) (y 0) :=
          le_antisymm (hle 0) (le_of_not_gt h0)
        rw [eq0]
        apply Prod.Lex.right _
        apply ih
        · intro j; exact hle j.succ
        · rcases hlt with ⟨j, hj⟩
          cases j using Fin.cases with
          | zero => exact (h0 hj).elim
          | succ j => exact ⟨j, hj⟩

instance vecWF (n : ℕ) : WellFoundedRelation (Ordinal.{0} × OrdVec n) where
  rel := Prod.GameAdd (fun a b : Ordinal.{0} => a < b) (@VecLex n)
  wf := Ordinal.lt_wf.prod_gameAdd (VecLex_wf n)

noncomputable def eval {n : ℕ} : SurrealSumMission_PreGF F n → (Fin n → F) → F
  | mk LT RT LF RF lt rt lf rf, x =>
      SurrealSumMission_SurrealLike.cut (F := F)
        ({y : F |
          (∃ t : LT, ∃ i : (j : Fin n) → SurrealSumMission_argIdx F ((lt t).1 j) (x j),
            y = eval (mk LT RT LF RF lt rt lf rf)
              (fun j => SurrealSumMission_argGet F ((lt t).1 j) (x j) (i j))) ∨
          (∃ g : LF, y = eval (lf g) x)})
        ({y : F |
          (∃ t : RT, ∃ i : (j : Fin n) → SurrealSumMission_argIdx F ((rt t).1 j) (x j),
            y = eval (mk LT RT LF RF lt rt lf rf)
              (fun j => SurrealSumMission_argGet F ((rt t).1 j) (x j) (i j))) ∨
          (∃ g : RF, y = eval (rf g) x)})
termination_by f x => (birthday f, rankVec (F := F) x)
decreasing_by
  · apply Prod.GameAdd.snd
    apply rankVec_lex
    · intro j; exact rank_argGet_le F ((lt t).1 j) (x j) (i j)
    · rcases (lt t).2 with ⟨j, hj⟩
      exact ⟨j, rank_argGet_lt F hj (x j) (i j)⟩
  · exact Prod.GameAdd.fst (rα := fun a b : Ordinal.{0} => a < b) (rβ := @VecLex n) (birthday_left_fn_lt g)
  · apply Prod.GameAdd.snd
    apply rankVec_lex
    · intro j; exact rank_argGet_le F ((rt t).1 j) (x j) (i j)
    · rcases (rt t).2 with ⟨j, hj⟩
      exact ⟨j, rank_argGet_lt F hj (x j) (i j)⟩
  · exact Prod.GameAdd.fst (rα := fun a b : Ordinal.{0} => a < b) (rβ := @VecLex n) (birthday_right_fn_lt g)

end SurrealSumMission_PreGF

/-- Example: the paper's addition genetic function of arity 2. -/
noncomputable def SurrealSumMission_addGF : SurrealSumMission_PreGF F 2 :=
  SurrealSumMission_PreGF.mk (Fin 2) (Fin 2) PEmpty PEmpty
    (fun i => Fin.cases
      ⟨(![SurrealSumMission_Move.L, SurrealSumMission_Move.X] : Fin 2 → SurrealSumMission_Move), by exact ⟨(0 : Fin 2), by decide⟩⟩
      (fun _ => ⟨(![SurrealSumMission_Move.X, SurrealSumMission_Move.L] : Fin 2 → SurrealSumMission_Move), by exact ⟨(1 : Fin 2), by decide⟩⟩) i)
    (fun i => Fin.cases
      ⟨(![SurrealSumMission_Move.R, SurrealSumMission_Move.X] : Fin 2 → SurrealSumMission_Move), by exact ⟨(0 : Fin 2), by decide⟩⟩
      (fun _ => ⟨(![SurrealSumMission_Move.X, SurrealSumMission_Move.R] : Fin 2 → SurrealSumMission_Move), by exact ⟨(1 : Fin 2), by decide⟩⟩) i)
    PEmpty.elim PEmpty.elim

/-- Example: the ternary genetic function x + y - z used in multiplication. -/
noncomputable def SurrealSumMission_addSubGF : SurrealSumMission_PreGF F 3 :=
  SurrealSumMission_PreGF.mk (Fin 3) (Fin 3) PEmpty PEmpty
    (fun i => Fin.cases
      ⟨(![SurrealSumMission_Move.L, SurrealSumMission_Move.X, SurrealSumMission_Move.X] : Fin 3 → SurrealSumMission_Move), by exact ⟨(0 : Fin 3), by decide⟩⟩
      (fun i => Fin.cases
        ⟨(![SurrealSumMission_Move.X, SurrealSumMission_Move.L, SurrealSumMission_Move.X] : Fin 3 → SurrealSumMission_Move), by exact ⟨(1 : Fin 3), by decide⟩⟩
        (fun _ => ⟨(![SurrealSumMission_Move.X, SurrealSumMission_Move.X, SurrealSumMission_Move.R] : Fin 3 → SurrealSumMission_Move), by exact ⟨(2 : Fin 3), by decide⟩⟩) i) i)
    (fun i => Fin.cases
      ⟨(![SurrealSumMission_Move.R, SurrealSumMission_Move.X, SurrealSumMission_Move.X] : Fin 3 → SurrealSumMission_Move), by exact ⟨(0 : Fin 3), by decide⟩⟩
      (fun i => Fin.cases
        ⟨(![SurrealSumMission_Move.X, SurrealSumMission_Move.R, SurrealSumMission_Move.X] : Fin 3 → SurrealSumMission_Move), by exact ⟨(1 : Fin 3), by decide⟩⟩
        (fun _ => ⟨(![SurrealSumMission_Move.X, SurrealSumMission_Move.X, SurrealSumMission_Move.L] : Fin 3 → SurrealSumMission_Move), by exact ⟨(2 : Fin 3), by decide⟩⟩) i) i)
    PEmpty.elim PEmpty.elim

instance SurrealSumMission_PreGF.OrdVecWF (n : ℕ) : WellFoundedRelation (SurrealSumMission_PreGF.OrdVec n) where
  rel := @SurrealSumMission_PreGF.VecLex n
  wf := SurrealSumMission_PreGF.VecLex_wf n

theorem SurrealSumMission_PreGF.rankVec_left_lt (x y : F) (i : SurrealSumMission_SurrealLike.left (F := F) x) :
    SurrealSumMission_PreGF.VecLex (SurrealSumMission_PreGF.rankVec (F := F) ![SurrealSumMission_SurrealLike.leftm (F := F) x i, y])
           (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro j
    fin_cases j
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) x i)
    · exact le_rfl
  · exact ⟨0, SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) x i⟩

theorem SurrealSumMission_PreGF.rankVec_right_lt (x y : F) (j : SurrealSumMission_SurrealLike.right (F := F) y) :
    SurrealSumMission_PreGF.VecLex (SurrealSumMission_PreGF.rankVec (F := F) ![x, SurrealSumMission_SurrealLike.rightm (F := F) y j])
           (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro k
    fin_cases k
    · exact le_rfl
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) y j)
  · exact ⟨1, SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) y j⟩

theorem SurrealSumMission_rankVec_right_fst_lt (x y : F)
    (i : SurrealSumMission_SurrealLike.right (F := F) x) :
    SurrealSumMission_PreGF.VecLex
      (SurrealSumMission_PreGF.rankVec (F := F) ![SurrealSumMission_SurrealLike.rightm (F := F) x i, y])
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro j; fin_cases j
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) x i)
    · exact le_rfl
  · exact ⟨0, SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) x i⟩

theorem SurrealSumMission_rankVec_left_snd_lt (x y : F)
    (j : SurrealSumMission_SurrealLike.left (F := F) y) :
    SurrealSumMission_PreGF.VecLex
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, SurrealSumMission_SurrealLike.leftm (F := F) y j])
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro k; fin_cases k
    · exact le_rfl
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) y j)
  · exact ⟨1, SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) y j⟩

theorem SurrealSumMission_rankVec_right_snd_lt (x y : F)
    (j : SurrealSumMission_SurrealLike.right (F := F) y) :
    SurrealSumMission_PreGF.VecLex
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, SurrealSumMission_SurrealLike.rightm (F := F) y j])
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro k; fin_cases k
    · exact le_rfl
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) y j)
  · exact ⟨1, SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) y j⟩

theorem SurrealSumMission_rankVec_both_lt (x y : F)
    (i : SurrealSumMission_SurrealLike.left (F := F) x)
    (j : SurrealSumMission_SurrealLike.left (F := F) y) :
    SurrealSumMission_PreGF.VecLex
      (SurrealSumMission_PreGF.rankVec (F := F)
        ![SurrealSumMission_SurrealLike.leftm (F := F) x i,
          SurrealSumMission_SurrealLike.leftm (F := F) y j])
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro k; fin_cases k
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) x i)
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) y j)
  · exact ⟨0, SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) x i⟩

theorem SurrealSumMission_rankVec_both_right_lt (x y : F)
    (i : SurrealSumMission_SurrealLike.right (F := F) x)
    (j : SurrealSumMission_SurrealLike.right (F := F) y) :
    SurrealSumMission_PreGF.VecLex
      (SurrealSumMission_PreGF.rankVec (F := F)
        ![SurrealSumMission_SurrealLike.rightm (F := F) x i,
          SurrealSumMission_SurrealLike.rightm (F := F) y j])
      (SurrealSumMission_PreGF.rankVec (F := F) ![x, y]) := by
  apply SurrealSumMission_PreGF.rankVec_lex
  · intro k; fin_cases k
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) x i)
    · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) y j)
  · exact ⟨0, SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) x i⟩

noncomputable def SurrealSumMission_mul_rel : (F × F) → (F × F) → Prop :=
  fun p q => SurrealSumMission_PreGF.VecLex
    (SurrealSumMission_PreGF.rankVec (F := F) ![p.1, p.2])
    (SurrealSumMission_PreGF.rankVec (F := F) ![q.1, q.2])

theorem SurrealSumMission_mul_rel_wf : WellFounded (SurrealSumMission_mul_rel (F := F)) :=
  InvImage.wf (fun p : F × F => SurrealSumMission_PreGF.rankVec (F := F) ![p.1, p.2])
    (SurrealSumMission_PreGF.VecLex_wf 2)

/-- Multiplication, the level-1 genetic function of surgenclass.tex section 4.1:
    `g = {(δ,(X,L),(L,X),(L,L)), (δ,(R,X),(X,R),(R,R)) |
           (δ,(X,R),(L,X),(L,R)), (δ,(R,X),(X,L),(R,L))}` with δ(x,y,z)=x+y-z. -/
noncomputable def SurrealSumMission_mul (x y : F) : F :=
  WellFounded.fix (SurrealSumMission_mul_rel_wf (F := F))
    (fun p IH =>
      SurrealSumMission_SurrealLike.cut (F := F)
        ({z : F |
          (∃ i : SurrealSumMission_SurrealLike.left (F := F) p.1,
            ∃ j : SurrealSumMission_SurrealLike.left (F := F) p.2,
            z = SurrealSumMission_PreGF.eval (SurrealSumMission_addSubGF F)
              ![IH (p.1, SurrealSumMission_SurrealLike.leftm (F := F) p.2 j)
                  (SurrealSumMission_rankVec_left_snd_lt (F := F) p.1 p.2 j),
                IH (SurrealSumMission_SurrealLike.leftm (F := F) p.1 i, p.2)
                  (SurrealSumMission_PreGF.rankVec_left_lt (F := F) p.1 p.2 i),
                IH (SurrealSumMission_SurrealLike.leftm (F := F) p.1 i,
                      SurrealSumMission_SurrealLike.leftm (F := F) p.2 j)
                  (SurrealSumMission_rankVec_both_lt (F := F) p.1 p.2 i j)]) ∨
          (∃ i : SurrealSumMission_SurrealLike.right (F := F) p.1,
            ∃ j : SurrealSumMission_SurrealLike.right (F := F) p.2,
            z = SurrealSumMission_PreGF.eval (SurrealSumMission_addSubGF F)
              ![IH (SurrealSumMission_SurrealLike.rightm (F := F) p.1 i, p.2)
                  (SurrealSumMission_rankVec_right_fst_lt (F := F) p.1 p.2 i),
                IH (p.1, SurrealSumMission_SurrealLike.rightm (F := F) p.2 j)
                  (SurrealSumMission_rankVec_right_snd_lt (F := F) p.1 p.2 j),
                IH (SurrealSumMission_SurrealLike.rightm (F := F) p.1 i,
                      SurrealSumMission_SurrealLike.rightm (F := F) p.2 j)
                  (SurrealSumMission_rankVec_both_right_lt (F := F) p.1 p.2 i j)])})
        ({z : F |
          (∃ i : SurrealSumMission_SurrealLike.left (F := F) p.1,
            ∃ j : SurrealSumMission_SurrealLike.right (F := F) p.2,
            z = SurrealSumMission_PreGF.eval (SurrealSumMission_addSubGF F)
              ![IH (p.1, SurrealSumMission_SurrealLike.rightm (F := F) p.2 j)
                  (SurrealSumMission_rankVec_right_snd_lt (F := F) p.1 p.2 j),
                IH (SurrealSumMission_SurrealLike.leftm (F := F) p.1 i, p.2)
                  (SurrealSumMission_PreGF.rankVec_left_lt (F := F) p.1 p.2 i),
                IH (SurrealSumMission_SurrealLike.leftm (F := F) p.1 i,
                      SurrealSumMission_SurrealLike.rightm (F := F) p.2 j)
                  (by
                    apply SurrealSumMission_PreGF.rankVec_lex
                    · intro k; fin_cases k
                      · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) p.1 i)
                      · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) p.2 j)
                    · exact ⟨0, SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) p.1 i⟩)]) ∨
          (∃ i : SurrealSumMission_SurrealLike.right (F := F) p.1,
            ∃ j : SurrealSumMission_SurrealLike.left (F := F) p.2,
            z = SurrealSumMission_PreGF.eval (SurrealSumMission_addSubGF F)
              ![IH (SurrealSumMission_SurrealLike.rightm (F := F) p.1 i, p.2)
                  (SurrealSumMission_rankVec_right_fst_lt (F := F) p.1 p.2 i),
                IH (p.1, SurrealSumMission_SurrealLike.leftm (F := F) p.2 j)
                  (SurrealSumMission_rankVec_left_snd_lt (F := F) p.1 p.2 j),
                IH (SurrealSumMission_SurrealLike.rightm (F := F) p.1 i,
                      SurrealSumMission_SurrealLike.leftm (F := F) p.2 j)
                  (by
                    apply SurrealSumMission_PreGF.rankVec_lex
                    · intro k; fin_cases k
                      · exact le_of_lt (SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) p.1 i)
                      · exact le_of_lt (SurrealSumMission_SurrealLike.rank_leftm_lt (F := F) p.2 j)
                    · exact ⟨0, SurrealSumMission_SurrealLike.rank_rightm_lt (F := F) p.1 i⟩)])})) (x, y)


/-- The paper's unary genetic functions are the arity-one codes; interpolation
uses these. Higher arities (e.g. the arity-two addition code and the arity-three
`x + y - z` code above) are needed for defining multiplication. -/
abbrev SurrealSumMission_GeneticFunction (F : Type*) [SurrealSumMission_SurrealLike F] :=
  SurrealSumMission_PreGF F 1

def SurrealSumMission_Interpolates
    (g : SurrealSumMission_GeneticFunction F) (f : ℕ → F) : Prop :=
  ∀ n : ℕ, SurrealSumMission_PreGF.eval g ![n] = f n

def SurrealSumMission_IsCanonicalInterpolant
    (g : SurrealSumMission_GeneticFunction F) (f : ℕ → F) : Prop :=
  SurrealSumMission_Interpolates F g f ∧
    ∀ h : SurrealSumMission_GeneticFunction F, SurrealSumMission_Interpolates F h f →
      (∀ x : F, SurrealSumMission_PreGF.eval g ![x] =
        SurrealSumMission_PreGF.eval h ![x]) ∨
      SurrealSumMission_PreGF.birthday g < SurrealSumMission_PreGF.birthday h


