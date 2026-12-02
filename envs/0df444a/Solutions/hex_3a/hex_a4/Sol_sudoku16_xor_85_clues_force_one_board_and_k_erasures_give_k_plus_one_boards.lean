-- Prove2me | solution 1 for sudoku16_xor_85_clues_force_one_board_and_k_erasures_give_k_plus_one_boards
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T20:09:17.658154+00:00
-- url     : https://prove2.me/submissions/e5b14e20-3b23-4e40-a1a1-d8c66a23b47c

import Theorems.hex_ab.hex_12.Thm_sudoku16_xor_85_displayed_clues_hit_every_alternative
import Theorems.hex_27.hex_40.Thm_sudoku16_xor_deleting_k_of_the_85_clues_leaves_at_least_k_plus_one_completions
import Theorems.hex_8d.hex_89.Thm_sudoku16_xor_each_of_85_specific_clues_is_indispensable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.BitIndices

set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Xor85Critical
abbrev Pair := Fin 4 × Fin 4
abbrev Cell := Fin 4 × Fin 4 × Fin 4 × Fin 4
def xor4 (x y : Fin 4) : Fin 4 := ⟨(x.val ^^^ y.val)%4,Nat.mod_lt _ (by decide)⟩
def grid : Cell → Pair := fun (a,b,c,d) => (xor4 a d,xor4 b c)
def valid (g : Cell → Pair) :=
  (∀ a b c d c' d', g (a,b,c,d)=g (a,b,c',d') → c=c' ∧ d=d') ∧
  (∀ a b c d a' b', g (a,b,c,d)=g (a',b',c,d) → a=a' ∧ b=b') ∧
  (∀ a b c d b' d', g (a,b,c,d)=g (a,b',c,d') → b=b' ∧ d=d')
def key (s : Pair) : Nat := 4*s.1.val+s.2.val
def pairOf (n : Nat) : Pair :=
  (⟨(n/4)%4,Nat.mod_lt _ (by decide)⟩,⟨n%4,Nat.mod_lt _ (by decide)⟩)
def number (p : Cell) : Nat := 64*p.1.val+16*p.2.1.val+4*p.2.2.1.val+p.2.2.2.val
def cellOf (n : Nat) : Cell :=
  ((pairOf (n/16)).1,(pairOf (n/16)).2,(pairOf n).1,(pairOf n).2)
theorem key_lt : ∀ s : Pair, key s < 16 := by decide +kernel
theorem number_lt : ∀ p : Cell, number p < 256 := by decide +kernel
theorem pair_key : ∀ s : Pair, pairOf (key s)=s := by decide +kernel
theorem cell_number : ∀ p : Cell, cellOf (number p)=p := by decide +kernel

private def clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
private def place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
private def numericGrid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
private def given : Finset Cell := ([(0,0,0,0),(0,0,0,1),(0,0,1,1),(0,0,2,2),(0,0,3,3),(0,1,0,2),(0,1,1,3),(0,1,2,1),(0,1,2,3),(0,1,3,0),(0,2,0,1),(0,2,0,3),(0,2,1,0),(0,2,1,2),(0,2,2,0),(0,2,3,0),(0,3,0,0),(0,3,1,2),(0,3,2,0),(0,3,2,3),(0,3,3,1),(0,3,3,2),(1,0,0,2),(1,0,1,2),(1,0,2,0),(1,0,2,2),(1,0,3,1),(1,0,3,3),(1,1,0,0),(1,1,0,3),(1,1,1,1),(1,1,1,2),(1,1,2,0),(1,1,3,2),(1,2,0,1),(1,2,1,0),(1,2,2,3),(1,2,3,2),(1,2,3,3),(1,3,0,2),(1,3,1,1),(1,3,1,3),(1,3,2,1),(1,3,3,0),(2,0,0,0),(2,0,1,0),(2,0,1,2),(2,0,1,3),(2,0,2,1),(2,0,3,0),(2,1,0,1),(2,1,1,0),(2,1,2,2),(2,1,3,2),(2,1,3,3),(2,2,0,0),(2,2,1,1),(2,2,2,2),(2,2,2,3),(2,2,3,1),(2,3,0,2),(2,3,0,3),(2,3,1,3),(2,3,2,0),(2,3,3,1),(3,0,0,3),(3,0,1,0),(3,0,1,1),(3,0,2,3),(3,0,3,2),(3,1,0,3),(3,1,1,2),(3,1,2,1),(3,1,3,0),(3,1,3,1),(3,2,0,2),(3,2,1,3),(3,2,2,0),(3,2,2,1),(3,2,3,2),(3,3,0,0),(3,3,0,1),(3,3,1,0),(3,3,2,2),(3,3,3,3)] : List (Fin 4 × Fin 4 × Fin 4 × Fin 4)).toFinset

private theorem pairNat : ∀ i : Fin 16, key (pairOf i.val) = i.val := by decide +kernel
private theorem pack_eq {s t : Pair} (eq : key s=key t) : s=t :=
  (pair_key s).symm.trans ((congrArg pairOf eq).trans (pair_key t))
private theorem gridValue : ∀ p : Cell, key (grid p) = numericGrid (number p) := by decide +kernel
private theorem back : ∀ n : Fin 256, number (cellOf n.val)=n.val := by decide +kernel
private theorem rowAt : ∀ a b c d : Fin 4, place (key (a,b)) (key (c,d)) = number (a,b,c,d) := by decide +kernel
private theorem colAt : ∀ a b c d : Fin 4, place (16+key (c,d)) (key (a,b)) = number (a,b,c,d) := by decide +kernel
private theorem boxAt : ∀ a b c d : Fin 4, place (32+key (a,c)) (key (b,d)) = number (a,b,c,d) := by decide +kernel
private theorem numberGiven (p : Cell) (hp : p ∈ given) : number p ∈ clues := by
  have listed : given = (clues.map cellOf).toFinset := by rfl
  rw [listed] at hp
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  have small : clues.all (fun n => decide (n<256)) = true := by decide +kernel
  have bn := back (⟨n,of_decide_eq_true (List.all_eq_true.mp small n hn)⟩ : Fin 256)
  change number (cellOf n) = n at bn
  rwa [bn]
private def interpreted (g : Nat → Nat) (p : Cell) := pairOf (g (number p))
private theorem faithful {g : Nat → Nat} (bound : ∀ n < 256, g n<16) (p : Cell) :
    key (interpreted g p)=g (number p) := pairNat ⟨_,bound _ (number_lt p)⟩
private theorem legal_of_numeric {g : Nat → Nat} (bound : ∀ n < 256, g n<16)
    (houses : ∀ h < 48, ((List.range 16).map (fun j => g (place h j))).Nodup) : valid (interpreted g) := by
  have recover (h : Nat) (hh : h<48) (j k : Pair) (eq : g (place h (key j))=g (place h (key k))) : j=k :=
    pack_eq (List.inj_on_of_nodup_map (houses h hh) (List.mem_range.mpr (key_lt j)) (List.mem_range.mpr (key_lt k)) eq)
  have eqAt (p q : Cell) (he : interpreted g p = interpreted g q) : g (number p)=g (number q) :=
    (faithful bound p).symm.trans ((congrArg key he).trans (faithful bound q))
  refine ⟨?_,?_,?_⟩
  · intro a b c d c' d' he
    have h := recover (key (a,b)) (by have := key_lt (a,b); omega) (c,d) (c',d')
      (by simpa only [rowAt] using eqAt _ _ he)
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro a b c d a' b' he
    have h := recover (16+key (c,d)) (by have := key_lt (c,d); omega) (a,b) (a',b')
      (by simpa only [colAt] using eqAt _ _ he)
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro a b c d b' d' he
    have h := recover (32+key (a,c)) (by have := key_lt (a,c); omega) (b,d) (b',d')
      (by simpa only [boxAt] using eqAt _ _ he)
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
theorem _root_.solution :
    let clues : List Nat := [0,1,5,10,15,18,23,25,27,28,33,35,36,38,40,44,48,54,56,59,61,62,66,70,72,74,77,79,80,83,85,86,88,94,97,100,107,110,111,114,117,119,121,124,128,132,134,135,137,140,145,148,154,158,159,160,165,170,171,173,178,179,183,184,189,195,196,197,203,206,211,214,217,220,221,226,231,232,233,238,240,241,244,250,255]
    let place := fun (h j : Nat) => if h<16 then 16*h+j else if h<32 then 16*j+h%16 else 16*(4*(h%16/4)+j/4)+4*(h%4)+j%4
    let grid := fun (p : Nat) => 4*(p/64 ^^^ p%4)+(p/16%4 ^^^ p/4%4)
    clues.toFinset.card = 85 ∧
      (∀ g : Nat → Nat, (∀ p < 256, g p < 16) →
        (∀ h < 48, ((List.range 16).map (fun j => g (place h j))).Nodup) →
        (∀ q ∈ clues, g q = grid q) → ∀ p < 256, g p = grid p) ∧
    ∀ removed : Finset Nat, removed ⊆ clues.toFinset →
      ∃ boards : Fin (removed.card + 1) → Nat → Nat,
        Function.Injective (fun i (p : Fin 256) => boards i p.val) ∧
        ∀ i, (∀ p < 256, boards i p < 16) ∧
          (∀ h < 48, ((List.range 16).map (fun j => boards i (place h j))).Nodup) ∧
          ∀ q ∈ clues, q ∉ removed → boards i q = grid q := by
  change clues.toFinset.card = 85 ∧ _ ∧ _
  refine ⟨sudoku16_xor_each_of_85_specific_clues_is_indispensable.1, ?_, sudoku16_xor_deleting_k_of_the_85_clues_leaves_at_least_k_plus_one_completions⟩
  intro g bound houses agree n hn
  have same : interpreted g=grid := by
    by_contra differs
    obtain ⟨p,hp,wrong⟩ := sudoku16_xor_85_displayed_clues_hit_every_alternative (interpreted g) (legal_of_numeric bound houses) differs
    have val := agree (number p) (numberGiven p hp)
    exact wrong (pack_eq ((faithful bound p).trans (val.trans (gridValue p).symm)))
  have h := (faithful bound (cellOf n)).symm.trans ((congrArg key (congrFun same (cellOf n))).trans (gridValue (cellOf n)))
  have p := back (⟨n,hn⟩ : Fin 256)
  change number (cellOf n)=n at p
  simpa only [p,numericGrid] using h
end Xor85Critical
#print axioms solution
