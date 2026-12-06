-- Prove2me | Definitions.hex_df.hex_7a.Def_SscBinaryGcd
-- name    : SscBinaryGcd
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:39.359929+00:00
-- url     : https://prove2.me/theorems/df7a1955-9595-5653-a98a-d660fb3cfdc7
-- title:
--   A bounded Euclidean algorithm
-- statement:
--   Computes the binary greatest common divisor. Every two remainder steps at least halve the second argument.

import Definitions.hex_a1.hex_f2.Def_SscBinaryNat

namespace Ssc.D1.BinaryGcd

open WordCode WordCode.WordFunction WordCode.WordRecords WordCode.WordIteration BinaryMagnitude

def move (p : ℕ×ℕ) := if p.2=0 then p else (p.2,p.1%p.2)

def wire (p : ℕ×ℕ) := framed (BinaryNat.write p.1) (BinaryNat.write p.2)

def step (raw : List Bool) := if bitsValue (rest raw)=0 then raw else
  framed (rest raw) (BinaryNat.write (bitsValue (start raw)%bitsValue (rest raw)))

noncomputable def update (sound : Sound) : Routine (fun s : Store 1=>step (s 0)) := by
  let w := argument (0:Fin 1)
  let y := tailWords w
  let r := BinaryNat.mod sound (firstWord w) y
  apply (whenTrue (atMost sound y (literal [])) w (framedWord y r)).convert
  intro s
  change (if decide (bitsValue (rest (s 0))≤0) then _ else _)=_
  simp [step]

theorem wired (p : ℕ×ℕ) : step (wire p)=wire (move p) := by
  by_cases h : p.2=0 <;> simp only [step,wire,(split ..).1,(split ..).2,BinaryNat.read,h,move,if_true,if_false] <;> rfl

theorem preserves (p : ℕ×ℕ) : (move p).1.gcd (move p).2=p.1.gcd p.2 := by
  by_cases h : p.2=0
  · simp [move,h]
  · simp only [move,h,if_false]
    exact (Nat.gcd_comm ..).trans ((Nat.gcd_rec _ _).symm.trans (Nat.gcd_comm ..))

theorem half (p : ℕ×ℕ) : 2*(move (move p)).2≤p.2 := by
  obtain ⟨a,b⟩ := p
  by_cases hb : b=0
  · simp [move,hb]
  by_cases hr : a%b=0
  · simp [move,hb,hr]
  let r := a%b
  have small : r<b := Nat.mod_lt _ (by omega)
  have pos : 0<r := by change 0<a%b; omega
  change 2*(move (move (a,b))).2≤b
  simp only [move,hb,hr,if_false]
  change 2*(b%r)≤b
  by_cases lower : 2*r≤b
  · have := Nat.mod_lt b pos; omega
  · rw [Nat.mod_eq_sub_mod (by omega : r≤b),Nat.mod_eq_of_lt (by omega : b-r<r)]
    omega

theorem maximum (p : ℕ×ℕ) : max (move p).1 (move p).2≤max p.1 p.2 := by
  by_cases h : p.2=0
  · simp [move,h]
  · simp only [move,h,if_false]
    exact max_le (le_max_right ..) ((Nat.mod_lt _ (by omega : 0<p.2)).le.trans (le_max_right ..))

theorem fit (w : ℕ) (p : ℕ×ℕ) (bound : max p.1 p.2<2^w) : (wire p).length≤3*w+1 := by
  have a := Nat.size_le.mpr ((le_max_left ..).trans_lt bound : p.1<2^w)
  have b := Nat.size_le.mpr ((le_max_right ..).trans_lt bound : p.2<2^w)
  simp [wire,framed]; omega

theorem finish (d w : ℕ) (p : ℕ×ℕ) (small : p.2<2^d) (bound : max p.1 p.2<2^w) :
    repeated step (3*w+1) (2*d) (wire p)=wire (p.1.gcd p.2,0) := by
  induction d generalizing p with
  | zero =>
    have h : p.2=0 := by simpa using small
    obtain ⟨a,b⟩ := p; change b=0 at h; subst b; simp [repeated]
  | succ d ih =>
    have n₁ := (maximum p).trans_lt bound
    have n₂ := (maximum (move p)).trans_lt n₁
    have y := half p
    have sm : (move (move p)).2<2^d := by rw [pow_succ] at small; omega
    rw [show 2*(d+1)=2*d+1+1 by omega,repeated,wired,List.take_of_length_le (fit _ _ n₁),
      repeated,wired,List.take_of_length_le (fit _ _ n₂),ih _ sm n₂,preserves,preserves]

noncomputable def routine {n} {x y : Store n→List Bool} (sound : Sound) (X : Routine x) (Y : Routine y) :
    BinaryNat.Realizes (fun s=>(bitsValue (x s)).gcd (bitsValue (y s))) := by
  let w := larger (size X) (size Y)
  let init := framedWord (BinaryNat.normalize sound X) (BinaryNat.normalize sound Y)
  let cap := plus (times (constant 3) w) (constant 1)
  let result := iterateWithin (update sound) init cap (times (constant 2) (size Y))
  apply (firstWord result).convert
  intro s
  let p := (bitsValue (x s), bitsValue (y s))
  let width := max (x s).length (y s).length
  change start (repeated step (3*width+1) (2*(y s).length) (wire p))=_
  have hx := (WordCounter.below (x s)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (x s).length (y s).length))
  have hy := (WordCounter.below (y s)).trans_le (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right (x s).length (y s).length))
  rw [finish _ _ _ (WordCounter.below _) (max_lt hx hy)]
  exact (split ..).1

end Ssc.D1.BinaryGcd


