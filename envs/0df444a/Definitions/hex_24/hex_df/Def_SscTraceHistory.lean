-- Prove2me | Definitions.hex_24.hex_df.Def_SscTraceHistory
-- name    : SscTraceHistory
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:48.077307+00:00
-- url     : https://prove2.me/theorems/24dfc43d-5795-5dbb-9de3-a5003de34612
-- title:
--   Precision along the actual call path
-- statement:
--   Extend the sequence of grid shifts while maintaining the precision and edge bounds.

import Definitions.hex_3a.hex_a0.Def_SscPrecisionPath
import Definitions.hex_2b.hex_b6.Def_SscNodeDimensions

namespace Ssc.D1.TraceHistory

def History (C s L seed depth precision : ℕ) := ∃(edges : ℕ→ℕ) (node : ∀j,Grid (packetLogSize L j)),
  (∀j<depth,leafThreshold s L<edges j ∧ edges j*8^j≤C*s) ∧ pathPrecision L seed edges node depth=precision

theorem root (C s L seed : ℕ) : History C s L seed 0 seed :=
  ⟨fun _=>0,fun _=>0,fun _ j=>False.elim (Nat.not_lt_zero _ j),rfl⟩

theorem agree (L seed : ℕ) (M N : ℕ→ℕ) (a b : ∀j,Grid (packetLogSize L j)) (depth : ℕ)
    (equal : ∀j<depth,M j=N j ∧ a j=b j) : pathPrecision L seed M a depth=pathPrecision L seed N b depth := by
  induction depth with
  | zero => rfl
  | succ d prev =>
    have hx := equal d (Nat.lt_succ_self _)
    simp only [pathPrecision,hx.1,hx.2,prev (fun j hj=>equal j (by omega))]

theorem extend {C s L seed d p} (path : History C s L seed d p) (m : ℕ) (t : Grid (packetLogSize L d))
    (internal : leafThreshold s L<m) (shrink : m*8^d≤C*s) :
    ∃(edges : ℕ→ℕ) (node : ∀j,Grid (packetLogSize L j)),
      (∀j≤d,leafThreshold s L<edges j ∧ edges j*8^j≤C*s) ∧ edges d=m ∧ node d=t ∧ pathPrecision L seed edges node d=p := by
  obtain ⟨e,u,bounds,precision⟩ := path
  let M := Function.update e d m
  let T := Function.update u d t
  have same (j : ℕ) (hj : j<d) : M j=e j ∧ T j=u j :=
    ⟨Function.update_of_ne (Nat.ne_of_lt hj) ..,Function.update_of_ne (Nat.ne_of_lt hj) ..⟩
  have atM : M d=m := Function.update_self ..
  have atT : T d=t := Function.update_self ..
  refine ⟨M,T,?_,atM,atT,(agree L seed M e T u d same).trans precision⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le hj with lt|rfl
  · rw [(same j lt).1]; exact bounds j lt
  · rw [atM]; exact ⟨internal,shrink⟩

theorem down {C s L seed d p} (path : History C s L seed d p) (m : ℕ) (t : Grid (packetLogSize L d))
    (internal : leafThreshold s L<m) (shrink : m*8^d≤C*s) :
    History C s L seed (d+1) (nodePrecision (phaseWidth L d) m p t) := by
  obtain ⟨M,T,edges,hm,ht,prec⟩ := extend path m t internal shrink
  exact ⟨M,T,fun j hj=>edges j (by omega),by simp only [pathPrecision,hm,ht,prec]⟩

theorem increase {u m a s p : ℕ} (pos : 0<u) (tiles : (2^a)^1000≤s) (t : Grid a) :
    nodePrecision u m p t≤p+32*m*s := by
  have room : 2^a≤s := (Nat.le_self_pow (by decide : 1000≠0) _).trans tiles
  have noise : 8*m*(a+1)≤8*m*s := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le room)
  have mult : (3*m+u-1)/u≤3*m := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).2
    calc
      3*m+u-1<3*m+u := Nat.sub_lt (by omega) (by decide)
      _ ≤ 3*m*u+u := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _
      _ = _ := (Nat.succ_mul _ _).symm
  have gain : 8*((3*m+u-1)/u)*2^(a-gridLevel t)≤8*(3*m)*s :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ mult) ((Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans room)
  unfold nodePrecision
  nlinarith only [gain,noise]

theorem reserve {u m a s p E original h} (pos : 0<u) (tiles : (2^a)^1000≤s) (t : Grid a)
    (prior : p+64*m*s≤original+64*E*s) (shrink : 8*h≤m) :
    nodePrecision u m p t+64*h*s≤original+64*E*s := by
  have half : 2*h≤m := by omega
  have gain := increase (p:=p) (m:=m) pos tiles t
  have paid := Nat.mul_le_mul_right (32*s) half
  nlinarith only [prior,gain,paid]

end Ssc.D1.TraceHistory


