-- Prove2me | Definitions.hex_59.hex_ce.Def_SscVisitCharges
-- name    : SscVisitCharges
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:28:40.172064+00:00
-- url     : https://prove2.me/theorems/59cefb60-6b69-5d20-a724-dbde8ca87466
-- title:
--   Work charged at each recursion depth
-- statement:
--   Bound the complete local traversal by a product of the numbers of shifts, points and affordable prefixes.

import Definitions.hex_f0.hex_f9.Def_SscSampleVisit
import Definitions.hex_24.hex_df.Def_SscTraceHistory
import Definitions.hex_ba.hex_7d.Def_SscModulusParameters

namespace Ssc.D1.VisitCharges

open WordCode WordFunction Resources

def shifts (C s : ℕ) := 6*(C*s)
def points (C s : ℕ) := 2*(2*C*s*(s+1)+1)
def precision (C s : ℕ) := C*s+64*(C*s)*s
def count (C s : ℕ) := 3*(C*s)*precision C s
def scale (C s : ℕ) := 256*(shifts C s+1)*(points C s+1)*(count C s+2)

noncomputable def decay (d : ℕ) : ℝ := (Real.sqrt 2/8)^d
noncomputable def factor (C s : ℕ) (c : ℝ) (d : ℕ) := Real.exp ((c*cspExponent s)*decay d)
noncomputable def prefixes (C s : ℕ) (c : ℝ) (d : ℕ) :=
  ⌊((count C s:ℝ)+1)*factor C s c d⌋₊

def branch (n q h : ℕ) := 256*(n+1)*(q+1)*(h+1)
noncomputable def tariff (C s : ℕ) (c : ℝ) (d : ℕ) := branch (shifts C s) (points C s) (prefixes C s c d)
def perPoint (h K : ℕ) := 1+h*(1+(64*(1+K)+1))+1

theorem point {x N t h K} (enough : prefixCount (PointFold.tiers x N t) (PointFold.budget x N t)≤h) :
    SampleVisit.price x N t K≤perPoint h K := by
  unfold SampleVisit.price perPoint
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ enough) _) _

theorem node {n q h K : ℕ} (pos : 0<K) :
    1+n*(1+q*perPoint h K+1)+1≤branch n q h*K := by
  cases K with
  | zero => omega
  | succ K => unfold branch perPoint; ring_nf; omega

theorem branchMono {n q n' q' h : ℕ} (hn : n≤n') (hq : q≤q') : branch n q h≤branch n' q' h := by
  unfold branch
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))

theorem scalePower (C : ℕ) : ∃D,∀s≥2,scale C s≤s^D := by
  let n := Bound.size
  let q := Bound.mul (.const C) n
  let sh := Bound.mul (.const 6) q
  let pt := Bound.mul (.const 2) (.add (.mul (.mul (.mul (.const 2) (.const C)) n) (.add n (.const 1))) (.const 1))
  let pr := Bound.add q (.mul (.mul (.const 64) q) n)
  let cnt := Bound.mul (.mul (.const 3) q) pr
  let bound := Bound.mul (.mul (.mul (.const 256) (.add sh (.const 1))) (.add pt (.const 1))) (.add cnt (.const 2))
  exact bound.power

theorem tariffPos (C s : ℕ) (c : ℝ) (d : ℕ) : 0<tariff C s c d := by unfold tariff branch; positivity

theorem tariffCap (C s : ℕ) (c : ℝ) (d : ℕ) (one : 1≤factor C s c d) :
    (tariff C s c d:ℝ)≤(scale C s:ℝ)*factor C s c d := by
  let z := factor C s c d
  have h : (prefixes C s c d:ℝ)≤((count C s:ℝ)+1)*z := Nat.floor_le (by positivity : 0≤((count C s:ℝ)+1)*factor C s c d)
  have cap : ((prefixes C s c d:ℝ)+1)≤((count C s:ℝ)+2)*z := by change 1≤z at one; linarith
  unfold tariff branch scale
  push_cast
  calc
    _ ≤ 256*((shifts C s:ℝ)+1)*((points C s:ℝ)+1)*(((count C s:ℝ)+2)*z) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by ring

def expansion (price : ℕ→ℕ) (d : ℕ) : ℕ→ℕ
  | 0 => 1
  | h+1 => price d*expansion price (d+1) h

theorem append (fee : ℕ→ℕ) (h d : ℕ) : expansion fee d (h+1)=expansion fee d h*fee (d+h) := by
  induction h generalizing d with
  | zero => simp [expansion]
  | succ h ih =>
    rw [expansion,ih (d+1),←Nat.mul_assoc]
    change expansion fee d (h+1)*fee (d+1+h)=_
    rw [show d+1+h=d+(h+1) by omega]

theorem positive {fee : ℕ→ℕ} (p : ∀i,0<fee i) (d h : ℕ) : 0<expansion fee d h := by
  induction h generalizing d with
  | zero => exact Nat.zero_lt_one
  | succ h ih => exact Nat.mul_pos (p d) (ih (d+1))

def limit (C s : ℕ) := Nat.clog 2 (C*s+1)

theorem internalDepth {M C s d : ℕ} (pos : 0<M) (shrink : M*8^d≤C*s) : d<limit C s := by
  by_contra! excess
  have lo := Nat.le_pow_clog (by decide : 1<2) (C*s+1)
  have hi : 2^(limit C s)≤8^d := (Nat.pow_le_pow_right (by decide) excess).trans (Nat.pow_le_pow_left (by decide) d)
  have bound := Nat.le_mul_of_pos_left (8^d) pos
  change C*s+1≤2^(limit C s) at lo
  omega

end Ssc.D1.VisitCharges


