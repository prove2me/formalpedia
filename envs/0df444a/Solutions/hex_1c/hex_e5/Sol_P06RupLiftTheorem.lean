-- Prove2me | solution 1 for P06RupLiftTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:12:27.600457+00:00
-- url     : https://prove2.me/submissions/430562cc-0b3c-45e2-aa2d-5df9b2843a7c

import Definitions.hex_ca.hex_c0.Def_P06RupLift
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

namespace RupLift

variable {R I : Type} [CommRing R] [CharP R 2] [Fintype I] {f : I → R} {x y : R}

private def Span (f : I → R) (x : R) : Prop := ∃ a : I → R, linear a f = x

private theorem single (f : I → R) (i : I) : Span f (f i) := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, by simp [linear, ite_mul]⟩

private theorem plus (hx : Span f x) (hy : Span f y) : Span f (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨fun i => a i + b i, by simp [linear,add_mul,Finset.sum_add_distrib]⟩

private theorem scale (c : R) (hx : Span f x) : Span f (c*x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨fun i => c * a i, by simp [linear,mul_assoc,Finset.mul_sum]⟩

private theorem telescoping (g : R) (l : List R)
    (h : ∀ z ∈ l, Span f (g*(1+z))) : Span f (g*(1+l.prod)) := by
  induction l with
  | nil => exact ⟨fun _ => 0,by simp [linear,CharTwo.add_self_eq_zero]⟩
  | cons x xs ih =>
    have ha := h x (by simp)
    have hb := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have he : g*(1+(x :: xs).prod) = g*(1+x) + x*(g*(1+xs.prod)) := by
      rw [List.prod_cons]
      calc
        _ = g*(1+x*xs.prod)+(g*x+g*x) := by rw [CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by ring
    rw [he]
    exact plus ha (scale _ hb)

private theorem lift_reason {db : R → Prop} {g : List R} {z : R}
    (available : ∀ a, db a → Span f a) (h : UnitProof db g z) : Span f (g.prod*z) := by
  induction h with
  | step l u v fs he reason _ ih =>
    have ha := scale v.prod (available _ reason)
    have hb := scale l (telescoping g.prod fs ih)
    have eq : g.prod*l = v.prod*(u.prod*(l*fs.prod)) + l*(g.prod*(1+fs.prod)) := by
      rw [he.prod_eq,List.prod_append]
      let w := v.prod*(u.prod*(l*fs.prod))
      calc
        _ = u.prod*v.prod*l + (w+w) := by rw [CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by unfold w; ring
    rw [eq]
    exact plus ha hb

private theorem compile {db : R → Prop} (h : Refutation db)
    (available : ∀ z, db z → Span f z) : Span f 1 := by
  induction h with
  | done db hempty => exact available 1 hempty
  | learn db g conflict _ ih =>
    apply ih
    rintro z (hz|rfl)
    · exact available z hz
    · simpa only [mul_one] using lift_reason available conflict

private theorem restore (q : ℕ) (s : Slot R) (bound : ∀ e ∈ s, e.2 ≤ q) :
    clean s ^ q = extra q s * raw s := by
  induction s with
  | nil => simp [clean,extra,raw]
  | cons e es ih =>
    have hm := bound e List.mem_cons_self
    have he := ih fun z hz => bound z (List.mem_cons_of_mem _ hz)
    change (e.1 * clean es) ^ q = (e.1 ^ (q-e.2) * extra q es) * (e.1 ^ e.2 * raw es)
    rw [mul_pow,he]
    calc
      _ = (e.1 ^ (q-e.2) * e.1 ^ e.2) * (extra q es * raw es) := by
        rw [← pow_add,Nat.sub_add_cancel hm]
      _ = _ := by ac_rfl

end RupLift

open RupLift

theorem solution : ∀ (R : Type) [CommRing R] [CharP R 2] (I : Type) [Fintype I] (s : I → RupLift.Slot R) (k : ℕ), (∀ i, ∀ e ∈ s i, e.2 ≤ 2^k) → RupLift.Refutation (RupLift.start s) → RupLift.Transfer s (2^k) := by
  intro R _ _ I _ s k bound h
  obtain ⟨a,he⟩ := compile (f:=fun i => clean (s i)) h (by
    rintro _ ⟨i,rfl⟩
    exact single _ i)
  refine ⟨a,by simp [linear],he,by simp [linear],?_⟩
  have hv := congrArg (iterateFrobenius R 2 k) he
  simp only [linear,map_sum,map_mul,map_one,iterateFrobenius_def] at hv
  change (∑ i, (a i ^ 2 ^ k * extra (2^k) (s i)) * raw (s i)) = 1
  calc
    _ = ∑ i, a i ^ 2 ^ k * clean (s i) ^ 2 ^ k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [restore _ _ (bound i),mul_assoc]
    _ = 1 := hv
