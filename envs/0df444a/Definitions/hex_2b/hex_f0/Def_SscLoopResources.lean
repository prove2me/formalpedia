-- Prove2me | Definitions.hex_2b.hex_f0.Def_SscLoopResources
-- name    : SscLoopResources
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:18.689351+00:00
-- url     : https://prove2.me/theorems/2bf02974-0539-57c6-b5d1-2a7b0f2bc68a
-- title:
--   Bounds for compiled loops
-- statement:
--   A loop with a linear growth bound and linearly bounded iteration count has polynomial instruction cost.

import Definitions.hex_77.hex_aa.Def_SscWordResourceBounds

namespace Ssc.WordCode.Resources

private theorem sizedLoop {v} (i : Fin v) (b : Block v) {g : ℕ} {f : Bound}
    (cost : ∀ n s, 2≤n → Fits s n → b.proc.bound s≤f.eval n)
    (growth : Growth b g) (fuel n cap : ℕ) (s : Store v) (hn : 2≤n) (hs : Fits s n)
    (left : n+g*fuel≤cap) :
    Proc.loopBound i b.proc fuel s≤(f.eval cap+3)*fuel+1 ∧ Fits (Proc.loopResult i b.proc fuel s) cap := by
  induction fuel generalizing s n with
  | zero => exact ⟨by simp [Proc.loopBound],fits_mono hs (by omega)⟩
  | succ k ih =>
    cases h : (s i).isEmpty with
    | true => exact ⟨by simp [Proc.loopBound,h],by simpa [Proc.loopResult,h] using fits_mono hs (show n≤cap by omega)⟩
    | false =>
      have hcap : n+g+g*k≤cap := by rw [Nat.mul_succ] at left; omega
      have tr := ih (n+g) (b.proc.result s) (by omega) (growth n s hn hs) hcap
      have hc := cost cap s (by omega) (fits_mono hs (by omega))
      simp only [Proc.loopBound,Proc.loopResult,h,Bool.false_eq_true,if_false,Nat.mul_succ]
      exact ⟨by omega,tr.2⟩

theorem poly_while {v} (i : Fin v) (b : Block v) (m : Store v→ℕ) (dec : ∀ s, s i≠[] → m (b.proc.result s)<m s)
    (g a : ℕ) (pb : Poly b) (gb : Growth b g) (measure : ∀ n s, 2≤n → Fits s n → m s≤a*n) :
    PolyProc (Proc.whileNonempty i b.proc m dec) := by
  obtain ⟨f,hf⟩ := pb
  let loops := Bound.mul (.const a) .size
  let cap := Bound.add .size (.mul (.const g) loops)
  let elapsed := Bound.mul (.add (f.substitute cap) (.const 3)) loops
  refine ⟨.add cap (.add elapsed (.const 3)),?_⟩
  intro n s hn hs
  have hm := measure n s hn hs
  have range : n+g*m s≤cap.eval n := Nat.add_le_add_left (Nat.mul_le_mul_left g hm) n
  have p := sizedLoop i b (f:=f) (fun n s hn hs => (hf n s hn hs).1) gb (m s) n (cap.eval n) s hn hs range
  have upper := Nat.mul_le_mul_left (f.eval (cap.eval n)+3) hm
  have eh : elapsed.eval n=(f.eval (cap.eval n)+3)*(a*n) := by simp [elapsed,Bound.eval,loops]
  change 2+Proc.loopBound i b.proc (m s) s≤cap.eval n+(elapsed.eval n+3) ∧
    Fits (Proc.loopResult i b.proc (m s) s) (cap.eval n+(elapsed.eval n+3))
  exact ⟨by rw [eh]; omega, fits_mono p.2 (by omega)⟩

private theorem stableLoop {v} (i : Fin v) (b : Block v) (stable : Stable b) (fuel n : ℕ) (s : Store v)
    (hn : 2≤n) (hs : Fits s n) : Fits (Proc.loopResult i b.proc fuel s) n := by
  induction fuel generalizing s with
  | zero => exact hs
  | succ k ih =>
    simp only [Proc.loopResult]
    split
    · exact hs
    · exact ih _ (stable n s hn hs)

theorem tail_stable {v} (i : Fin v) : Stable (Block.tail i) := by
  intro n s hn hs
  exact fits_update hs i (s i).tail (by simp [List.length_tail]; have := hs i; omega)
theorem clear_stable {v} (i : Fin v) : Stable (Block.clear i) := by
  intro n s hn hs
  exact fits_update hs i [] (by simp)
theorem assign_stable {v} (a b : Fin v) : Stable (Block.assign a b) := by
  intro n s hn hs
  exact fits_update hs a (s b) (hs b)

theorem push_growth {v} (i : Fin v) (x : Bool) : Growth (Block.push i x) 1 := by
  intro n s hn hs
  exact fits_update (fits_mono hs (by omega : n≤n+1)) i (x::s i) (by simp; exact hs i)

theorem tail_poly {v} (i : Fin v) : Poly (Block.tail i) :=
  ⟨.size,fun n s hn hs => ⟨hn,tail_stable i n s hn hs⟩⟩

theorem clear_poly {v} (i : Fin v) : Poly (Block.clear i) := by
  apply poly_linear _ 3
  intro n s hn hs
  have used := hs i
  exact ⟨by change 2*(s i).length+3≤_; omega,fits_mono (clear_stable i n s hn hs) (by omega)⟩

theorem assign_poly {v} (a b : Fin v) : Poly (Block.assign a b) := by
  apply poly_linear _ 16
  intro n s hn hs
  have ha := hs a
  have hb := hs b
  exact ⟨by change 13*(s b).length+2*(s a).length+14≤_; omega,
    fits_mono (assign_stable a b n s hn hs) (by omega)⟩

theorem push_poly {v} (i : Fin v) (x : Bool) : Poly (Block.push i x) := by
  apply poly_linear _ 2
  intro n s hn hs
  exact ⟨by change 2≤_; omega,fits_mono (push_growth i x n s hn hs) (by omega)⟩

theorem append_poly {v} (a b : Fin v) : Poly (Block.append a b) := by
  apply poly_linear _ 20
  intro n s hn hs
  have ha := hs a
  have hb := hs b
  refine ⟨?_,fits_update (fits_mono hs (by omega : n≤20*(n+1))) a (s a++s b) (by simp; omega)⟩
  change 13*(s b).length+6*(s a).length+17≤_
  omega

theorem move_poly {v} (a b : Fin v) (h : a≠b) : Poly (Block.moveRev a b h) := by
  apply poly_linear _ 3
  intro n s hn hs
  have ha := hs a
  have hb := hs b
  refine ⟨by change 3*(s a).length+3≤_; omega,?_⟩
  apply fits_update (fits_update (fits_mono hs (by omega : n≤3*(n+1))) a [] (by simp)) b
  simp; omega

theorem times_poly {v} (i : Fin v) (b : Block v) (safe : i∉b.writes) {g : ℕ} (p : Poly b) (growth : Growth b g) :
    Poly (Block.times i b safe) := by
  let body := Block.seq (Block.tail i) b
  have dec (s : Store v) (h : s i≠[]) : (body.proc.result s i).length<(s i).length := by
    rw [show body.proc.result s i=b.proc.result ((Block.tail i).proc.result s) i from rfl,b.frame i safe]
    simp [Block.tail,List.length_tail]; cases eq : s i <;> simp_all
  exact poly_while i body (fun s => (s i).length) dec g 1 (poly_seq (tail_poly i) p)
    (by simpa [body] using growth_seq (tail_stable i) growth) (fun n s _ h => by simpa using h i)

theorem times_stable {v} (i : Fin v) (b : Block v) (safe : i∉b.writes) (h : Stable b) :
    Stable (Block.times i b safe) := by
  intro n s hn hs
  exact stableLoop i (Block.seq (Block.tail i) b) (growth_seq (tail_stable i) h) (s i).length n s hn hs

theorem bit_stable {v} (i : Fin v) (x : Bool) : Stable (Block.storeBit i x) := by
  intro n s hn hs
  have eq : (Block.storeBit i x).proc.result s=Function.update s i [x] := by
    simp [Block.storeBit,Block.seq,Block.clear,Block.push]
  rw [eq]
  exact fits_update hs i [x] (by simp; omega)

theorem bit_poly {v} (i : Fin v) (x : Bool) : Poly (Block.storeBit i x) := poly_seq (clear_poly i) (push_poly i x)

theorem pair_poly {v} (i : Fin v) {z o : Block v} (pz : Poly z) (po : Poly o) : Poly (Block.readPair i z o) :=
  let t := poly_seq (tail_poly i) (tail_poly i)
  branch_poly i (poly_seq t pz) (poly_seq t pz) (poly_seq t po)

theorem pair_growth {v} (i : Fin v) {z o : Block v} {g : ℕ} (pz : Growth z g) (po : Growth o g) :
    Growth (Block.readPair i z o) g :=
  let t := growth_seq (tail_stable i) (tail_stable i)
  by
    unfold Block.readPair
    apply branch_growth
    · simpa only [Nat.zero_add] using growth_seq t pz
    · simpa only [Nat.zero_add] using growth_seq t pz
    · simpa only [Nat.zero_add] using growth_seq t po

end Ssc.WordCode.Resources


