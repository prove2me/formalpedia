-- Prove2me | Definitions.hex_77.hex_aa.Def_SscWordResourceBounds
-- name    : SscWordResourceBounds
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:01.104554+00:00
-- url     : https://prove2.me/theorems/77aaec35-be63-514c-9916-b85a16d1c566
-- title:
--   Polynomial bounds for compiled word procedures
-- statement:
--   Coefficient polynomials bound actual instruction counts and final word lengths. They compose under sequencing and branching.

import Definitions.hex_fe.hex_7f.Def_SscWordBlocks
import Mathlib.Tactic.Ring

namespace Ssc.WordCode.Resources

inductive Bound where
  | size
  | const (n : ℕ)
  | add (a b : Bound)
  | mul (a b : Bound)

namespace Bound

def eval : Bound → ℕ → ℕ
  | .size,n => n
  | .const c,_ => c
  | .add f g,n => eval f n+eval g n
  | .mul f g,n => eval f n*eval g n

def substitute (p : Bound) (x : Bound) : Bound :=
  match p with
  | .size => x
  | .const c => .const c
  | .add a b => .add (a.substitute x) (b.substitute x)
  | .mul a b => .mul (a.substitute x) (b.substitute x)

@[simp] theorem evaluated (p x : Bound) (n : ℕ) : (p.substitute x).eval n=p.eval (x.eval n) := by
  induction p <;> simp_all [substitute,eval]

theorem monotone (p : Bound) : Monotone p.eval := by
  induction p with
  | size => exact monotone_id
  | const => exact monotone_const
  | add f g hf hg => exact fun _ _ h => Nat.add_le_add (hf h) (hg h)
  | mul f g hf hg => exact fun _ _ h => Nat.mul_le_mul (hf h) (hg h)

theorem power (p : Bound) : ∃ d : ℕ, ∀ n : ℕ, 2≤n → p.eval n≤n^d := by
  induction p with
  | size => exact ⟨1,by simp [eval]⟩
  | const c => exact ⟨c,fun n hn => (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left hn _)⟩
  | add a b ha hb =>
    obtain ⟨d,hd⟩ := ha
    obtain ⟨e,he⟩ := hb
    refine ⟨max d e+1,?_⟩
    intro n hn
    have h1 : a.eval n≤n^(max d e) := (hd n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have h2 : b.eval n≤n^(max d e) := (he n hn).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    change a.eval n + b.eval n≤_
    rw [pow_succ]
    exact (Nat.add_le_add h1 h2).trans (by nlinarith [Nat.mul_le_mul_left (n^(max d e)) hn])
  | mul a b ha hb =>
    obtain ⟨d,hd⟩ := ha
    obtain ⟨e,he⟩ := hb
    exact ⟨d+e,fun n hn => (Nat.mul_le_mul (hd n hn) (he n hn)).trans_eq (pow_add n d e).symm⟩

end Bound

def Fits {v} (s : Store v) (n : ℕ) := ∀ j, (s j).length≤n

theorem fits_mono {v} {s : Store v} {a b : ℕ} (h : Fits s a) (le : a≤b) : Fits s b :=
  fun j => (h j).trans le

theorem fits_update {v} {s : Store v} {n : ℕ} (h : Fits s n) (j : Fin v) (x : List Bool) (hx : x.length≤n) :
    Fits (Function.update s j x) n := by
  intro i
  by_cases e : i=j <;> simp [e,hx,h i]

/-- A coefficient polynomial bounds the source execution and every final logical word.
The compiler theorem turns a source bound into a bound on actual tape moves and writes. -/
def PolyProc {v} (c : Proc v) := ∃ p : Bound, ∀ n s, 2≤n → Fits s n →
  c.bound s≤p.eval n ∧ Fits (c.result s) (p.eval n)

abbrev Poly {v} (c : Block v) := PolyProc c.proc

def Growth {v} (c : Block v) (g : ℕ) := ∀ n s, 2≤n → Fits s n → Fits (c.proc.result s) (n+g)

def Stable {v} (c : Block v) := Growth c 0

theorem poly_linear {v} (c : Block v) (a : ℕ) (h : ∀ n s, 2≤n → Fits s n →
    c.proc.bound s≤a*(n+1) ∧ Fits (c.proc.result s) (a*(n+1))) : Poly c :=
  ⟨.mul (.const a) (.add .size (.const 1)),h⟩

theorem poly_seq {v} {a b : Block v} (pa : Poly a) (pb : Poly b) : Poly (Block.seq a b) := by
  obtain ⟨f,hf⟩ := pa
  obtain ⟨g,hg⟩ := pb
  let t := Bound.add f (.const 2)
  refine ⟨.add f (g.substitute t),?_⟩
  intro n s hn hs
  obtain ⟨t1,f1⟩ := hf n s hn hs
  obtain ⟨t2,f2⟩ := hg (f.eval n+2) (a.proc.result s) (by omega) (fits_mono f1 (by omega))
  change a.proc.bound s+b.proc.bound (a.proc.result s)≤f.eval n+(g.substitute t).eval n ∧
    Fits (b.proc.result (a.proc.result s)) (f.eval n+(g.substitute t).eval n)
  simp only [Bound.evaluated]
  exact ⟨Nat.add_le_add t1 t2,fits_mono f2 (by dsimp [t,Bound.eval]; omega)⟩

theorem growth_seq {v} {a b : Block v} {j k : ℕ} (p : Growth a j) (q : Growth b k) :
    Growth (Block.seq a b) (j+k) := by
  intro n s hn hs
  simpa [Block.seq,Nat.add_assoc] using q (n+j) (a.proc.result s) (by omega) (p n s hn hs)

theorem poly_skip {v} : Poly (Block.skip (v:=v)) :=
  ⟨.size,fun _ _ _ h => ⟨Nat.zero_le _,h⟩⟩
theorem stable_skip {v} : Stable (Block.skip (v:=v)) := fun _ _ _ h => h

theorem series_poly {v} (xs : List (Block v)) (h : ∀ x ∈ xs, Poly x) : Poly (Block.series xs) := by
  induction xs with
  | nil => exact poly_skip
  | cons x xs ih => exact poly_seq (h x List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem series_stable {v} (xs : List (Block v)) (h : ∀ x ∈ xs, Stable x) : Stable (Block.series xs) := by
  induction xs with
  | nil => exact stable_skip
  | cons x xs ih => exact growth_seq (h x List.mem_cons_self) (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))

theorem branch_poly {v} (i : Fin v) {e z o : Block v} (pe : Poly e) (pz : Poly z) (po : Poly o) :
    Poly (Block.branch i e z o) := by
  obtain ⟨fe,he⟩ := pe
  obtain ⟨fz,hz⟩ := pz
  obtain ⟨fo,ho⟩ := po
  refine ⟨.add (.add fe fz) (.add fo (.const 4)),?_⟩
  intro n s hn hs
  obtain ⟨te,se⟩ := he n s hn hs
  obtain ⟨tz,sz⟩ := hz n s hn hs
  obtain ⟨to_,so⟩ := ho n s hn hs
  cases hw : s i with
  | nil =>
    simp only [Block.branch,Proc.branch_bound,Proc.branch_result,hw,Proc.choose,Bound.eval]
    exact ⟨by omega,fits_mono se (by omega)⟩
  | cons b xs =>
    cases b <;> simp only [Block.branch,Proc.branch_bound,Proc.branch_result,hw,Proc.choose,Bound.eval]
    · exact ⟨by omega,fits_mono sz (by omega)⟩
    · exact ⟨by omega,fits_mono so (by omega)⟩

theorem branch_growth {v} (i : Fin v) {e z o : Block v} {g : ℕ} (pe : Growth e g) (pz : Growth z g) (po : Growth o g) :
    Growth (Block.branch i e z o) g := by
  intro n s hn hs
  cases hw : s i with
  | nil => simpa only [Block.branch,Proc.branch_result,hw,Proc.choose] using pe n s hn hs
  | cons b xs =>
    cases b
    · simpa only [Block.branch,Proc.branch_result,hw,Proc.choose] using pz n s hn hs
    · simpa only [Block.branch,Proc.branch_result,hw,Proc.choose] using po n s hn hs

end Ssc.WordCode.Resources


