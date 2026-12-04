-- Prove2me | Definitions.hex_4c.hex_0f.Def_collatzStrictBoundedRunsCycle
-- name    : collatzStrictBoundedRunsCycle
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T17:36:24.441565+00:00
-- url     : https://prove2.me/theorems/4c0f026a-9fa3-5974-aa22-67d8212d7360
-- title:
--   Row constants, clock-window signatures along one orbit, and word affine maps modulo powers of 5
-- statement:
--   Extends the definition bundles `collatzStrictBoundedRuns` (letters $A,B$, `bitClock` $b_A=11$, $b_B=16$, the guarded maps, native starts $x\equiv 9\pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$, `Successful`, the word clock $\mathrm{clock}(w)=\sum b_{a}$), `collatzStrictBoundedRunsTau`, `collatzStrictBoundedRunsEscape` and `collatzStrictBoundedRunsOrbit` (`OneOrbitCutStatesDistinct`).
--
--   * `ternaryClock` $t_A=7$, $t_B=10$ and `offset` $c_A=189$, $c_B=5103$, so that a guarded step is $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$.
--   * `IsClockCutoff h u`: $\mathrm{clock}(u)\ge h$ and every proper prefix of $u$ has clock $<h$. The bundle proves `exists_clockCutoff_prefix`: if $h\le\mathrm{clock}(w)$, some prefix of $w$ is a clock-$h$ cutoff (with the two lemmas it uses), because the definition below chooses such a prefix.
--   * `orbitCutState w x i` $=\mathrm{walk}(w_{<i},x)$.
--   * `clockWindowSignature k v`: when $k\le\mathrm{clock}(v)$, a prefix of $v$ that is a clock-$k$ cutoff (chosen; it is in fact unique); otherwise $[\,]$. `orbitClockWindowSignature w k i` is the signature of the suffix $w_{\ge i}$.
--   * `lowClockWindowCuts w x k H` $=\{i\le|w| : \mathrm{clock}(w_{\ge i})\ge k,\ \mathrm{walk}(w_{<i},x)\le H\}$ and `lowClockWindowSignatures w x k H` is its image under $i\mapsto$ `orbitClockWindowSignature w k i`.
--   * `r21Reduce t` is the reduction ring map $\mathbb{Z}/5^{t+1}\to\mathbb{Z}/5$; `r21Val5 k b` is $k$ when $b=0$ in $\mathbb{Z}/5^k$ and otherwise the 5-adic valuation of the canonical representative of $b$.
--   * `wordTernary w` $=\sum t_a$ and `wordNumerator` $N([\,])=0$, $N(a::w)=3^{\mathrm{wordTernary}(w)}c_a+2^{b_a}N(w)$.
--   * `r21InvTwo t` $=2^{-1}$ in $\mathbb{Z}/5^{t+1}$; `r21WordMultiplier t w` $=2^{-\mathrm{clock}(w)}3^{\mathrm{wordTernary}(w)}$, `r21WordIntercept t w` $=2^{-\mathrm{clock}(w)}N(w)$, and `r21WordAffine t w x` $=2^{-\mathrm{clock}(w)}(3^{\mathrm{wordTernary}(w)}x+N(w))$, the affine map of the word $w$ modulo $5^{t+1}$.
--   * `r21NativeReturns t w` is the subtype of $x\in\mathbb{Z}/5^{t+1}$ with $x\equiv 4\pmod 5$ and `r21WordAffine t w x` $=x$.
--
--   All names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR8b.lean, sha256 d27bca23f46d17c13e2196d2fbd7aaba157070f7c589289154a7c5ed37cc22a6 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions, plus the three lemmas the body of clockWindowSignature needs.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Definitions.hex_d6.hex_44.Def_collatzStrictBoundedRunsOrbit

noncomputable section

namespace StrictBoundedRuns

def ternaryClock : Letter → ℕ
  | .A => 7
  | .B => 10

def offset : Letter → ℕ
  | .A => 189
  | .B => 5103

def IsClockCutoff (h : ℕ) (w : List Letter) : Prop :=
  h ≤ wordClock w ∧
    ∀ u : List Letter, List.IsPrefix u w → u ≠ w → wordClock u < h

theorem isClockCutoff_zero_iff (w : List Letter) :
    IsClockCutoff 0 w ↔ w = [] := by
  constructor
  · intro hw
    by_contra hne
    have hlt := hw.2 [] List.nil_prefix (fun he => hne he.symm)
    change 0 < 0 at hlt
    omega
  · rintro rfl
    constructor
    · simp [wordClock]
    · intro u hp hne
      exact False.elim (hne (List.eq_nil_of_prefix_nil hp))

theorem isClockCutoff_cons_iff
    (h : ℕ) (a : Letter) (w : List Letter) :
    IsClockCutoff h (a :: w) ↔
      0 < h ∧ IsClockCutoff (h - bitClock a) w := by
  constructor
  · intro hw
    have hpos : 0 < h := by
      have hlt := hw.2 [] List.nil_prefix (by simp)
      simpa only [wordClock] using hlt
    refine ⟨hpos, ?_⟩
    constructor
    · have hle := hw.1
      change h ≤ bitClock a + wordClock w at hle
      omega
    · intro u hu hne
      have hp : List.IsPrefix (a :: u) (a :: w) :=
        List.cons_prefix_cons.mpr ⟨rfl, hu⟩
      have hlt := hw.2 (a :: u) hp (by
        intro he
        exact hne (List.cons.inj he).2)
      change bitClock a + wordClock u < h at hlt
      omega
  · rintro ⟨hpos, hw⟩
    constructor
    · have hle := hw.1
      change h ≤ bitClock a + wordClock w
      omega
    · intro u hu hne
      rcases List.prefix_cons_iff.mp hu with rfl | ⟨v, rfl, hv⟩
      · simpa only [wordClock] using hpos
      · have hvne : v ≠ w := by
          intro he
          apply hne
          rw [he]
        have hlt := hw.2 v hv hvne
        change bitClock a + wordClock v < h
        omega

theorem exists_clockCutoff_prefix
    {h : ℕ} {w : List Letter} (hw : h ≤ wordClock w) :
    ∃ u : List Letter, IsClockCutoff h u ∧ List.IsPrefix u w := by
  induction w generalizing h with
  | nil =>
      change h ≤ 0 at hw
      have hzero : h = 0 := by omega
      subst h
      exact ⟨[], (isClockCutoff_zero_iff []).2 rfl, List.prefix_rfl⟩
  | cons a w ih =>
      by_cases hzero : h = 0
      · subst h
        exact ⟨[], (isClockCutoff_zero_iff []).2 rfl, List.nil_prefix⟩
      · have htail : h - bitClock a ≤ wordClock w := by
          change h ≤ bitClock a + wordClock w at hw
          omega
        rcases ih (h := h - bitClock a) htail with ⟨u, hu, hup⟩
        refine ⟨a :: u, ?_, List.cons_prefix_cons.mpr ⟨rfl, hup⟩⟩
        exact (isClockCutoff_cons_iff h a u).2 ⟨by omega, hu⟩

/-- The state at the cut after the first `i` letters of `w`. -/
def orbitCutState (w : List Letter) (x i : ℕ) : ℕ :=
  walk (w.take i) x

/-- The first prefix of `v` whose binary clock reaches `k`.
It is used as the clock-window signature at a letter cut. -/
noncomputable def clockWindowSignature
    (k : ℕ) (v : List Letter) : List Letter :=
  if h : k ≤ wordClock v then
    Classical.choose
      (exists_clockCutoff_prefix (h := k) (w := v) h)
  else
    []

/-- The clock-`k` signature seen from cut `i` of `w`. -/
noncomputable def orbitClockWindowSignature
    (w : List Letter) (k i : ℕ) : List Letter :=
  clockWindowSignature k (w.drop i)

/-- The cuts whose remaining trajectory has clock at least `k`
and whose state is at most `H`. -/
def lowClockWindowCuts
    (w : List Letter) (x k H : ℕ) : Finset ℕ :=
  (Finset.range (w.length + 1)).filter fun i =>
    k ≤ wordClock (w.drop i) ∧ orbitCutState w x i ≤ H

/-- The distinct clock-`k` signatures occurring at the low cuts. -/
noncomputable def lowClockWindowSignatures
    (w : List Letter) (x k H : ℕ) : Finset (List Letter) :=
  (lowClockWindowCuts w x k H).image
    (orbitClockWindowSignature w k)

/-- Reduction from level 5^(t+1) to level 5. -/
def r21Reduce (t : ℕ) : ZMod (5 ^ (t + 1)) →+* ZMod 5 :=
  ZMod.castHom (show 5 ∣ 5 ^ (t + 1) from
    ⟨5 ^ t, by rw [pow_succ, mul_comm]⟩) (ZMod 5)

/-- The valuation of the canonical representative, with the zero class
given the saturated valuation k. This is the intrinsic truncated
5-adic valuation at level 5^k. -/
def r21Val5 (k : ℕ) (b : ZMod (5 ^ k)) : ℕ :=
  if b.val = 0 then k else padicValNat 5 b.val

/-- On the read-only base, wordClock already exists, while these two
chronological composition invariants do not. -/
def wordTernary : List Letter → ℕ
  | [] => 0
  | a :: w => ternaryClock a + wordTernary w

def wordNumerator : List Letter → ℕ
  | [] => 0
  | a :: w =>
      3 ^ wordTernary w * offset a + 2 ^ bitClock a * wordNumerator w

/-- Inverse of 2 in the prime-power residue ring. -/
def r21InvTwo (t : ℕ) : ZMod (5 ^ (t + 1)) := (2 : ZMod (5 ^ (t + 1)))⁻¹

def r21WordMultiplier (t : ℕ) (w : List Letter) : ZMod (5 ^ (t + 1)) :=
  r21InvTwo t ^ wordClock w * (3 : ZMod (5 ^ (t + 1))) ^ wordTernary w

def r21WordIntercept (t : ℕ) (w : List Letter) : ZMod (5 ^ (t + 1)) :=
  r21InvTwo t ^ wordClock w * (wordNumerator w : ZMod (5 ^ (t + 1)))

def r21WordAffine (t : ℕ) (w : List Letter) (x : ZMod (5 ^ (t + 1))) :
    ZMod (5 ^ (t + 1)) :=
  r21InvTwo t ^ wordClock w *
    ((3 : ZMod (5 ^ (t + 1))) ^ wordTernary w * x +
      (wordNumerator w : ZMod (5 ^ (t + 1))))

/-- The native closed residues for a word, at level 5^(t+1). -/
abbrev r21NativeReturns (t : ℕ) (w : List Letter) :=
  {x : ZMod (5 ^ (t + 1)) //
    r21Reduce t x = 4 ∧ r21WordAffine t w x = x}

end StrictBoundedRuns

end


