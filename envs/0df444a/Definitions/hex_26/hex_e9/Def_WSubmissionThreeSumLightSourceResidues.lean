-- Prove2me | Definitions.hex_26.hex_e9.Def_WSubmissionThreeSumLightSourceResidues
-- name    : WSubmissionThreeSumLightSourceResidues
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:01:15.022586+00:00
-- url     : https://prove2.me/theorems/26e934fd-96cb-545b-bcbd-14b486ecc9dd
-- title:
--   W module Submission.ThreeSum.LightSourceResidues
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_67.hex_a4.Def_WSubmissionThreeSumLightResidues
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Original-input residue keys with a carry offset

The source histogram uses `(x % p + shift) % m`, with two independently
chosen moduli. This procedure computes both remainders from each original
signed input and retains every incidence, including duplicate values.
-/

namespace ThreeSum.LightSourceResidues

open Light

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def key (p m : ℕ) (shift x : ℤ) : ℕ := ((x % (p : ℤ) + shift) % (m : ℤ)).toNat

theorem key_cast {p m : ℕ} (hm : 0 < m) (shift x : ℤ) :
    (key p m shift x : ℤ) = (x % (p : ℤ) + shift) % (m : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

theorem key_lt {p m : ℕ} (hm : 0 < m) (shift x : ℤ) : key p m shift x < m := by
  have h := Int.emod_lt_of_pos (x % (p : ℤ) + shift)
    (by exact_mod_cast hm : (0 : ℤ) < m)
  rw [← key_cast hm] at h
  exact_mod_cast h

/-- Arguments: source, destination, count, first modulus, second modulus,
scratch, and signed carry offset. The two remainder calls share scratch. -/
def body (pEmod : ℕ) : Stmt :=
  .for 7 (v 2) (
    .call pEmod [M (v 0 +' v 7),v 3,v 5] 8 ;;
    .call pEmod [v 8 +' v 6,v 4,v 5] 9 ;;
    .store (v 1 +' v 7) (v 9))

def time (n p U D : ℕ) : ℕ :=
  n * (LightResidues.residueBudget U + LightResidues.residueBudget (p+D) + 100) + 6

def word (p m U D : ℕ) : ℕ := 4*U+8*p+4*D+4*m+32

def space (work p U D : ℕ) : ℕ :=
  work + max (Nat.log 2 (U+1)+2) (Nat.log 2 (p+D+1)+2)

def Inv (μ : ℕ → ℤ) (src dst n p m work : ℕ) (shift : ℤ) (i : ℕ)
    (σ : State) : Prop :=
  ∃ (r0 r1 : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [src,dst,n,p,m,work,shift,i,r0,r1],ν⟩ ∧
    (∀ j < i, ν (dst+j) = (key p m shift (μ (src+j)) : ℤ)) ∧
    KeptBut μ ν work dst n

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ends {pEmod : ℕ} (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {src dst n p m work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : 0 < p) (hm : 0 < m)
    (hsrc : src+n ≤ work) (hdst : dst+n ≤ work)
    (hspace : space work p U D ≤ lim.space) (hsep : Apart src n dst n)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Ends lim P d (body pEmod) ⟨frame [src,dst,n,p,m,work,shift],μ⟩
      (time n p U D) (fun σ =>
        (∀ i < n, σ.mem (dst+i) = (key p m shift (μ (src+i)) : ℤ)) ∧
        KeptBut μ σ.mem work dst n) := by
  have hspace0 : work+(Nat.log 2 (U+1)+2) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_left _ _) work).trans hspace
  have hspace1 : work+(Nat.log 2 (p+D+1)+2) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_right _ _) work).trans hspace
  have hword0 : (4*U+4*p+16 : ℤ) ≤ lim.word := by
    have hb : 4*U+4*p+16 ≤ word p m U D := by unfold word; omega
    exact (by exact_mod_cast hb : (4*U+4*p+16 : ℤ) ≤ (word p m U D : ℤ)).trans hword
  have hword1 : (4*(p+D)+4*m+16 : ℤ) ≤ lim.word := by
    have hb : 4*(p+D)+4*m+16 ≤ word p m U D := by unfold word; omega
    exact (by exact_mod_cast hb : (4*(p+D)+4*m+16 : ℤ) ≤ (word p m U D : ℤ)).trans hword
  have hpre0 : Emod.Pre lim p U work := ⟨hp,hw,hword0,hspace0⟩
  have hpre1 : Emod.Pre lim m (p+D) work := ⟨hm,hw,hword1,hspace1⟩
  have hshift' := abs_le.mp hshift
  unfold body time
  refine Ends.for (Inv μ src dst n p m work shift) n
    (LightResidues.residueBudget U + LightResidues.residueBudget (p+D) + 92)
    ?start ?round ?done ?bound
  case start =>
    refine ⟨0,0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 2).symm)
    · intro j hj
      omega
  case round =>
    rintro i _ hi _ ⟨r0,r1,ν,rfl,written,kept⟩
    have hread : ν (src+i) = μ (src+i) := kept _ ⟨by omega,by omega⟩
    have hx := hvalues i hi
    have hx' := abs_le.mp hx
    have hmod0 : 0 ≤ μ (src+i) % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have hmodp : μ (src+i) % (p : ℤ) < (p : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    have hsum : |μ (src+i) % (p : ℤ) + shift| ≤ ((p+D : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      exact abs_le.mpr ⟨by omega,by omega⟩
    have hsum' := abs_le.mp hsum
    have htime0 := LightResidues.emodTime_le (p := p) hx
    have htime1 := LightResidues.emodTime_le (p := m) hsum
    unfold emodTime LightResidues.residueBudget at htime0 htime1
    have hlog0 : Nat.log 2 (1+U) = Nat.log 2 (U+1) := by rw [Nat.add_comm]
    have hlog1 : Nat.log 2 (1+(p+D)) = Nat.log 2 (p+D+1) := by rw [Nat.add_comm]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (emod_meets (x := μ (src+i)) hem hpre0 hx _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (emod_meets (x := μ (src+i)) hem hpre0 hx) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [hread,LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hread,LightResidues.residueBudget] <;> omega)
      on_goal -1 => (rintro q0 ν₁ ⟨hresult0,hkeep0⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    subst q0
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (emod_meets (x := μ (src+i) % (p : ℤ) + shift) hem hpre1 hsum _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (emod_meets (x := μ (src+i) % (p : ℤ) + shift) hem hpre1 hsum) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightResidues.residueBudget] <;> omega)
      on_goal -1 => (rintro q1 ν₂ ⟨hresult1,hkeep1⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    rw [← key_cast hm] at hresult1
    subst q1
    have hlt := key_lt (p := p) hm shift (μ (src+i))
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.storeToThen (dst+i) (key p m shift (μ (src+i)) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightResidues.residueBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, LightResidues.residueBudget] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,μ (src+i) % (p : ℤ),(key p m shift (μ (src+i)) : ℤ),
      Function.update ν₂ (dst+i) (key p m shift (μ (src+i)) : ℕ),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]
        exact (hkeep1 _ (by omega)).trans ((hkeep0 _ (by omega)).trans (written j hj))
      · simp
    · intro a ⟨ha,hout⟩
      rw [Function.update_of_ne (by omega)]
      exact (hkeep1 a ha).trans ((hkeep0 a ha).trans (kept a ⟨ha,hout⟩))
  case done =>
    rintro _ _ ⟨r0,r1,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r0,r1,ν,rfl,_,_⟩
    simp

theorem meets {pMain pEmod : ℕ}
    (hmain : P[pMain]? = some (body pEmod)) (hem : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {src dst n p m work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ work) (hdst : dst+n ≤ work)
    (hspace : space work p U D ≤ lim.space) (hsep : Apart src n dst n)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim P pMain d [src,dst,n,p,m,work,shift] μ (time n p U D) (fun _ ν =>
      (∀ i < n, ν (dst+i) = (key p m shift (μ (src+i)) : ℤ)) ∧
      KeptBut μ ν work dst n) := by
  exact Meets.of_body hmain (ends hem hw hd hp hm hsrc hdst hspace hsep hshift hword hvalues)

def program : Program := [body 1,emodBody]

theorem program_meets
    {μ : ℕ → ℤ} {src dst n p m work U D : ℕ} {shift : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : 0 < p) (hm : 0 < m) (hsrc : src+n ≤ work) (hdst : dst+n ≤ work)
    (hspace : space work p U D ≤ lim.space) (hsep : Apart src n dst n)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word p m U D : ℤ) ≤ lim.word)
    (hvalues : ∀ i < n, |μ (src+i)| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,dst,n,p,m,work,shift] μ (time n p U D) (fun _ ν =>
      (∀ i < n, ν (dst+i) = (key p m shift (μ (src+i)) : ℤ)) ∧
      KeptBut μ ν work dst n) := by
  exact meets rfl rfl hw hd hp hm hsrc hdst hspace hsep hshift hword hvalues

theorem time_bound (n p U D : ℕ) :
    time n p U D ≤
      254*n*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+6 := by
  unfold time LightResidues.residueBudget
  nlinarith

end ThreeSum.LightSourceResidues
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


