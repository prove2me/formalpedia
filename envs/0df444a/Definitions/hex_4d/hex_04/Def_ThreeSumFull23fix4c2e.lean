-- Prove2me | Definitions.hex_4d.hex_04.Def_ThreeSumFull23fix4c2e
-- name    : ThreeSumFull23fix4c2e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:11:42.072633+00:00
-- url     : https://prove2.me/theorems/4d042009-767a-5c6b-8668-0d05fa2a8417
-- title:
--   ThreeSumFull23fix4c2e
-- statement:
--   ThreeSumFull23fix4c2e is the fifth finer-recut piece of burned ThreeSumFull23fix4c2 in the three-sum development, importing only the published server module Definitions.Def_ThreeSumFull23fix4c2d (sole L1 SERVER; PUBLISHED run505 3rd poll, job 9a5331cd, tid b12dbbde-b52b-5ffd-a094-581b5b5ee074, server sha d9f7f0de). Formalization Note: Definitions-chunk submission; sole predecessor import Def_ThreeSumFull23fix4c2d SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent; NO maxHeartbeats line, removal-first per keeper); gate505 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4c2e (8.6s) WALL 11.33s <=120s pinned v4.33.1 shared-cache threesum sandbox (sandbox file byte-identical to staged handoff, sha asserted; sandbox-clear bounded protocol <=90s, other-module 31fix3d lean cleared in 10s before build), FULL64 recomputed fresh == keeper metadata ThreeSumFull23fix4c2e.metadata.json. NEVER post burned c2 66e2121a bytes (monolith dir three-sum-23fix4c2-successor/solution.lean). Gate order ...23fix4c2c->23fix4c2d->23fix4c2e->..., one step per run.

import Definitions.hex_b1.hex_2d.Def_ThreeSumFull23fix4c2d
import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField


set_option autoImplicit false

section

namespace ThreeSum.LightExtensionQuotientPredicate
open Light
variable {lim : Limits} {P : Program} {depth : ℕ}

theorem Procs.meets {main ctx u v : ℕ} (S : Procs P main) (C : Layout)
    (μ : ℕ → ℤ) (x y f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+4< lim.depth) (hp : 1< C.p)
    (H : Seg μ ctx (header C)) (hctx : ctx+10≤ C.h)
    (hpowers : C.powers+(2*C.dim+1)≤ C.h)
    (hpowRead : ∀ e≤2*C.dim, μ (C.powers+e)=((C.p^e : ℕ) : ℤ))
    (ha : C.a+C.dim≤ C.h) (hb : C.b+C.dim≤ C.h)
    (hf : C.modulus+(C.dim+1)≤ C.h)
    (hh : C.h+C.dim≤ C.remainder) (hr : C.remainder+2*C.dim≤ C.productWork)
    (hprod : C.productWork+2*C.dim≤ C.sumWork)
    (hspace : C.sumWork+2*C.dim≤ lim.space)
    (hxRead : ∀ i < C.dim, μ (C.a+i)=(x i : ℤ))
    (hyRead : ∀ i < C.dim, μ (C.b+i)=(y i : ℤ))
    (hfRead : ∀ i < C.dim+1, μ (C.modulus+i)=(f i : ℤ))
    (hxBound : ∀ i < C.dim, x i< C.p) (hyBound : ∀ i < C.dim, y i< C.p)
    (hfBound : ∀ i < C.dim+1, f i< C.p)
    (hword : (word C.dim C.p u v : ℤ)≤ lim.word) :
    Meets lim P main depth [u,v,ctx] μ (time C.dim C.p u v)
      (fun z ν => z=result C x y f u v ∧ Kept μ ν C.h) := by
  have h0 := H 0 (by simp [header])
  have h1 := H 1 (by simp [header])
  have h2 := H 2 (by simp [header])
  have h3 := H 3 (by simp [header])
  have h4 := H 4 (by simp [header])
  have h5 := H 5 (by simp [header])
  have h6 := H 6 (by simp [header])
  have h7 := H 7 (by simp [header])
  have h8 := H 8 (by simp [header])
  have h9 := H 9 (by simp [header])
  simp only [header,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hwH : (LightCoefficientDecode.word C.dim C.p u 0 1 : ℤ)≤ lim.word := by unfold word at hword; omega
  have hwR : (LightCoefficientDecode.word (2*C.dim) C.p v 0 1 : ℤ)≤ lim.word := by unfold word at hword; omega
  have hwCore : (LightPolynomialQuotientCheck.word C.dim C.p : ℤ)≤ lim.word := by unfold word at hword; omega
  have hu : (u : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwH; omega
  have hv : (v : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwR; omega
  have h2d : (2*(C.dim : ℤ))≤ lim.word := by unfold LightCoefficientDecode.word at hwR; omega
  have hpWord : (C.p : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwR; omega
  have hdWord : (C.dim : ℤ)≤ lim.word := by unfold LightCoefficientDecode.word at hwH; omega
  have htwo : (2 : ℤ)≤ lim.word := by unfold word at hword; omega
  have headerAddress (i : ℕ) : ((ctx : ℤ)+(i : ℤ)).toNat=ctx+i := by omega
  have ha0 : ((ctx : ℤ)+0).toNat=ctx+0 := by omega
  have ha1 : ((ctx : ℤ)+1).toNat=ctx+1 := by omega
  have ha2 : ((ctx : ℤ)+2).toNat=ctx+2 := by omega
  have ha3 : ((ctx : ℤ)+3).toNat=ctx+3 := by omega
  have ha4 : ((ctx : ℤ)+4).toNat=ctx+4 := by omega
  have ha5 : ((ctx : ℤ)+5).toNat=ctx+5 := by omega
  have ha6 : ((ctx : ℤ)+6).toNat=ctx+6 := by omega
  have ha7 : ((ctx : ℤ)+7).toNat=ctx+7 := by omega
  have ha8 : ((ctx : ℤ)+8).toNat=ctx+8 := by omega
  have ha9 : ((ctx : ℤ)+9).toNat=ctx+9 := by omega
  apply Meets.of_body S.mainBody
  unfold body time
  have hstep1 := Procs.meets_call1 S C μ x y f hw hd hp H hctx hpowers hpowRead ha hb hf hh hr hprod hspace hxRead hyRead hfRead hxBound hyBound hfBound hword
  refine Ends.pieceThen hstep1 ?_ ?_
  · rintro σ' ⟨hd1, K1, hl0, hl1, hl2, hltail⟩
    have hlocσ' : σ'.loc = frame (setLocal [(u:ℤ),(v:ℤ),(ctx:ℤ)] 3 (σ'.loc 3)) := by
      funext i
      by_cases h0 : i = 0
      · subst h0; simp [frame_setLocal, frame, hl0]
      by_cases h1 : i = 1
      · subst h1; simp [frame_setLocal, frame, hl1]
      by_cases h2 : i = 2
      · subst h2; simp [frame_setLocal, frame, hl2]
      by_cases h3 : i = 3
      · subst h3; simp [frame_setLocal]
      · have hi4 : 4 ≤ i := by omega
        have hi3 : ¬ i = 3 := by omega
        rw [hltail i hi4, frame_setLocal, if_neg hi3]; simp only [frame]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
    have keepH : Kept μ σ'.mem C.h := K1
    have H₁ := header_kept H hctx keepH
    have hh0 := H₁ 0 (by simp [header])
    have hh1 := H₁ 1 (by simp [header])
    have hh2 := H₁ 2 (by simp [header])
    have hh7 := H₁ 7 (by simp [header])
    simp only [header,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero] at hh0 hh1 hh2 hh7
    have pow₁ (e : ℕ) (he : e≤2*C.dim) : σ'.mem (C.powers+e)=((C.p^e : ℕ) : ℤ) :=
      (keepH _ (by omega)).trans (hpowRead e he)
    have hσ'eq : σ' = ⟨frame (setLocal [(u:ℤ),(v:ℤ),(ctx:ℤ)] 3 (σ'.loc 3)), σ'.mem⟩ := by cases σ' with | mk loc mem => simp only [State.mk.injEq, and_true]; exact hlocσ'
    rw [hσ'eq]
    have hstep2 := Procs.meets_call2 S C μ x y f (μ₁ := σ'.mem) (hd₁ := hd1) (Kμ₁ := K1) (z₁ := σ'.loc 3) hw hd hp H hctx hpowers hpowRead ha hb hf hh hr hprod hspace hxRead hyRead hfRead hxBound hyBound hfBound hword
    refine Ends.pieceThen hstep2 ?_ ?_
    · rintro σ'' ⟨hd2r, K2, hl0', hl1', hl2', hltail2, hd2h⟩
      have hlocσ'' : σ''.loc = frame (setLocal [(u:ℤ),(v:ℤ),(ctx:ℤ)] 3 (σ''.loc 3)) := by
        funext i
        by_cases h0 : i = 0
        · subst h0; simp [frame, setLocal, hl0']
        by_cases h1 : i = 1
        · subst h1; simp [frame, setLocal, hl1']
        by_cases h2 : i = 2
        · subst h2; simp [frame, setLocal, hl2']
        by_cases h3 : i = 3
        · subst h3; simp [frame_setLocal]
        · have hi4 : 4 ≤ i := by omega
          have hi3 : ¬ i = 3 := by omega
          rw [hltail2 i hi4, frame_setLocal, if_neg hi3]; simp [frame, List.getElem?_eq_none_iff.mpr (show List.length ([(u:ℤ),(v:ℤ),(ctx:ℤ)] : List ℤ) ≤ i by simp; omega)]
      have hσ''eq : σ'' = ⟨frame (setLocal [(u:ℤ),(v:ℤ),(ctx:ℤ)] 3 (σ''.loc 3)), σ''.mem⟩ := by cases σ'' with | mk loc mem => simp only [State.mk.injEq, and_true]; exact hlocσ''
      rw [hσ''eq]
      have keepR : Kept σ'.mem σ''.mem C.h := K2
      have H₂ := header_kept H₁ hctx keepR
      have hhh0 := H₂ 0 (by simp [header])
      have hhh1 := H₂ 1 (by simp [header])
      have hhh3 := H₂ 3 (by simp [header])
      have hhh4 := H₂ 4 (by simp [header])
      have hhh5 := H₂ 5 (by simp [header])
      have hhh6 := H₂ 6 (by simp [header])
      have hhh7 := H₂ 7 (by simp [header])
      have hhh8 := H₂ 8 (by simp [header])
      have hhh9 := H₂ 9 (by simp [header])
      simp only [header,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero] at hhh0 hhh1 hhh3 hhh4 hhh5 hhh6 hhh7 hhh8 hhh9
      have x₂ (i : ℕ) (hi : i< C.dim) : σ''.mem (C.a+i)=(x i : ℤ) :=
        (keepR _ (by omega)).trans ((keepH _ (by omega)).trans (hxRead i hi))
      have y₂ (i : ℕ) (hi : i< C.dim) : σ''.mem (C.b+i)=(y i : ℤ) :=
        (keepR _ (by omega)).trans ((keepH _ (by omega)).trans (hyRead i hi))
      have f₂ (i : ℕ) (hi : i< C.dim+1) : σ''.mem (C.modulus+i)=(f i : ℤ) :=
        (keepR _ (by omega)).trans ((keepH _ (by omega)).trans (hfRead i hi))
      have Kμ₂ : Kept μ σ''.mem C.h := fun a ha => (keepR a ha).trans (keepH a ha)
      have hstep3 := Procs.meets_call3 S C μ x y f (μ₂ := σ''.mem) (hd₂h := hd2h) (hd₂r := hd2r) (Kμ₂ := Kμ₂) (x₂ := fun i hi => x₂ i hi) (y₂ := fun i hi => y₂ i hi) (f₂ := fun i hi => f₂ i hi) (z₂ := σ''.loc 3) hw hd hp H hctx hpowers hpowRead ha hb hf hh hr hprod hspace hxRead hyRead hfRead hxBound hyBound hfBound hword
      refine Ends.pieceLast hstep3 ?_ ?_
      · rintro σ''' ⟨hz, hkeep⟩
        refine ⟨hz, ?_⟩
        intro a ha
        change σ'''.mem a = μ a
        rw [hkeep _ (by omega), keepR _ ha, keepH _ ha]
      · omega
    · omega
  · omega

/-- Closed eleven-procedure implementation, including every arithmetic helper. -/
def program : Program :=
  [body 1 4, LightCoefficientDecode.body 2,LightRadixDigit.body 3,LightSmallDivide.body,
    LightPolynomialQuotientCheck.body 5 6 7,LightPolynomialProductArray.body 8,
    LightPrimeAddArray.body 10,LightPolynomialProductCheck.body 8,
    LightPolynomialCoefficient.reducedBody 9 2,LightPolynomialCoefficient.body,
    LightPrimeCoefficient.mulAddBody 3]

def procs : Procs program 0 where
  decode := 1
  digit := 2
  divide := 3
  core := 4
  mainBody := rfl
  decodeBody := rfl
  digitBody := rfl
  divideBody := rfl
  coreProcs := {
    product := 5, add := 6, check := 7, coefficient := 8, raw := 9,
    digit := 2, divide := 3, mulAdd := 10,
    mainBody := rfl,productBody := rfl,addBody := rfl,checkBody := rfl,
    coefficientBody := rfl,rawBody := rfl,digitBody := rfl,divideBody := rfl,mulAddBody := rfl }


end ThreeSum.LightExtensionQuotientPredicate
end


