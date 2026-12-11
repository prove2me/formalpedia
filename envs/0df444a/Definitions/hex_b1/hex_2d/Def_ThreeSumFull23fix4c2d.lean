-- Prove2me | Definitions.hex_b1.hex_2d.Def_ThreeSumFull23fix4c2d
-- name    : ThreeSumFull23fix4c2d
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:06:56.84419+00:00
-- url     : https://prove2.me/theorems/b12dbbde-b52b-5ffd-a094-581b5b5ee074
-- title:
--   ThreeSumFull23fix4c2d
-- statement:
--   ThreeSumFull23fix4c2d is the fourth finer-recut piece of burned ThreeSumFull23fix4c2 in the three-sum development, importing only the published server module Definitions.Def_ThreeSumFull23fix4c2c (sole L1 SERVER; PUBLISHED run502 2nd poll, job a80aa999, tid 2d5e0855-c94d-5df2-a188-7c8ae7dea313, server sha 2b851b94). Formalization Note: Definitions-chunk submission; sole predecessor import Def_ThreeSumFull23fix4c2c SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/axiom absent) except the sole sanctioned set_option maxHeartbeats 1800000 x1 RECORDED here; gate502 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4c2d (78s) WALL 82.11s <=120s pinned v4.33.1 shared-cache threesum sandbox (sandbox file byte-identical to staged handoff, sha asserted; sandbox-clear bounded protocol <=90s, other-module 30fix3w lean cleared in 5s before build), FULL64 recomputed fresh == keeper metadata. NEVER post burned c2 66e2121a bytes (monolith dir three-sum-23fix4c2-successor/solution.lean). Gate order ...23fix4c2b->23fix4c2c->23fix4c2d->23fix4c2e, one step per run.

import Definitions.hex_2d.hex_5e.Def_ThreeSumFull23fix4c2c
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

set_option maxHeartbeats 1800000
theorem Procs.meets_call3 {main ctx u v : ℕ} (S : Procs P main) (C : Layout)
    (μ : ℕ → ℤ) (x y f : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤ lim.word) (hd : depth+4< lim.depth) (hp : 1< C.p)
    (μ₂ : ℕ → ℤ) (hd₂h : ∀ i < C.dim, μ₂ (C.h+i)=(digits C.p u i : ℤ)) (hd₂r : ∀ i < 2*C.dim, μ₂ (C.remainder+i)=(digits C.p v i : ℤ)) (Kμ₂ : Kept μ μ₂ C.h) (x₂ : ∀ i < C.dim, μ₂ (C.a+i)=(x i : ℤ)) (y₂ : ∀ i < C.dim, μ₂ (C.b+i)=(y i : ℤ)) (f₂ : ∀ i < C.dim+1, μ₂ (C.modulus+i)=(f i : ℤ)) (z₂ : ℤ)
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
    Ends lim P depth (.call S.core [get 3,get 4,get 6,get 5,get 7,get 1,get 0,get 8,get 9] 0) ⟨frame (setLocal [(u:ℤ),(v:ℤ),(ctx:ℤ)] 3 z₂), μ₂⟩ (LightPolynomialQuotientCheck.time C.dim C.p + 100)
      (fun σ' => σ'.loc 0 = result C x y f u v ∧ Kept μ₂ σ'.mem C.h) := by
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
  have digBound (code i : ℕ) : digits C.p code i< C.p := Nat.mod_lt _ (by omega)
  have h₂ : ∀ i < C.dim, μ₂ (C.h+i)=(digits C.p u i : ℤ) := hd₂h
  have r₂ : ∀ i < 2*C.dim, μ₂ (C.remainder+i)=(digits C.p v i : ℤ) := hd₂r
  have H₂₃ := header_kept H hctx Kμ₂
  have hhh0 := H₂₃ 0 (by simp [header])
  have hhh1 := H₂₃ 1 (by simp [header])
  have hhh2' := H₂₃ 2 (by simp [header])
  have hhh3 := H₂₃ 3 (by simp [header])
  have hhh4 := H₂₃ 4 (by simp [header])
  have hhh5 := H₂₃ 5 (by simp [header])
  have hhh6 := H₂₃ 6 (by simp [header])
  have hhh7 := H₂₃ 7 (by simp [header])
  have hhh8 := H₂₃ 8 (by simp [header])
  have hhh9 := H₂₃ 9 (by simp [header])
  simp only [header,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero] at hhh0 hhh1 hhh2' hhh3 hhh4 hhh5 hhh6 hhh7 hhh8 hhh9
  refine Ends.callTo (S.coreProcs.meets (depth := depth+1) μ₂ x y (digits C.p u) f (digits C.p v) hw (by omega) hp (by omega) (by omega) (by omega) (by omega) hr hprod hspace x₂ y₂ h₂ f₂ r₂ hxBound hyBound (fun i _ => digBound u i) hfBound (fun i _ => digBound v i) hwCore) (fun r ν hR => ⟨by simp only [frame_setLocal]; show r = result C x y f u v; exact hR.1, fun a ha => hR.2 a (by omega)⟩) ?_ ?_ ?_
  · (((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get, headerAddress, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, LightCoefficientDecode.time, LightPolynomialQuotientCheck.time, List.getD_eq_getElem?_getD, setLocal] <;> omega))
  · omega
  · (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, headerAddress, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, LightCoefficientDecode.time, LightPolynomialQuotientCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [get, headerAddress, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, LightCoefficientDecode.time, LightPolynomialQuotientCheck.time] <;> first | omega | (ring_nf; omega)))


end ThreeSum.LightExtensionQuotientPredicate
end


