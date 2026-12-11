-- Prove2me | Definitions.hex_a2.hex_00.Def_ThreeSumFull23fix4c2b
-- name    : ThreeSumFull23fix4c2b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:49:57.789594+00:00
-- url     : https://prove2.me/theorems/a20071c0-9047-5889-aabc-aa53e1cef0a7
-- title:
--   ThreeSumFull23fix4c2b
-- statement:
--   ThreeSumFull23fix4c2b is the second finer-recut piece of burned ThreeSumFull23fix4c2 in the three-sum development, importing only the published server module Definitions.Def_ThreeSumFull23fix4c2a (sole L1 SERVER; PUBLISHED run494, tid 7d0ba28b-9f8f-52ce-a946-70e4fe8b2f20, server sha 857ecb7d). Formalization Note: Definitions-chunk submission; sole predecessor import Def_ThreeSumFull23fix4c2a SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/axiom absent) except the sole sanctioned set_option maxHeartbeats 1800000 x1 RECORDED here (required: nohb deterministic whnf/isDefEq 200000 failure per keeper validation; with 1800000 leaf validates); gate497 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4c2b "Build completed successfully" pinned v4.33.1 shared-cache threesum sandbox (sandbox file byte-identical to staged handoff, sha asserted; scoped pgrep sandbox-clear after bounded wait), FULL64 recomputed fresh == keeper metadata; held runs 494-496 on sandbox contention (run496 concurrent-cache EXIT1 upstream Batteries), posted run497 FIRST priority. NEVER post burned c2 66e2121a bytes (monolith dir three-sum-23fix4c2-successor/solution.lean). Gate order ...23fix4c2a->23fix4c2b->23fix4c2c->23fix4c2d->23fix4c2e, one step per run.

import Definitions.hex_7d.hex_0b.Def_ThreeSumFull23fix4c2a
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
theorem Procs.meets_call1 {main ctx u v : ℕ} (S : Procs P main) (C : Layout)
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
    Ends lim P depth (.call S.decode [get 1,get 0,Light.v 0,get 2,k 0,k 1,get 6,get 1] 3) ⟨frame [u,v,ctx], μ⟩ (LightCoefficientDecode.time C.dim u + 100)
      (fun σ' => (∀ i < C.dim, σ'.mem (C.h+i)=(digits C.p u i : ℤ)) ∧ Kept μ σ'.mem C.h ∧ σ'.loc 0 = (u:ℤ) ∧ σ'.loc 1 = (v:ℤ) ∧ σ'.loc 2 = (ctx:ℤ) ∧ (∀ i, 4 ≤ i → σ'.loc i = 0)) := by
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
  refine Ends.callTo (LightCoefficientDecode.meets (d := depth+1) (W := C.dim) (p := C.p) (k := u) (powers := C.powers) (start := 0) (stride := 1) (dst := C.h) (n := C.dim) S.decodeBody S.digitBody S.divideBody hw (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) hwH (by intro i hi; omega) (fun e he => hpowRead e (by omega))) (fun r μ₁ hR => ⟨fun i hi => by simpa [digits] using hR.1 i hi, fun a ha => hR.2 a (Or.inl ha), by simp [frame_setLocal], by simp [frame_setLocal], by simp [frame_setLocal], by intro i hi; simp only [frame_setLocal]; simp only [frame, if_neg (show ¬(i = 3) from by omega)]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by simp only [List.length_cons, List.length_nil]; omega)]; rfl⟩) ?_ ?_ ?_
  · ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, get, headerAddress, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, h0, h1, h2, h6, LightCoefficientDecode.time, LightPolynomialQuotientCheck.time] <;> omega)
  · omega
  · (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, get, headerAddress, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, h0, h1, h2, h6, LightCoefficientDecode.time, LightPolynomialQuotientCheck.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [get, headerAddress, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, h0, h1, h2, h6, LightCoefficientDecode.time, LightPolynomialQuotientCheck.time] <;> first | omega | (ring_nf; omega)))


end ThreeSum.LightExtensionQuotientPredicate
end


