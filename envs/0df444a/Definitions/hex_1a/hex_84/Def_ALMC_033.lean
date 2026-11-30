-- Prove2me | Definitions.hex_1a.hex_84.Def_ALMC_033
-- name    : ALMC_033
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:47:38.809847+00:00
-- url     : https://prove2.me/theorems/1a843f5e-4c23-5231-81b6-5a5ded61abe3
-- title:
--   Almost-linear modular composition library, part 033
-- statement:
--   Part `ALMC_033` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.PF.PolyAL1Final`, `Solutions.PF.PolyALIface1` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_031`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_1b.hex_e5.Def_ALMC_031

section
set_option autoImplicit false
open Turing.MultiTapeTM
open AlmostLinear
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
section
variable {γ : Type} {encIn : γ ↪ List Bool}
abbrev EU4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
theorem al1PR_pt' {N h : γ → ℕ} {es : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => al1PR (N x) (es x) (h x)) encIn (encList encUnary) := by
  unfold al1PR
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp (length_pt' hes)) ?_
  have hes' : ComputableTidilyInPolyTime (fun p : γ × ℕ => es p.1) (encPair encIn encUnary) (encList encUnary) :=
    hes.comp (ComputableTidilyInPolyTime.fst _ _)
  have hgd : ComputableTidilyInPolyTime (fun p : γ × ℕ => (es p.1).getD p.2 0) (encPair encIn encUnary) encUnary :=
    listGetD_pt' 0 hes' (ComputableTidilyInPolyTime.snd _ _)
  have hs : ComputableTidilyInPolyTime (fun p : γ × ℕ => ((es p.1).take p.2).sum) (encPair encIn encUnary) encUnary :=
    listSum_pt' (ComputableTidilyInPolyTime.listTakeWithInput hes' (ComputableTidilyInPolyTime.snd _ _))
  have hh' : ComputableTidilyInPolyTime (fun p : γ × ℕ => h p.1) (encPair encIn encUnary) encUnary :=
    hh.comp (ComputableTidilyInPolyTime.fst _ _)
  have hN' : ComputableTidilyInPolyTime (fun p : γ × ℕ => N p.1) (encPair encIn encUnary) encUnary :=
    hN.comp (ComputableTidilyInPolyTime.fst _ _)
  have ar : ComputableTidilyInPolyTime (fun t : ℕ × ℕ × ℕ × ℕ =>
      cpowN 2 (t.1 - (t.1 - (t.2.1 - t.2.2.1))) (t.2.2.2 + 1)) EU4 encUnary := by fun_prop
  have h := ar.comp (hgd.prod (hh'.prod (hs.prod hN')))
  exact h
theorem al1AI_pt' {h : γ → ℕ} {es : γ → List ℕ}
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => al1AI (es x) (h x)) encIn encUnary := by
  unfold al1AI
  refine ComputableTidilyInPolyTime.countPWithInput (ComputableTidilyInPolyTime.range.comp (length_pt' hes)) ?_
  have hes' : ComputableTidilyInPolyTime (fun p : γ × ℕ => es p.1) (encPair encIn encUnary) (encList encUnary) :=
    hes.comp (ComputableTidilyInPolyTime.fst _ _)
  have hs : ComputableTidilyInPolyTime (fun p : γ × ℕ => ((es p.1).take (p.2 + 1)).sum)
      (encPair encIn encUnary) encUnary :=
    listSum_pt' (ComputableTidilyInPolyTime.listTakeWithInput hes' (by fun_prop))
  exact ComputableTidilyInPolyTime.unary_le' hs (hh.comp (ComputableTidilyInPolyTime.fst _ _))
theorem al1MB_pt' {j : γ → ℕ} {ds : γ → List ℕ}
    (hj : ComputableTidilyInPolyTime j encIn encUnary) (hds : ComputableTidilyInPolyTime ds encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => al1MB (j x) (ds x)) encIn (encList encUnary) := by
  unfold al1MB
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp (length_pt' hds)) ?_
  have hds' : ComputableTidilyInPolyTime (fun p : γ × ℕ => ds p.1) (encPair encIn encUnary) (encList encUnary) :=
    hds.comp (ComputableTidilyInPolyTime.fst _ _)
  have hgd : ComputableTidilyInPolyTime (fun p : γ × ℕ => (ds p.1).getD p.2 0) (encPair encIn encUnary) encUnary :=
    listGetD_pt' 0 hds' (ComputableTidilyInPolyTime.snd _ _)
  have hi : ComputableTidilyInPolyTime (fun p : γ × ℕ => if p.2 = j p.1 then 3 else 2) (encPair encIn encUnary)
      encUnary :=
    ComputableTidilyInPolyTime.ite_decide
      (decEq_pt (ComputableTidilyInPolyTime.snd _ _) (hj.comp (ComputableTidilyInPolyTime.fst _ _)))
      (ComputableTidilyInPolyTime.const _) (ComputableTidilyInPolyTime.const _)
  have ar : ComputableTidilyInPolyTime (fun t : ℕ × ℕ => t.1 * t.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have h := ar.comp (hi.prod hgd)
  exact h
theorem al1R_pt' {N h : γ → ℕ} {es : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => al1R (N x) (es x) (h x)) encIn (encList encUnary) := by
  unfold al1R
  have hS := listSum_pt' hes
  have hc : ComputableTidilyInPolyTime (fun x => cpowN 2 ((es x).sum - h x) (N x + 1)) encIn encUnary := by
    fun_prop
  exact al1MB_pt' (al1AI_pt' hes hh) (ComputableTidilyInPolyTime.listAppend' (al1PR_pt' hN hes hh) (sing' hc))
theorem al1W_pt' {N : γ → ℕ} {es : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => al1W (N x) (es x)) encIn encUnary := by
  unfold al1W
  have hS := listSum_pt' hes
  have hl := length_pt' hes
  fun_prop
theorem al1N_pt' {N : γ → ℕ} {es : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => al1N (N x) (es x)) encIn encUnary := by
  unfold al1N
  have hS := listSum_pt' hes
  fun_prop
theorem al1DS_pt' {as bs : γ → List ℕ} (has : ComputableTidilyInPolyTime as encIn (encList encUnary))
    (hbs : ComputableTidilyInPolyTime bs encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => al1DS (as x) (bs x)) encIn (encList encUnary) := by
  unfold al1DS
  have hsub : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 - p.2) (encPair encUnary encUnary) encUnary := by
    fun_prop
  have h := (ComputableTidilyInPolyTime.map hsub).comp
    ((ComputableTidilyInPolyTime.zip encUnary encUnary).comp (has.prod hbs))
  exact h
theorem al1Max_pt' {R : γ → List ℕ} (hR : ComputableTidilyInPolyTime R encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => al1Max (R x)) encIn (encList encUnary) := by
  unfold al1Max
  have hsub : ComputableTidilyInPolyTime (fun d : ℕ => d - 1) encUnary encUnary := by fun_prop
  have h := (ComputableTidilyInPolyTime.map hsub).comp hR
  exact h
theorem al1DL_pt' {xs : γ → List ℕ} (hxs : ComputableTidilyInPolyTime xs encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => al1DL (xs x)) encIn (encList encUnary) := by
  unfold al1DL
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp (length_pt' hxs)) ?_
  have hxs' : ComputableTidilyInPolyTime (fun p : γ × ℕ => xs p.1) (encPair encIn encUnary) (encList encUnary) :=
    hxs.comp (ComputableTidilyInPolyTime.fst _ _)
  have hgd : ComputableTidilyInPolyTime (fun p : γ × ℕ => (xs p.1).getD p.2 0) (encPair encIn encUnary) encUnary :=
    listGetD_pt' 0 hxs' (ComputableTidilyInPolyTime.snd _ _)
  have hl := length_pt' hxs'
  have h2 : ComputableTidilyInPolyTime (fun p : γ × ℕ => 2 * (xs p.1).getD p.2 0) (encPair encIn encUnary)
      encUnary := by
    have ar : ComputableTidilyInPolyTime (fun t : ℕ => 2 * t) encUnary encUnary := by fun_prop
    exact ar.comp hgd
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt (by fun_prop) hl) h2 hgd
theorem al1CI_pt' {N h e : γ → ℕ} {es : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) (hh : ComputableTidilyInPolyTime h encIn encUnary)
    (he : ComputableTidilyInPolyTime e encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => al1CI (N x) (es x) (h x) (e x)) encIn (encList encUnary) := by
  unfold al1CI
  have hc : ComputableTidilyInPolyTime (fun x => e x / cpowN 2 (h x) (N x + 1)) encIn encUnary := by fun_prop
  exact ComputableTidilyInPolyTime.listAppend' (digitsF_pt' (al1PR_pt' hN hes hh) he) (sing' hc)
variable {N h k : γ → ℕ} {es : γ → List ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary)
    (hes : ComputableTidilyInPolyTime es encIn (encList encUnary)) (hh : ComputableTidilyInPolyTime h encIn encUnary)
    (hk : ComputableTidilyInPolyTime k encIn encUnary)
include hN hes hh hk
theorem al1F_pt' : ComputableTidilyInPolyTime (fun x => al1F (N x) (es x) (h x) (k x)) encIn encUnary := by
  unfold al1F
  have hW := al1W_pt' hN hes
  have hR := al1R_pt' hN hes hh
  exact encC_pt' (by fun_prop) hR (al1DS_pt' (al1Max_pt' hR) (digitsF_pt' hR hk))
theorem al1GC_pt' : ComputableTidilyInPolyTime (fun x => al1GC (N x) (es x) (h x) (k x)) encIn encUnary := by
  unfold al1GC
  have hW := al1W_pt' hN hes
  exact encC_pt' (by fun_prop) (al1R_pt' hN hes hh) (al1CI_pt' hN hes hh hk)
theorem al1GO_pt' : ComputableTidilyInPolyTime (fun x => al1GO (N x) (es x) (h x) (k x)) encIn encUnary := by
  unfold al1GO
  have hW := al1W_pt' hN hes
  exact encC_pt' (by fun_prop) (al1R_pt' hN hes hh) (al1DL_pt' (al1CI_pt' hN hes (by fun_prop) hk))
theorem al1S_pt' : ComputableTidilyInPolyTime (fun x => al1S (N x) (es x) (h x) (k x)) encIn encUnary := by
  unfold al1S
  have hW := al1W_pt' hN hes
  have hR := al1R_pt' hN hes hh
  exact encC_pt' (by fun_prop) hR (al1DS_pt' (al1Max_pt' hR) (al1CI_pt' hN hes hh hk))
end
abbrev encXBn : XB × ℕ ↪ List Bool := encPair encXB encUnary
abbrev encXBnn : (XB × ℕ) × ℕ ↪ List Bool := encPair encXBn encUnary
theorem al1Act_pt : ComputableTidilyInPolyTime (fun p : XB × ℕ => al1Act p.1 p.2) encXBn encProg := by
  have hN : ComputableTidilyInPolyTime (fun p : XB × ℕ => p.1.1) encXBn encUnary := by fun_prop
  have hL : ComputableTidilyInPolyTime (fun p : XB × ℕ => p.1.2.1) encXBn encUnary := by fun_prop
  have hes : ComputableTidilyInPolyTime (fun p : XB × ℕ => p.1.2.2.1) encXBn (encList encUnary) := by fun_prop
  have hh : ComputableTidilyInPolyTime (fun p : XB × ℕ => p.1.2.2.2) encXBn encUnary := by fun_prop
  have hq : ComputableTidilyInPolyTime (fun p : XB × ℕ => p.2) encXBn encUnary := ComputableTidilyInPolyTime.snd _ _
  have hN2 : ComputableTidilyInPolyTime (fun r : (XB × ℕ) × ℕ => r.1.1.1) encXBnn encUnary := by fun_prop
  have hes2 : ComputableTidilyInPolyTime (fun r : (XB × ℕ) × ℕ => r.1.1.2.2.1) encXBnn (encList encUnary) := by
    fun_prop
  have hh2 : ComputableTidilyInPolyTime (fun r : (XB × ℕ) × ℕ => r.1.1.2.2.2) encXBnn encUnary := by fun_prop
  have hk2 : ComputableTidilyInPolyTime (fun r : (XB × ℕ) × ℕ => r.2) encXBnn encUnary :=
    ComputableTidilyInPolyTime.snd _ _
  have hW := al1W_pt' hN hes
  have hn := al1N_pt' hN hes
  have hcf : ComputableTidilyInPolyTime (fun p : XB × ℕ => al1CF p.1) encXBn encUnary := by
    unfold al1CF; fun_prop
  have hn2 := al1N_pt' hN2 hes2
  have hsd : PtF (fun (p : XB × ℕ) k => al1N p.1.1 p.1.2.2.1 + k) encXBn := by
    show ComputableTidilyInPolyTime (fun r : (XB × ℕ) × ℕ => al1N r.1.1.1 r.1.1.2.2.1 + r.2) encXBnn encUnary
    fun_prop
  exact mMomentActionCircuit_pt' hcf hW hn hL hq hW hsd (al1F_pt' hN2 hes2 hh2 hk2) (al1GC_pt' hN2 hes2 hh2 hk2)
    (al1S_pt' hN2 hes2 hh2 hk2)
theorem al1Mix_pt : ComputableTidilyInPolyTime al1Mix encXB encProg := by
  have hN : ComputableTidilyInPolyTime (fun p : XB => p.1) encXB encUnary := by fun_prop
  have hL : ComputableTidilyInPolyTime (fun p : XB => p.2.1) encXB encUnary := by fun_prop
  have hes : ComputableTidilyInPolyTime (fun p : XB => p.2.2.1) encXB (encList encUnary) := by fun_prop
  have hN2 : ComputableTidilyInPolyTime (fun r : XB × ℕ => r.1.1) encXBn encUnary := by fun_prop
  have hes2 : ComputableTidilyInPolyTime (fun r : XB × ℕ => r.1.2.2.1) encXBn (encList encUnary) := by fun_prop
  have hh2 : ComputableTidilyInPolyTime (fun r : XB × ℕ => r.1.2.2.2) encXBn encUnary := by fun_prop
  have hk2 : ComputableTidilyInPolyTime (fun r : XB × ℕ => r.2) encXBn encUnary := ComputableTidilyInPolyTime.snd _ _
  have hW := al1W_pt' hN hes
  have hn := al1N_pt' hN hes
  have hcf : ComputableTidilyInPolyTime al1CF encXB encUnary := by
    unfold al1CF; fun_prop
  have hn2 := al1N_pt' hN2 hes2
  have hsd : PtF (fun (p : XB) k => al1N p.1 p.2.2.1 + k) encXB := by
    show ComputableTidilyInPolyTime (fun r : XB × ℕ => al1N r.1.1 r.1.2.2.1 + r.2) encXBn encUnary
    fun_prop
  exact mMomentActionCircuit_pt' hcf hW hn hL hL hW hsd (al1F_pt' hN2 hes2 hh2 hk2) (al1GO_pt' hN2 hes2 hh2 hk2)
    (al1S_pt' hN2 hes2 hh2 hk2)
theorem al1BT_pt : ComputableTidilyInPolyTime al1BT encXB encProg := by
  have hN : ComputableTidilyInPolyTime (fun p : XB => p.1) encXB encUnary := by fun_prop
  have hL : ComputableTidilyInPolyTime (fun p : XB => p.2.1) encXB encUnary := by fun_prop
  have hes : ComputableTidilyInPolyTime (fun p : XB => p.2.2.1) encXB (encList encUnary) := by fun_prop
  have hW := al1W_pt' hN hes
  have hn := al1N_pt' hN hes
  have hcf : ComputableTidilyInPolyTime al1CF encXB encUnary := by
    unfold al1CF; fun_prop
  have hsm : PtF (fun (_ : XB) i => i) encXB := ComputableTidilyInPolyTime.snd _ _
  exact mCoordinateSolveCircuit_pt' hcf hn hsm al1Act_pt hL al1Mix_pt
theorem mBasisCoordinateCircuit_pt :
    ComputableTidilyInPolyTime
      (fun x : ℕ × ℕ × List ℕ × ℕ =>
        if (esOK x.1 x.2.2.1 && decide (x.2.2.2 < x.2.2.1.sum)) then
          mBasisCoordinateCircuit x.2.1 x.2.2.1 x.2.2.2 else [])
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))) encProg := by
  have e : (fun x : ℕ × ℕ × List ℕ × ℕ =>
        if (esOK x.1 x.2.2.1 && decide (x.2.2.2 < x.2.2.1.sum)) then
          mBasisCoordinateCircuit x.2.1 x.2.2.1 x.2.2.2 else []) = fun x =>
        if (esOK x.1 x.2.2.1 && decide (x.2.2.2 < x.2.2.1.sum)) then al1BT x else [] := by
    funext x
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact al1BT_eq hc.1 hc.2
    · rfl
  rw [e]
  have hN : ComputableTidilyInPolyTime (fun p : XB => p.1) encXB encUnary := by fun_prop
  have hes : ComputableTidilyInPolyTime (fun p : XB => p.2.2.1) encXB (encList encUnary) := by fun_prop
  have hh : ComputableTidilyInPolyTime (fun p : XB => p.2.2.2) encXB encUnary := by fun_prop
  have hG : ComputableTidilyInPolyTime (fun x : XB => esOK x.1 x.2.2.1 && decide (x.2.2.2 < x.2.2.1.sum))
      encXB encBool :=
    ComputableTidilyInPolyTime.bool_and' (esOK_pt' hN hes)
      (ComputableTidilyInPolyTime.unary_lt' hh (listSum_pt' hes))
  exact ComputableTidilyInPolyTime.cond hG al1BT_pt (ComputableTidilyInPolyTime.const _)
end AlmostLinearModComp.Composition.PF
end
section

end


