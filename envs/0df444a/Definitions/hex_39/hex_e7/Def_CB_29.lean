-- Prove2me | Definitions.hex_39.hex_e7.Def_CB_29
-- name    : CB_29
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:28:49.497616+00:00
-- url     : https://prove2.me/theorems/39e7edab-aac9-582f-8332-192b25c7e686
-- title:
--   Coordinating Boundaries library, part 29
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R1.Poly`, `Solutions.R1.Main` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_22`, `Definitions.Def_CB_28`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_2e.hex_e8.Def_CB_28

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1.R1
open Alg
abbrev encE : CfgEntry ↪ List Bool := encPair (encList encNat) encS
section
variable {γ : Type} {enc : γ ↪ List Bool}
local notation "T" => ComputableTidilyInPolyTime
theorem rangeB {n : γ → ℕ} (hn : T n enc encUnary) :
    T (fun x => List.range (n x)) enc (encList encNat) := by
  have h := ComputableTidilyInPolyTime.mapWithInput (f := fun (_ : γ) (k : ℕ) => k)
    (encA := encUnary) (ComputableTidilyInPolyTime.range.comp hn)
    (ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _))
  simpa using h
theorem lenU {α : Type} {encA : α ↪ List Bool} {l : γ → List α} (hl : T l enc (encList encA)) :
    T (fun x => (l x).length) enc encUnary :=
  (ComputableTidilyInPolyTime.length_list encA).comp hl
theorem lenB {α : Type} {encA : α ↪ List Bool} {l : γ → List α} (hl : T l enc (encList encA)) :
    T (fun x => (l x).length) enc encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp (lenU hl)
theorem orT {a b : γ → Bool} (ha : T a enc encBool) (hb : T b enc encBool) :
    T (fun x => a x || b x) enc encBool :=
  ComputableTidilyInPolyTime.bool_or.comp (ha.prod hb)
theorem notT {a : γ → Bool} (ha : T a enc encBool) : T (fun x => !(a x)) enc encBool :=
  ComputableTidilyInPolyTime.bool_not.comp ha
theorem maxT {a b : γ → ℕ} (ha : T a enc encNat) (hb : T b enc encNat) :
    T (fun x => max (a x) (b x)) enc encNat := by
  have h := ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.binary_le' ha hb) hb ha
  simpa only [← max_def] using h
theorem minT {a b : γ → ℕ} (ha : T a enc encNat) (hb : T b enc encNat) :
    T (fun x => min (a x) (b x)) enc encNat := by
  have h := ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.binary_le' ha hb) ha hb
  simpa only [← min_def] using h
theorem loB_t {pl : γ → PartL} {k : γ → ℕ} (hpl : T pl enc encPL) (hk : T k enc encNat) :
    T (fun x => loB (pl x) (k x)) enc encNat := by
  unfold loB
  exact ComputableTidilyInPolyTime.listGetD_binary 0 hpl.fst' hk
theorem hiB_t {pl : γ → PartL} {k : γ → ℕ} (hpl : T pl enc encPL) (hk : T k enc encNat) :
    T (fun x => hiB (pl x) (k x)) enc encNat := by
  unfold hiB
  exact ComputableTidilyInPolyTime.listGetD_binary 0 hpl.fst'
    (ComputableTidilyInPolyTime.binary_add' hk (ComputableTidilyInPolyTime.const 1))
theorem sbk_t {pl : γ → PartL} {k : γ → ℕ} (hpl : T pl enc encPL) (hk : T k enc encNat) :
    T (fun x => (pl x).2.getD (k x) 0) enc encNat :=
  ComputableTidilyInPolyTime.listGetD_binary 0 hpl.snd' hk
theorem jr_t {L : γ → LInst} {j : γ → ℕ} (hL : T L enc encL) (hj : T j enc encNat) :
    T (fun x => (job (L x) (j x)).2.1) enc encNat :=
  (job_poly hL hj).snd'.fst'
theorem jd_t {L : γ → LInst} {j : γ → ℕ} (hL : T L enc encL) (hj : T j enc encNat) :
    T (fun x => (job (L x) (j x)).2.2) enc encNat :=
  (job_poly hL hj).snd'.snd'
theorem blL_t {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ} (hpl : T pl enc encPL)
    (hL : T L enc encL) (hj : T j enc encNat) :
    T (fun x => blL (pl x) (L x) (j x)) enc encNat := by
  unfold blL
  refine lenB (encA := encNat) ?_
  refine ComputableTidilyInPolyTime.filterWithInput (rangeB (lenU hpl.snd')) ?_
  exact ComputableTidilyInPolyTime.binary_le'
    (hiB_t (hpl.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
    (jr_t (hL.comp (ComputableTidilyInPolyTime.fst _ _)) (hj.comp (ComputableTidilyInPolyTime.fst _ _)))
theorem brL_t {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ} (hpl : T pl enc encPL)
    (hL : T L enc encL) (hj : T j enc encNat) :
    T (fun x => brL (pl x) (L x) (j x)) enc encNat := by
  unfold brL
  refine lenB (encA := encNat) ?_
  refine ComputableTidilyInPolyTime.filterWithInput (rangeB (lenU hpl.snd')) ?_
  exact ComputableTidilyInPolyTime.binary_lt'
    (hiB_t (hpl.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
    (jd_t (hL.comp (ComputableTidilyInPolyTime.fst _ _)) (hj.comp (ComputableTidilyInPolyTime.fst _ _)))
theorem spansB_t {pl : γ → PartL} {L : γ → LInst} {j k : γ → ℕ} (hpl : T pl enc encPL)
    (hL : T L enc encL) (hj : T j enc encNat) (hk : T k enc encNat) :
    T (fun x => spansB (pl x) (L x) (j x) (k x)) enc encBool := by
  unfold spansB
  refine ComputableTidilyInPolyTime.allWithInput (rangeB (lenU hpl.snd')) ?_
  have hpl' := hpl.comp (ComputableTidilyInPolyTime.fst enc encNat)
  have hL' := hL.comp (ComputableTidilyInPolyTime.fst enc encNat)
  have hj' := hj.comp (ComputableTidilyInPolyTime.fst enc encNat)
  have hk' := hk.comp (ComputableTidilyInPolyTime.fst enc encNat)
  have hs := ComputableTidilyInPolyTime.snd enc encNat
  exact orT (notT (ComputableTidilyInPolyTime.decide_eq' (sbk_t hpl' hs) (sbk_t hpl' hk')))
    (ComputableTidilyInPolyTime.bool_and'
      (ComputableTidilyInPolyTime.binary_le' (jr_t hL' hj') (loB_t hpl' hs))
      (ComputableTidilyInPolyTime.binary_le' (hiB_t hpl' hs) (jd_t hL' hj')))
theorem eligB_t {pl : γ → PartL} {L : γ → LInst} {j k : γ → ℕ} (hpl : T pl enc encPL)
    (hL : T L enc encL) (hj : T j enc encNat) (hk : T k enc encNat) :
    T (fun x => eligB (pl x) (L x) (j x) (k x)) enc encBool := by
  unfold eligB
  have hbl := blL_t hpl hL hj
  have hbr := brL_t hpl hL hj
  have he := ComputableTidilyInPolyTime.decide_eq' hbl hbr
  exact orT (ComputableTidilyInPolyTime.bool_and' he (ComputableTidilyInPolyTime.decide_eq' hk hbl))
    (ComputableTidilyInPolyTime.bool_and' (notT he)
      (orT (orT (ComputableTidilyInPolyTime.decide_eq' hk hbl)
        (ComputableTidilyInPolyTime.decide_eq' hk hbr)) (spansB_t hpl hL hj hk)))
theorem clipL_t {pl : γ → PartL} {k : γ → ℕ} {L : γ → LInst} (hpl : T pl enc encPL)
    (hk : T k enc encNat) (hL : T L enc encL) :
    T (fun x => clipL (pl x) (k x) (L x)) enc encL := by
  unfold clipL
  refine hL.fst'.prod ?_
  refine ComputableTidilyInPolyTime.mapWithInput hL.snd' ?_
  have hpl' := hpl.comp (ComputableTidilyInPolyTime.fst enc Ex.encT)
  have hk' := hk.comp (ComputableTidilyInPolyTime.fst enc Ex.encT)
  have ht := ComputableTidilyInPolyTime.snd enc Ex.encT
  exact ht.fst'.prod ((maxT ht.snd'.fst' (loB_t hpl' hk')).prod (minT ht.snd'.snd' (hiB_t hpl' hk')))
theorem candW_t {pl : γ → PartL} {L : γ → LInst} {fuel k t : γ → ℕ} (hpl : T pl enc encPL)
    (hL : T L enc encL) (hf : T fuel enc encUnary) (hk : T k enc encNat) (ht : T t enc encNat) :
    T (fun x => candW (pl x) (L x) (fuel x) (k x) (t x)) enc encS := by
  unfold candW
  exact Ex.greedy_poly.tidy.comp ((clipL_t hpl hk hL).prod
    (Ex.decode_poly.tidy.comp ((lenB hL.snd').prod (hf.prod ht))))
theorem accept_t {K : γ → ℕ} {pl : γ → PartL} {L : γ → LInst} {k : γ → ℕ} {w : γ → LSched}
    (hK : T K enc encNat) (hpl : T pl enc encPL) (hL : T L enc encL) (hk : T k enc encNat)
    (hw : T w enc encS) :
    T (fun x => accept (K x) (pl x) (L x) (k x) (w x)) enc encBool := by
  unfold accept
  refine ComputableTidilyInPolyTime.bool_and'
    (ComputableTidilyInPolyTime.bool_and' (feasB_poly (clipL_t hpl hk hL) hw)
      (ComputableTidilyInPolyTime.binary_le' (lenB hw) hK)) ?_
  refine ComputableTidilyInPolyTime.allWithInput hw ?_
  have hs := ComputableTidilyInPolyTime.snd enc Ex.encT
  exact eligB_t (hpl.comp (ComputableTidilyInPolyTime.fst _ _))
    (hL.comp (ComputableTidilyInPolyTime.fst _ _)) hs.fst'
    (hk.comp (ComputableTidilyInPolyTime.fst _ _))
theorem keyOf_t {n : γ → ℕ} {w : γ → LSched} (hn : T n enc encUnary) (hw : T w enc encS) :
    T (fun x => keyOf (n x) (w x)) enc (encList encNat) := by
  unfold keyOf
  refine ComputableTidilyInPolyTime.filterWithInput (rangeB hn) ?_
  refine ComputableTidilyInPolyTime.decide_mem ?_ (ComputableTidilyInPolyTime.snd _ _)
  exact ComputableTidilyInPolyTime.mapWithInput (hw.comp (ComputableTidilyInPolyTime.fst _ _))
    (ComputableTidilyInPolyTime.snd (encPair enc encNat) Ex.encT).fst'
theorem entriesB_t {K fuel : γ → ℕ} {pl : γ → PartL} {L : γ → LInst} {k : γ → ℕ}
    (hK : T K enc encNat) (hf : T fuel enc encUnary) (hpl : T pl enc encPL) (hL : T L enc encL)
    (hk : T k enc encNat) :
    T (fun x => entriesB (K x) (fuel x) (pl x) (L x) (k x)) enc (encList encE) := by
  unfold entriesB
  have h1 : T (fun x => (List.range (fuel x)).map (candW (pl x) (L x) (fuel x) (k x))) enc
      (encList encS) :=
    ComputableTidilyInPolyTime.mapWithInput (rangeB hf)
      (candW_t (hpl.comp (ComputableTidilyInPolyTime.fst _ _))
        (hL.comp (ComputableTidilyInPolyTime.fst _ _)) (hf.comp (ComputableTidilyInPolyTime.fst _ _))
        (hk.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
  have h2 : T (fun x => ((List.range (fuel x)).map (candW (pl x) (L x) (fuel x) (k x))).filter
      (accept (K x) (pl x) (L x) (k x))) enc (encList encS) :=
    ComputableTidilyInPolyTime.filterWithInput h1
      (accept_t (hK.comp (ComputableTidilyInPolyTime.fst _ _))
        (hpl.comp (ComputableTidilyInPolyTime.fst _ _)) (hL.comp (ComputableTidilyInPolyTime.fst _ _))
        (hk.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _))
  refine ComputableTidilyInPolyTime.mapWithInput h2 ?_
  exact (keyOf_t (lenU (hL.comp (ComputableTidilyInPolyTime.fst _ _)).snd')
    (ComputableTidilyInPolyTime.snd _ _)).prod (ComputableTidilyInPolyTime.snd _ _)
theorem cfgB_p {K fuel : γ → ℕ} {pl : γ → PartL} {L : γ → LInst} {k : γ → ℕ}
    (hK : T K enc encNat) (hf : T fuel enc encUnary) (hpl : T pl enc encPL) (hL : T L enc encL)
    (hk : T k enc encNat) :
    ComputableInPolyTime (fun x => cfgB (K x) (fuel x) (pl x) (L x) (k x)) enc (encList encE) := by
  unfold cfgB
  refine ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => decide (a.1 = b.1))
    (ComputableInPolyTime.of_tidy (entriesB_t hK hf hpl hL hk)) ?_
  exact ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.decide_eq'
    (ComputableTidilyInPolyTime.fst (encPair enc encE) encE).snd'.fst'
    (ComputableTidilyInPolyTime.snd (encPair enc encE) encE).fst')
end
abbrev encX : (ℕ × ℕ × PartL × LInst) ↪ List Bool :=
  encPair encNat (encPair encUnary (encPair encPL encL))
theorem cfgF_tidy : ComputableTidilyInPolyTime cfgF encX encCfg := by
  unfold cfgF
  have hK : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × PartL × LInst => x.1) encX encNat :=
    ComputableTidilyInPolyTime.fst _ _
  have hf : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × PartL × LInst => x.2.1) encX encUnary :=
    (ComputableTidilyInPolyTime.snd _ _).fst'
  have hpl : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × PartL × LInst => x.2.2.1) encX encPL :=
    (ComputableTidilyInPolyTime.snd _ _).snd'.fst'
  have hL : ComputableTidilyInPolyTime (fun x : ℕ × ℕ × PartL × LInst => x.2.2.2) encX encL :=
    (ComputableTidilyInPolyTime.snd _ _).snd'.snd'
  refine ComputableTidilyInPolyTime.mapWithInput (rangeB (lenU hpl.snd')) ?_
  exact (cfgB_p (hK.comp (ComputableTidilyInPolyTime.fst _ _))
    (hf.comp (ComputableTidilyInPolyTime.fst _ _)) (hpl.comp (ComputableTidilyInPolyTime.fst _ _))
    (hL.comp (ComputableTidilyInPolyTime.fst _ _)) (ComputableTidilyInPolyTime.snd _ _)).tidy
theorem cfgF_poly : ComputableInPolyTime cfgF encX encCfg :=
  ComputableInPolyTime.of_tidy cfgF_tidy
end CoordBoundaries.Throughput.M1.R1
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.M1
open Alg
theorem exists_cfg' : ∃ cfgF : ℕ × ℕ × PartL × LInst → CfgL,
    ComputableInPolyTime cfgF (encPair encNat (encPair encUnary (encPair encPL encL))) encCfg ∧
    ∃ e : ℕ → ℕ, ∀ I : Instance, I.Valid → ∀ (P : Partition I.T) (K : ℕ) (pl : PartL), PartOf pl P →
      ∀ fuel : ℕ, (I.n + 2) ^ e K ≤ fuel → CfgOK I P K (cfgF (K, fuel, pl, ofInst I)) :=
  ⟨R1.cfgF, R1.cfgF_poly, fun K => 2 * K, fun _I hI _P K _pl hP fuel hfuel =>
    R1.cfgF_correct hP hI K fuel hfuel⟩
end CoordBoundaries.Throughput.M1
#print axioms CoordBoundaries.Throughput.M1.exists_cfg'
end


