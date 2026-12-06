-- Prove2me | Definitions.hex_ca.hex_c5.Def_SscCoverLocalCost
-- name    : SscCoverLocalCost
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:35:55.061849+00:00
-- url     : https://prove2.me/theorems/cac58f69-6da9-5bc9-9c5c-32772e9bb533
-- title:
--   Per-instance Set Cover contraction exponent
-- statement:
--   Bound every contraction exponent by five times epsilon n times the logarithm of twelve over epsilon, including rejected tuples.

import Definitions.hex_b1.hex_3c.Def_SscCoverWindow
import Definitions.hex_c3.hex_0a.Def_SscCoverGridFigures

namespace Ssc.CoverLocalCost

open CoverGrowth CoverParameters CoverGrid GridPorts

noncomputable abbrev factor (k n : ℕ) := (12:ℝ)/epsilon k n
noncomputable abbrev mass (k n : ℕ) := epsilon k n*n
noncomputable abbrev logFactor (k n : ℕ) := Real.logb 2 (factor k n)

theorem factors {n m k : ℕ} (hk : 0<k) (huge : 4096≤H n) (range : epsilon k n≤1/3) (bounds : CoverWindow.Bounds n m k) :
    0<epsilon k n ∧ 1≤mass k n ∧ 2≤factor k n ∧ 1≤logFactor k n := by
  have pos : 0<epsilon k n := div_pos (by exact_mod_cast hk) (by change 0<H n;linarith)
  have X1 : 1≤mass k n := (show (1:ℝ)≤((k*ell n:ℕ):ℝ) by exact_mod_cast Nat.mul_pos hk (ellPos n)).trans bounds.ellWidth
  have F2 : 2≤factor k n := (le_div_iff₀ pos).2 (by linarith)
  exact ⟨pos,X1,F2,(Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)).symm.le.trans
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) F2)⟩

theorem chooseBits {n E d k : ℕ} (hn : 0<n) (ne : n≤E) (ed : E≤n*d) (dp : 0<d)
    (budget : (d:ℝ)≤factor k n^k) (f2 : 2≤factor k n)
    (binom : ((E.choose n:ℕ):ℝ)≤(3*(E:ℝ)/n)^n) :
    (Nat.clog 2 (E.choose n):ℝ)≤(n:ℝ)*(2+(k:ℝ)*logFactor k n)+1 := by
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have d0 : 0<(d:ℝ) := by exact_mod_cast dp
  have F0 : 0<factor k n := by linarith
  have C0 : 0<((E.choose n:ℕ):ℝ) := by exact_mod_cast Nat.choose_pos ne
  have C1 : (1:ℝ)≤(E.choose n:ℕ) := by exact_mod_cast Nat.choose_pos ne
  have e : (E:ℝ)≤(n:ℝ)*d := by exact_mod_cast ed
  have phys : 3*(E:ℝ)/n≤3*d := (div_le_iff₀ n0).2 (by nlinarith)
  have up := binom.trans (pow_le_pow_left₀ (by positivity) phys n)
  have cost := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) C0 up
  rw [Real.logb_pow,Real.logb_mul (by norm_num) d0.ne'] at cost
  have log3 : Real.logb 2 (3:ℝ)≤2 := (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).2 (by norm_num)
  have dCost := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) d0 budget
  rw [Real.logb_pow] at dCost
  have ceil_ := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ)<2) C1)).le
  have ceq : ⌈Real.logb 2 ((E.choose n:ℕ):ℝ)⌉₊=Nat.clog 2 (E.choose n) := Real.natCeil_logb_natCast 2 _
  rw [ceq] at ceil_
  have adjust := mul_le_mul_of_nonneg_left (add_le_add log3 dCost) n0.le
  exact ceil_.trans (by dsimp only [logFactor]; linarith)

private theorem gridParameter (s z : ℕ) (w : GridPorts.Widths) (left right : Fin z→List Bool) :
    (GridPorts.input s z w left right).s=s := rfl

private theorem sourceScale {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) :
    (CoverScore.input sets hz w).s=CoverValidity.networkScale (CoverScore.key sets z w) := by
  simp only [CoverScore.input,CoverGrid.network,gridParameter]

attribute [local irreducible] CoverBuild.key CoverBuild.data CoverGuess.table CoverGrid.width CoverValidity.valid CoverValidity.networkScale
set_option maxHeartbeats 1600000 in
theorem csp {n m k m' : ℕ} (sets : Fin m'→Finset (Fin n)) (w : List Bool) (hn : 2≤n) (hk : 0<k)
    (arity : ∀i,(sets i).card≤k) (few : m'≤2*ell n*d n m k)
    (huge : 4096≤H n) (range : epsilon k n≤1/3) (bounds : CoverWindow.Bounds n m k)
    (binom : ∀a≥n, ((a.choose n:ℕ):ℝ)≤(3*(a:ℝ)/n)^n) :
    cspExponent (CoverNative.chosenInput sets (groupsPos n) w).s≤5*(mass k n*logFactor k n) := by
  let z := groups n
  let P := CoverGuess.precision n
  let d0 := d n m k
  let guess := CoverGuess.table n z w
  let key := CoverBuild.key sets z guess
  let D := CoverBuild.data sets (groupsPos n) guess
  let sz := GridScale.base n z (width D)
  let E := total z D.sizes
  obtain ⟨ep,X1,F2,L1⟩ := factors hk huge range bounds
  have dp : 0<d0 := dPos n m k
  have n0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have k1 : (1:ℝ)≤k := by exact_mod_cast hk
  have paid : 1≤(k:ℝ)*logFactor k n := by simpa only [one_mul] using mul_le_mul k1 L1 (by norm_num : (0:ℝ)≤1) (Nat.cast_nonneg k)
  obtain ⟨zp,zsquare,zroom⟩ := groupBounds hn huge
  have zn : z≤n := (show z≤z^2 by simpa using Nat.pow_le_pow_right (n:=z) (groupsPos n) (show 1≤2 by decide)).trans zsquare
  have ed : k*m'≤n*d0 := by
    have chem : (2:ℝ)*((k*ell n:ℕ):ℝ)≤n := by
      have cut := mul_le_mul_of_nonneg_right range n0.le
      change epsilon k n*(n:ℝ)≤1/3*(n:ℝ) at cut
      linarith [bounds.ellWidth]
    have cut : 2*(k*ell n)≤n := by exact_mod_cast chem
    exact (Nat.mul_le_mul_left k few).trans (by rw [show k*(2*ell n*d0)=2*(k*ell n)*d0 by ring];exact Nat.mul_le_mul_right _ cut)
  have dsmall : d0≤n := by
    have a : d0≤4*k*d0 := Nat.le_mul_of_pos_left _ (by positivity)
    have b : 4*k*d0≤(4*k*d0)^10 := Nat.le_self_pow (by decide) _
    exact a.trans (b.trans (bounds.rowFactor.trans zn))
  have logs : Nat.clog 2 (k*m')≤2*P := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).2
    have a : n≤2^P := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide : 1<2) _)
    rw [Nat.mul_comm 2 P,pow_mul,pow_two]
    exact ed.trans (Nat.mul_le_mul a (dsmall.trans a))
  have mcap : m'≤2*n*d0 := by
    have el : ell n≤n := max_le (by omega) (Nat.div_le_self ..)
    exact few.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ el))
  by_cases ok : CoverValidity.valid key=true
  · have net := CoverGridFigures.network sets (groupsPos n) guess ok arity zn zroom dp mcap bounds.rowFactor bounds.colFactor logs
    obtain ⟨_,nE,edges,vars,_,_⟩ := CoverGridFigures.metrics sets (groupsPos n) guess ok arity
    have exactS : (CoverNative.chosenInput sets (groupsPos n) w).s=sz := by
      change (if CoverValidity.valid key then CoverScore.input sets (groupsPos n) w else CoverNative.dummy).s=_
      rw [if_pos ok,sourceScale]
      exact net
    rw [exactS]
    change n≤E at nE
    change E≤k*m' at edges
    change total z (width D)≤z*z+Nat.clog 2 (E.choose n) at vars
    have cost := chooseBits (n:=n) (E:=E) (d:=d0) (k:=k) (by omega) nE (edges.trans ed) dp bounds.radixBound F2 (binom E nE)
    have bits : (total z (width D):ℝ)≤(z:ℝ)*z+Nat.clog 2 (E.choose n) := by exact_mod_cast vars
    have zz : (z:ℝ)*z≤n := by exact_mod_cast (by simpa only [pow_two] using zsquare : z*z≤n)
    have kf := mul_le_mul_of_nonneg_left paid n0.le
    have maxTime : (sz:ℝ)≤5*((n:ℝ)*((k:ℝ)*logFactor k n)) := by
      change ((max 2 (max z (max n (total z (width D)))):ℕ):ℝ)≤_
      push_cast
      have nn : 2≤(n:ℝ) := by exact_mod_cast hn
      have zle : (z:ℝ)≤n := by exact_mod_cast zn
      exact max_le (by nlinarith) (max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith)))
    have slow : n≤sz := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
    have den : H n≤H sz := Real.sqrt_le_sqrt (Real.logb_le_logb_of_le (by norm_num) n0 (by exact_mod_cast slow))
    have hpos : 0<H n := by linarith
    change (sz:ℝ)/H sz≤_
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos den).trans
    apply (div_le_iff₀ hpos).2
    have ident : mass k n*H n=(k:ℝ)*n := by dsimp [mass,epsilon,H];field_simp
    nlinarith [congrArg (fun x : ℝ=>x*logFactor k n) ident]
  · have ds : (CoverNative.chosenInput sets (groupsPos n) w).s=2 := by
      change (if CoverValidity.valid key then CoverScore.input sets (groupsPos n) w else CoverNative.dummy).s=_
      rw [if_neg ok]; rfl
    rw [ds]
    have two : cspExponent 2=2 := by simp [cspExponent,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    rw [two]
    nlinarith [mul_le_mul X1 L1 (by norm_num : (0:ℝ)≤1) (by linarith : 0≤mass k n)]

end Ssc.CoverLocalCost


