-- Prove2me | solution 1 for PPSLattice.FiniteCoins.finiteConstruction46_correct
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:59:39.413153+00:00
-- url     : https://prove2.me/submissions/4500d7ac-e7f9-4d37-8bc3-2479abcb842f

import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_79.hex_94.Def_PPSLattice_HomEval_Valid
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
import Theorems.hex_fc.hex_4b.Thm_PPSLattice_FiniteCoins_construction46_decode_guarded
import Theorems.hex_9b.hex_15.Thm_PPSLattice_memCircuit_eval_encvec
open QAlgorithms.Complexity
set_option autoImplicit false


set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt_construction (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt_construction _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice

/-- Positive input and output widths force positive garbling width. Two
zero-gate circuits differing in a projection cannot both garble to []. -/
theorem blindGarb_glen_pos (G : Garb) (hG : G.IsBlindGarb)
    {lam s ell lo : ℕ} (hl : 1 ≤ lam) (hs : 1 ≤ s) (he : 1 ≤ ell) (ho : 1 ≤ lo) :
    1 ≤ G.glen lam s ell lo := by
  obtain ⟨gk,hk⟩ := (G.setup lam s ell).support_nonempty
  let cTrue : RestrictedDec.Circuit := ⟨[],List.replicate lo 0⟩
  let cFalse : RestrictedDec.Circuit := ⟨[],List.replicate lo ell⟩
  let x : Str := List.replicate ell true
  have hx : x.length = ell := List.length_replicate
  have hCT : circSize cTrue ≤ s := Nat.zero_le _
  have hCF : circSize cFalse ≤ s := Nat.zero_le _
  obtain ⟨t,ht⟩ := (G.circGarb gk cTrue).support_nonempty
  obtain ⟨f,hf⟩ := (G.circGarb gk cFalse).support_nonempty
  have hLT := hG.1 lam s ell hl hs he gk hk cTrue hCT t ht
  have hLF := hG.1 lam s ell hl hs he gk hk cFalse hCF f hf
  have hET := hG.2.1 lam s ell hl hs he gk hk cTrue hCT x hx t ht
  have hEF := hG.2.1 lam s ell hl hs he gk hk cFalse hCF x hx f hf
  have hFirst : (List.replicate ell true).getD 0 false = true :=
    List.getD_replicate true (by omega : 0 < ell)
  have hTrue : cTrue.eval x = List.replicate lo true := by
    simp only [cTrue, x, RestrictedDec.Circuit.eval, List.foldl_nil,List.map_replicate,hFirst]
  have hFalse : cFalse.eval x = List.replicate lo false := by
    simp [cFalse, x, RestrictedDec.Circuit.eval]
  by_contra! hz
  have hz' : G.glen lam s ell lo = 0 := by omega
  have ht' : t = [] := List.length_eq_zero_iff.mp (by simpa [cTrue,hz'] using hLT)
  have hf' : f = [] := List.length_eq_zero_iff.mp (by simpa [cFalse,hz'] using hLF)
  rw [ht', hTrue] at hET
  rw [hf', hFalse] at hEF
  have : (List.replicate lo true).headD false = (List.replicate lo false).headD false :=
    congrArg (fun a : Str => a.headD false) (hET.symm.trans hEF)
  cases lo with
  | zero => omega
  | succ n => simp [List.replicate_succ] at this

/-- A correct Figure 1 compiler allocates at least one gate at positive
security parameter: with all-zero inputs a chosen payload can require true. -/
theorem figCompilerValid_size_pos (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N n q : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) (hq : q.Prime) :
    1 ≤ sC lam N n q := by
  let m := n * Nat.clog 2 q
  let a := Nat.clog 2 N * m
  let ell := n * m * Nat.clog 2 q
  let A : Matrix (Fin n) (Fin a) (ZMod q) := 0
  let s : Fin n → ZMod q := 0
  let e : Fin a → ZMod q := 0
  let P : Matrix (Fin n) (Fin lam) (ZMod q) := 0
  let et : Fin lam → ZMod q := 0
  let tg : Fin lam → ZMod q := 0
  let mu : Str := List.replicate lam true
  let r : List ℕ := List.replicate (a+n*lam+lam) 0
  let x : Str := List.replicate ell false
  have hp : 0 < 2 ^ (Nat.clog 2 q + lam) / q := by
    apply Nat.div_pos _ hq.pos
    exact (Nat.le_pow_clog (by decide) q).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hr : ∀ v ∈ r, v < 2 ^ (Nat.clog 2 q + lam) / q := by
    intro v hv
    have he := List.eq_of_mem_replicate hv
    simpa only [he] using hp
  have hi : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e P et tg 1 mu r hi
    (by simp [mu]) (by simp [r,a,m]) hr
  have hE := hEval x (by simp [x,ell,m])
  let C := K (figCode lam N n q A s e P et tg 1 mu r)
  change C.eval x = _ at hE
  have hTail : true ∈ figOut q n m N lam A s e P et tg 1 mu r x := by
    rw [figOut_eq_pre_append_dynamic, List.mem_append]
    right
    unfold figDynamicOut
    rw [List.mem_append]
    right
    rw [List.mem_ofFn]
    refine ⟨⟨0,by omega⟩, ?_⟩
    have hDiv : q / (2*q) = 0 := Nat.div_eq_of_lt (by have := hq.pos; omega)
    unfold round2
    simp [tg, mu, Nat.zero_lt_of_lt hl,hDiv]
  by_contra! hZ
  have hEmpty : C.gates = [] := List.length_eq_zero_iff.mp (by
    change C.gates.length ≤ sC lam N n q at hSize
    omega)
  rw [← hE, RestrictedDec.Circuit.eval, hEmpty] at hTail
  simp [x] at hTail

/-- The challenge width used by the SEPRF reductions is positive for every
admissible population under the exact compiler and garbling interfaces. -/
theorem construction46_garbled_width_pos (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) :
    1 ≤ c46L P sC G lam N := by
  obtain ⟨hQ,hNum,_⟩ := hP.1 lam N hN
  have hLog : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hQ.one_lt
  have hM : 0 < P.m lam N := Nat.mul_pos (by omega) hLog
  have hEll : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    have h := Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hM) hLog
    omega
  have hOut : 1 ≤ c46OutLen P lam N := by unfold c46OutLen; omega
  unfold c46L
  exact blindGarb_glen_pos G hG hl
    (figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hl hN hQ)
    hEll hOut

end PPSLattice

namespace PPSLattice

theorem integerExpNegative_zero (L r : ℕ) :
    integerExpNegative 0 L r = 2^r := by
  have hTaylor : rationalTaylor 0 (r+L+2) = 1 := by
    unfold rationalTaylor
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num
    · intro b _ hb
      simp [zero_pow hb]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr (by omega)))
  have hRat : rationalExpNegative 0 L r = 1 := by
    simp [rationalExpNegative, hTaylor, ratClamp]
  simp [integerExpNegative, floorMagnitude, hRat, ← Nat.cast_pow]

theorem weightedChoice_lt_length (ws : List ℕ) (r : ℕ) (hr : r < ws.sum) :
    weightedChoice ws r < ws.length := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w ws ih =>
    rw [List.sum_cons] at hr
    by_cases h : r < w
    · simp [weightedChoice,h]
    · have h' := ih (r-w) (by omega)
      simp only [weightedChoice, h, if_false, List.length_cons]
      omega

private theorem gaussianWeights_len (σ T r : ℕ) : (gaussianWeights σ T r).length = 2*T+1 := by
  simp [gaussianWeights]

private theorem gaussianWeights_mid (σ T r : ℕ) :
    (gaussianWeights σ T r)[T]'(by rw [gaussianWeights_len]; omega) = 2^r := by
  simp [gaussianWeights, gaussianMagnitude, integerExpNegative_zero]

private theorem gaussianWeights_sum_ge (σ T r : ℕ) : 2^r ≤ (gaussianWeights σ T r).sum := by
  let ws := gaussianWeights σ T r
  have hws := gaussianWeights_len σ T r
  let i : Fin ws.length := ⟨T, by change T < (gaussianWeights σ T r).length; rw [hws]; omega⟩
  have hi : ws[i.val] = 2^r := gaussianWeights_mid σ T r
  change 2^r ≤ ws.sum
  rw [← hi]
  have hf := List.sum_ofFn (f := fun j : Fin ws.length => ws[j.val])
  rw [List.ofFn_getElem] at hf
  rw [hf]
  exact Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem gaussianIndex_range (σ T r : ℕ) :
    Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) =
      {z | z.natAbs ≤ T} := by
  have hf := gaussianWeights_len σ T r
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < 2*T+1 := i.isLt.trans_eq hf
    change ((i.val : ℤ)-T).natAbs ≤ T
    have h : |(i.val : ℤ)-T| ≤ (T : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast (show ((((i.val : ℤ)-T).natAbs : ℕ) : ℤ) ≤ (T : ℤ) by
      rw [Int.natCast_natAbs]; exact h)
  · intro hz
    have hz' : |z| ≤ (T : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
    have hi : (z+T).toNat < (gaussianWeights σ T r).length := by rw [hf]; omega
    refine ⟨⟨(z+T).toNat, hi⟩, ?_⟩
    change ((z+T).toNat : ℤ)-(T : ℤ) = z
    omega

theorem scalarGaussianOffset_short (σ T r ticket : ℕ) :
    ((scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ)).natAbs ≤ T := by
  have hp : 0 < (gaussianWeights σ T r).sum :=
    (by positivity : 0 < (2 : ℕ)^r).trans_le (gaussianWeights_sum_ge σ T r)
  have hlt : scalarGaussianOffset σ T r ticket < (gaussianWeights σ T r).length :=
    weightedChoice_lt_length _ _ (Nat.mod_lt _ hp)
  have hh : (scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ) ∈
      Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) :=
    ⟨⟨_, hlt⟩,rfl⟩
  rwa [gaussianIndex_range] at hh

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary
namespace PPSLattice.FiniteCoins

theorem finiteSmudging_abs_le {m chi lam : ℕ} {z : ℤ} (h : z ∈ (finiteSmudging m chi lam).support) :
    |z| ≤ (smudgeRadius m chi : ℤ) :=
  (finiteSmudging_properties.2 m chi lam).2.1 z h

theorem finiteGaussian_abs_le {σ T r b : ℕ} {z : ℤ} (h : z ∈ (finiteGaussian σ T r b).support) :
    |z| ≤ (T : ℤ) := by
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast scalarGaussianOffset_short σ T r (Word.value w)

theorem assembleHardwiredWords_eq_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q)) (i : ℕ) (mu msk : Str)
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (r : List ℕ) :
    assembleHardwiredWords (skEncInputCode (lam,N,encMat q A,msk,i,mu))
      (BeyondDS.tup [encNat n,encBin q])
      (BeyondDS.tup
        [BeyondDS.tup [BeyondDS.tup [encVec q s,encVec q e],BeyondDS.tup [encMat q P,encVec q et]],
          BeyondDS.tup [encVec q tg,BeyondDS.tup (r.map encBin)]]) =
      figCode lam N n q A s e P et tg i mu r := by
  simp [assembleHardwiredWords,skEncInputCode,figCode]

/-- Combining the independent field samplers and writing the full hardwired word costs only
one polynomial tape. All fields use the original Figure 1 encodings. -/

theorem hardwireRandomWords_support {pS pE pP pEt pT pR : PMF Str} {w : Str}
    (h : w ∈ (hardwireRandomWords pS pE pP pEt pT pR).support) :
    ∃ s ∈ pS.support, ∃ e ∈ pE.support, ∃ P ∈ pP.support, ∃ et ∈ pEt.support,
      ∃ tg ∈ pT.support, ∃ r ∈ pR.support,
        w = BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [s,e],BeyondDS.tup [P,et]],BeyondDS.tup [tg,r]] := by
  simp only [hardwireRandomWords,pairLaw,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
  obtain ⟨left,⟨se,⟨s,hs,e,he,rfl⟩,pe,⟨P,hP,et,hEt,rfl⟩,rfl⟩,tr,⟨tg,hT,r,hR,rfl⟩,rfl⟩ := h
  exact ⟨s,hs,e,he,P,hP,et,hEt,tg,hT,r,hR,rfl⟩

theorem construction46FiniteGSetup_positive_law (P : Params) (lam N : ℕ) (hN : 1 ≤ N) :
    construction46FiniteGSetup P lam N =
      (finiteMatrix (P.q lam N) lam (P.n lam N) (Nat.clog 2 N*P.m lam N)).map (encMat (P.q lam N)) := by
  unfold construction46FiniteGSetup
  rw [if_neg (by omega : N ≠ 0)]

theorem iidVec_component_support {α : Type} (p : PMF α) (n : ℕ) {v : Fin n → α}
    (hv : v ∈ (iidVec p n).support) (i : Fin n) : v i ∈ p.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := hv
    exact Fin.cases ha (fun i => ih hb i) i

/-- Interpret every actual supported hardwired word as the six intended native fields,
including deterministic bound witnesses for the two signed noise vectors. -/
theorem preparedHardwireLaw_support (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput) (w : Str)
    (hQ : 0 < (prep a).q) (hR : 0 < (prep a).paddingRange)
    (h : w ∈ (preparedHardwireLaw prep a).support) :
    let p := prep a
    ∃ (s : Fin p.n → ZMod p.q) (e : Fin p.width → ℤ)
      (Pm : Matrix (Fin p.n) (Fin p.lam) (ZMod p.q)) (et : Fin p.lam → ℤ)
      (tg : Fin p.lam → ZMod p.q) (r : Fin (p.width+p.n*p.lam+p.lam) → ℕ),
      (∀ i, |e i| ≤ (p.cutoff : ℤ)) ∧
      (∀ j, |et j| ≤ (smudgeRadius p.m p.chit : ℤ)) ∧
      (∀ j, tg j ∈ (finiteGuardTag p.q p.B p.lam).support) ∧
      (∀ j, r j < p.paddingRange) ∧
      w = assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat p.n,encBin p.q])
        (BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [encVec p.q s,encVec p.q (fun i => (e i : ZMod p.q))],
          BeyondDS.tup [encMat p.q Pm,encVec p.q (fun i => (et i : ZMod p.q))]],
          BeyondDS.tup [encVec p.q tg,BeyondDS.tup ((List.ofFn r).map encBin)]]) := by
  let p := prep a
  let : NeZero p.q := ⟨Nat.ne_of_gt hQ⟩
  obtain ⟨words,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨s,hs,e,he,Pm,hPm,et,het,tg,htg,r,hr,rfl⟩ := hardwireRandomWords_support hw
  obtain ⟨sv,hsv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  obtain ⟨ev,hev,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  obtain ⟨PmV,hPmV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hPm
  obtain ⟨etV,hetV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 het
  obtain ⟨tgV,htgV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 htg
  obtain ⟨rV,hrV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  let r (j : Fin (p.width+p.n*p.lam+p.lam)) := decBin (rV j)
  have hrElem (j : Fin (p.width+p.n*p.lam+p.lam)) : r j < p.paddingRange ∧ encBin (r j) = rV j := by
    have hj := iidVec_component_support _ _ hrV j
    obtain ⟨coins,_,h⟩ := (PMF.mem_support_map_iff _ _ _).1 hj
    change encBin (decBin coins % p.paddingRange) = rV j at h
    have hv : r j = decBin coins % p.paddingRange := by simp [r,← h]
    exact ⟨hv ▸ Nat.mod_lt _ hR,by rwa [hv]⟩
  refine ⟨fun j => (sv j : ZMod p.q),ev,PmV,etV,fun j => (tgV j : ZMod p.q),r,
    ?_,?_,?_,fun j => (hrElem j).1,?_⟩
  · intro j
    exact finiteGaussian_abs_le (iidVec_component_support _ _ hev j)
  · intro j
    exact finiteSmudging_abs_le (iidVec_component_support _ _ hetV j)
  · intro j
    have h := iidVec_component_support _ _ htgV j
    obtain ⟨t,ht,h⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    change (t.val : ℤ) = tgV j at h
    change (tgV j : ZMod p.q) ∈ (finiteGuardTag p.q p.B p.lam).support
    dsimp only [TagInput] at t ht h
    have he : (tgV j : ZMod p.q) = t := by
      calc
        _ = ((t.val : ℤ) : ZMod p.q) := congrArg (fun z : ℤ => (z : ZMod p.q)) h.symm
        _ = _ := (Int.cast_natCast t.val).trans (ZMod.natCast_zmod_val t)
    rw [he]
    exact ht
  have hrEq : (List.ofFn r).map encBin = List.ofFn rV := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact (hrElem j).2
  rw [hrEq]
  rfl

private theorem vecLength (q k : ℕ) (v : Fin k → ZMod q) :
    (encVec q v).length = k*Nat.clog 2 q := by
  simp [encVec,List.length_flatten,List.map_ofFn,Function.comp_def,AvoidPlast.fixedBits]

private theorem matLength (q a b : ℕ) (v : Matrix (Fin a) (Fin b) (ZMod q)) :
    (encMat q v).length = a*b*Nat.clog 2 q := by
  simp [encMat,List.length_flatten,List.map_ofFn,Function.comp_def,vecLength,Nat.mul_assoc]

private theorem encElems_width (q lam base : ℕ) (r : List ℕ) (l : List (ZMod q)) :
    (encElems q lam base r l).length = l.length*(Nat.clog 2 q+lam) := by
  induction l generalizing base with
  | nil => simp [encElems]
  | cons a l ih =>
    have h : encElems q lam base r (a::l) =
      AvoidPlast.fixedBits (Nat.clog 2 q+lam) (a.val+q*r.getD base 0) ++
        encElems q lam (base+1) r l := by
      simp [encElems,List.mapIdx_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    simp [h,ih,AvoidPlast.fixedBits,Nat.add_mul,Nat.add_comm]

private theorem figOut_exact_length {q n m N lam : ℕ}
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (Pm : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    (figOut q n m N lam A s e Pm et tg i mu r b).length =
      (Nat.clog 2 N*m+n*lam+lam)*(Nat.clog 2 q+lam)+lam := by
  rw [figOut_eq_pre_append_dynamic]
  simp only [figPreOut,figDynamicOut,List.length_append,List.length_ofFn,encElems_width,Nat.add_mul,Nat.add_assoc]

private theorem member_outs_one (N : ℕ) (S : Finset ℕ) : (memCircuit N S).outs.length = 1 := by
  unfold memCircuit
  dsimp only
  split <;> rfl

private theorem support_uniform_length (k : ℕ) {w : Str} (h : w ∈ (AvgPHETH.uniformDist k).support) :
    w.length = k := by
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact List.length_ofFn

/-- The actual finite-coin Construction 4.6 has perfect PPS correctness when all positive-domain
parameters meet the deterministic guard and noise bounds. -/
theorem finiteConstruction46_correct (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N)
    (hBudget : ∀ lam N, 1 ≤ lam → 1 ≤ N →
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N) :
    (finiteConstruction46 P K sC H F G).Correct := by
  intro lam N hlam _ S hS i hi mu hmu
  have hi' := hS hi
  have hN := (Finset.mem_Icc.mp hi').1.trans (Finset.mem_Icc.mp hi').2
  have hN0 : N ≠ 0 := by omega
  obtain ⟨hPrime,hn,hChi⟩ := hP.1 lam N hN
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let ell := c46InLen P lam N
  let L := c46L P sC G lam N
  let size := sC lam N n q
  let R := 2^(Nat.clog 2 q+lam)/q
  let : NeZero q := ⟨hPrime.ne_zero⟩
  have hR : 0 < R := Nat.div_pos
    ((Nat.le_pow_clog (by decide : 1 < 2) q).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))) hPrime.pos
  have hSize : 1 ≤ size := figCompilerValid_size_pos K sC hK lam N n q hlam hN hPrime
  have hEll : 1 ≤ ell := by
    have hk : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) hPrime.one_lt
    have hn' : 0 < n := hn
    exact Nat.mul_pos (Nat.mul_pos hn' (Nat.mul_pos hn' hk)) hk
  have hL : 1 ≤ L := construction46_garbled_width_pos P c hP K sC hK G hG lam N hlam hN
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_eq_one_iff]
  intro event hEvent
  simp only [finiteConstruction46,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hEvent
  obtain ⟨crs,hCrs,msk,hMsk,ct,hCt,sk,hSk,rfl⟩ := hEvent
  change crs ∈ (construction46FiniteGSetup P lam N).support at hCrs
  rw [construction46FiniteGSetup_positive_law P lam N hN] at hCrs
  rw [PMF.mem_support_map_iff] at hCrs
  obtain ⟨A,_,rfl⟩ := hCrs
  change msk ∈ ((construction46 P K sC H F G).mskgen lam N (encMat q A)).support at hMsk
  simp only [construction46,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hMsk
  obtain ⟨key,hKey,gk,hGk,rfl⟩ := hMsk
  let a : SkEncInput := (lam,N,encMat q A,BeyondDS.tup [key,gk],i,mu)
  change ct ∈ (construction46FiniteSkEnc P K F G a).support at hCt
  simp only [construction46FiniteSkEnc,construction46SkEncFromHardwire,PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,a] at hCt
  obtain ⟨w,hw,garbled,hGarble,nonce,hNonce,rfl⟩ := hCt
  have hNLen : nonce.length = lam := support_uniform_length lam hNonce
  have hW := preparedHardwireLaw_support (sourcePreparedSkEnc P) a w (by exact hPrime.pos) (by exact hR) hw
  let T := 2*(P.chi lam N)^2+lam
  let precision := 4*(lam+T+1)
  let p : PreparedSkEnc := ⟨lam,q,n,m,d,P.chi lam N,P.chit lam N,P.B lam N,T,precision,2*precision+lam,R⟩
  have hPrep : sourcePreparedSkEnc P a = p := by
    simp only [sourcePreparedSkEnc,a,if_neg hN0]
    rfl
  rw [hPrep] at hW
  obtain ⟨s,e,Pm,et,tg,r,he,het,hTag,hr,hwEq⟩ := hW
  let rwds := List.ofFn r
  have hrL : rwds.length = d+n*lam+lam := by simp [rwds,p]
  have hrMem : ∀ v ∈ rwds, v < R := by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact hr j
  have hrGet : ∀ j, rwds.getD j 0 < R := by
    intro j
    by_cases hj : j < rwds.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hrMem _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      exact hR
  have heq : w = figCode lam N n q A s (fun k => (e k : ZMod q)) Pm
      (fun j => (et j : ZMod q)) tg i mu rwds := by
    exact hwEq.trans (assembleHardwiredWords_eq_figCode _ _ _ _ m A i mu _ s _ Pm _ tg rwds)
  let A_S := H.evalF q n m (Nat.clog 2 N) A (memCircuit N S)
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N i)
  let xA := encMat q A_S
  let encA := G.inpGarb gk xA
  have hxA : xA.length = ell := matLength q n m A_S
  have hEncvec : (encvec N i).length = Nat.clog 2 N := by simp [encvec,AvoidPlast.fixedBits]
  have hMem : (memCircuit N S).eval (encvec N i) = [true] := by
    simpa [hi] using memCircuit_eval_encvec N S hS i hi'
  obtain ⟨hHom,hNorm⟩ := hH q n m (Nat.clog 2 N) hPrime (by rfl) A (memCircuit N S)
    (encvec N i) (member_outs_one N S) hEncvec
  have hassEq : A_S = (A-kronG q n m (Nat.clog 2 N) (encvec N i))*HS + gadget q n m := by
    simp only [hMem,List.headD,↓reduceIte,one_smul] at hHom
    exact sub_eq_iff_eq_add.mp hHom.symm
  have hDepth : circDepth (Nat.clog 2 N) (memCircuit N S) ≤ dmax N := by
    unfold dmax
    exact Finset.le_sup (f := fun S => circDepth (Nat.clog 2 N) (memCircuit N S))
      (Finset.mem_powerset.mpr hS)
  have hmPos : 0 < m := Nat.mul_pos hn (Nat.clog_pos (by decide) hPrime.one_lt)
  have hNorm' : normInf HS ≤ m^(c*(dmax N+1)) :=
    hNorm.trans (Nat.pow_le_pow_right hmPos
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hDepth 1)))
  have hNoise : smudgeRadius m (P.chit lam N) +
      d*m*(2*(P.chi lam N)^2+lam)*normInf HS ≤ P.B lam N :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hNorm') _).trans (hBudget lam N hlam hN)
  let C := K w
  obtain ⟨hCS,hCE⟩ := hK.2.2 lam N n q hPrime A s (fun k => (e k : ZMod q)) Pm
    (fun j => (et j : ZMod q)) tg i mu rwds hi' hmu hrL hrMem
  have hCS' : circSize C ≤ size := by
    change circSize (K w) ≤ sC lam N n q
    rw [heq]
    exact hCS
  have hCircuit : C.eval xA = figOut q n m N lam A s (fun k => (e k : ZMod q)) Pm
      (fun j => (et j : ZMod q)) tg i mu rwds xA := by
    change (K w).eval xA = _
    rw [heq]
    exact hCE xA hxA
  have hGarble' : garbled ∈ (G.circGarb gk C).support := hGarble
  have hEval : G.eval garbled encA = figOut q n m N lam A s (fun k => (e k : ZMod q)) Pm
      (fun j => (et j : ZMod q)) tg i mu rwds xA := by
    rw [hG.2.1 lam size ell hlam hSize hEll gk hGk C hCS' xA hxA garbled hGarble']
    exact hCircuit
  have hOut : C.outs.length = c46OutLen P lam N := by
    have hCSize : (C.eval xA).length = C.outs.length := by simp [RestrictedDec.Circuit.eval]
    rw [← hCSize,hCircuit,figOut_exact_length]
    rfl
  have hGarbleLen : garbled.length = L := by
    have hh := hG.1 lam size ell hlam hSize hEll gk hGk C hCS' garbled hGarble'
    simpa [hOut,L,c46L,size,ell] using hh
  have hMask : garbled.length ≤ (F.eval key nonce).length :=
    hGarbleLen.le.trans_eq ((hF.1 lam L hlam hL key hKey nonce hNLen).symm)
  change sk ∈ ((construction46 P K sC H F G).kgen lam N (encMat q A) (BeyondDS.tup [key,gk]) S).support at hSk
  simp only [construction46,BeyondDS.untup_tup_checked,
    List.getD_cons_zero,List.getD_cons_succ,PMF.mem_support_pure_iff] at hSk
  have hDecode : decMat (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N) (encMat q A) = A :=
    decMat_encMat_checked q n d A
  rw [hDecode] at hSk
  change sk = BeyondDS.tup [key,encA] at hSk
  subst sk
  have hh :=
    construction46_decode_guarded P K sC H F G lam N i S mu key encA nonce garbled
      (2*(P.chi lam N)^2+lam) (smudgeRadius m (P.chit lam N)) hi hmu
      (hGuard lam N hlam hN) hMask A A_S s e Pm et tg rwds
      he het (fun j => (finiteGuardTag_properties.2 q (P.B lam N) lam (hGuard lam N hlam hN)).1 (hTag j))
      hrGet hEval hassEq hNoise
  change decide ((construction46 P K sC H F G).decode lam N (encMat q A) S
    (BeyondDS.tup [key,encA]) i (BeyondDS.tup [nonce,xorStr (F.eval key nonce) garbled]) = some mu) ∈ {true}
  simp only [Set.mem_singleton_iff,decide_eq_true_eq]
  exact hh

end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins
theorem solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N)
    (hBudget : ∀ lam N, 1 ≤ lam → 1 ≤ N →
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N) :
    (finiteConstruction46 P K sC H F G).Correct := by
  exact finiteConstruction46_correct P c hP K sC hK H hH F hF G hG hGuard hBudget

