-- Prove2me | solution 1 for PPSLattice.pps_hybrid2_eq_hybrid3_of_valid
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:44:02.38846+00:00
-- url     : https://prove2.me/submissions/b2036bba-18fb-4ae8-99ae-0412ea321bc7

import Definitions.hex_b9.hex_ad.Def_PPSLattice_LateGarblingHybrids
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

end PPSLattice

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

private def xorBitEquiv (n : ℕ) (mask : Str) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun f i := xor (mask.getD i.val false) (f i)
  invFun f i := xor (mask.getD i.val false) (f i)
  left_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl
  right_inv f := by
    funext i
    change xor (mask.getD i.val false) (xor (mask.getD i.val false) (f i)) = f i
    cases mask.getD i.val false <;> cases f i <;> rfl

private theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  classical
  apply PMF.ext
  intro x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp
  · intro i hi
    have hne : x ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
    simp [hne]

private theorem xorStr_ofFn (mask : Str) (n : ℕ) (h : mask.length = n) (f : Fin n → Bool) :
    xorStr mask (List.ofFn f) = List.ofFn (xorBitEquiv n mask f) := by
  apply List.ext_getElem
  · simp [xorStr,h]
  · intro i hi hj
    have hiMask : i < mask.length := by simpa [h] using hj
    simp only [xorStr, List.getElem_zipWith, List.getElem_ofFn, xorBitEquiv, Equiv.coe_fn_mk]
    rw [List.getD_eq_getElem _ _ hiMask]

/-- XOR with any fixed mask preserves the uniform distribution on words of the same width. -/
theorem uniformDist_map_xorStr (mask : Str) (n : ℕ) (h : mask.length = n) :
    (AvgPHETH.uniformDist n).map (xorStr mask) = AvgPHETH.uniformDist n := by
  unfold AvgPHETH.uniformDist
  calc
    _ = ((PMF.uniformOfFintype (Fin n → Bool)).map (xorBitEquiv n mask)).map List.ofFn := by
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext f
      exact xorStr_ofFn mask n h f
    _ = _ := by rw [uniform_map_equiv]

theorem uniformDist_support_length {n : ℕ} {w : Str} (hw : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  unfold AvgPHETH.uniformDist at hw
  rw [PMF.support_map] at hw
  obtain ⟨f,_,h⟩ := hw
  rw [← h, List.length_ofFn]

/-- A fresh uniform payload remains uniform under masks that depend on a separately
sampled uniform nonce. This is the final uniform-ciphertext step in both PPS hybrids. -/
theorem uniform_nonce_mask_ciphertext (lam L : ℕ) (mask : Str → Str)
    (hMask : ∀ t : Str, t.length = lam → (mask t).length = L) :
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
    ((AvgPHETH.uniformDist lam).bind fun t =>
      (AvgPHETH.uniformDist L).map fun data => BeyondDS.tup [t, data]) := by
  apply PMF.ext
  intro ciphertext
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro t
  by_cases ht : t ∈ (AvgPHETH.uniformDist lam).support
  · have hwidth := hMask t (uniformDist_support_length ht)
    have hdist :
        (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, xorStr (mask t) data]) =
          (AvgPHETH.uniformDist L).map (fun data => BeyondDS.tup [t, data]) := by
      calc
        _ = ((AvgPHETH.uniformDist L).map (xorStr (mask t))).map
              (fun data => BeyondDS.tup [t, data]) := by simp only [PMF.map_comp, Function.comp_def]
        _ = _ := by rw [uniformDist_map_xorStr _ _ hwidth]
    rw [hdist]
  · have hz : AvgPHETH.uniformDist lam t = 0 := not_not.mp (by
      simpa only [PMF.mem_support_iff] using ht)
    simp only [hz, zero_mul]

theorem key_bind_eq_on_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha,zero_mul,zero_mul]

/-- Construction 4.6 uses the secret key only in the independent nonce mask. -/
theorem construction46_skEnc_eq_garbLaw (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs key gk : Str) (i : ℕ) (mu : Str) :
    (construction46 P K sC H F G).skEnc lam N crs (BeyondDS.tup [key,gk]) i mu =
      (ppsGarbCipherLaw P K G lam N crs gk i mu).bind fun garbled =>
        (AvgPHETH.uniformDist lam).map fun t => BeyondDS.tup [t, xorStr (F.eval key t) garbled] := by
  simp only [construction46, ppsGarbCipherLaw, PMF.bind_bind,
    BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ]

/-- For a nonce-aborting oracle, two keys that agree at every allowed nonce
induce identical continuation laws. -/
theorem construction46_rejected_query_key_agree (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (crs key key' gk nonce : Str) (i : ℕ) (mu : Str)
    (hEval : ∀ t, t.length = lam → t ≠ nonce → F.eval key t = F.eval key' t)
    (continuation : Str → PMF Bool) :
    let E := construction46 P K sC H F G
    let test := fun ct => if ciphertextNonce ct = nonce then PMF.pure false else continuation ct
    ((E.skEnc lam N crs (BeyondDS.tup [key,gk]) i mu).bind test) =
      ((E.skEnc lam N crs (BeyondDS.tup [key',gk]) i mu).bind test) := by
  dsimp only
  simp only [construction46_skEnc_eq_garbLaw, PMF.bind_bind, PMF.bind_map]
  congr 1
  funext garbled
  apply key_bind_eq_on_support
  intro t ht
  simp only [Function.comp_apply, ciphertextNonce, BeyondDS.untup_tup_checked, List.getD_cons_zero]
  by_cases h : t = nonce
  · simp only [if_pos h]
  · simp only [if_neg h, hEval t (uniformDist_support_length ht) h]

/-- The same final key sampler can follow either query key, provided the query
keys agree away from the challenge nonce. -/
theorem runMiddleHybrid_query_keys_agree (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (lam N : ℕ) (crs key key' gk : Str)
    (istar : ℕ) (payload : Bool) (nonce : Str) (keyLaw : Finset ℕ → PMF Str)
    (hEval : ∀ t, t.length = lam → t ≠ nonce → F.eval key t = F.eval key' t) :
    ∀ (fuel : ℕ) (state input : Str),
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key,gk])
        istar payload nonce keyLaw fuel state input =
      runMiddleHybrid (construction46 P K sC H F G) A lam N crs (BeyondDS.tup [key',gk])
        istar payload nonce keyLaw fuel state input := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    rfl
  | succ fuel ih =>
    intro state input
    let E := construction46 P K sC H F G
    let go (queryKey : Str) (s feedback : Str) :=
      runMiddleHybrid E A lam N crs (BeyondDS.tup [queryKey,gk]) istar payload nonce
        keyLaw fuel s feedback
    unfold runMiddleHybrid
    rw [ppsRunAbortQuery,ppsRunAbortQuery]
    congr 1
    funext r
    cases decPMove r.2 with
    | guess b => rfl
    | setS S => rfl
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery, decide_eq_true_eq]
        change (E.skEnc lam N crs (BeyondDS.tup [key,gk]) i mu).bind
            (fun ct => if ciphertextNonce ct = nonce then PMF.pure false else go key r.1 ct) =
          (E.skEnc lam N crs (BeyondDS.tup [key',gk]) i mu).bind
            (fun ct => if ciphertextNonce ct = nonce then PMF.pure false else go key' r.1 ct)
        rw [construction46_rejected_query_key_agree P K sC H F G lam N crs key key' gk nonce
          i mu hEval (go key r.1)]
        congr 1
        funext ct
        by_cases hCut : ciphertextNonce ct = nonce
        · simp only [if_pos hCut]
        · simp only [if_neg hCut]
          exact ih r.1 ct
      · simp only [if_neg hQuery]
        exact ih r.1 []

/-- An independent key draw used only at the final set selection can be made
before any adaptive queries, leaving the entire run distribution unchanged. -/
theorem runMiddleHybrid_key_bind (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keys : PMF Str) (family : Str → Finset ℕ → PMF Str) :
    ∀ (fuel : ℕ) (state input : Str),
      runMiddleHybrid E A lam N crs msk istar payload nonce
          (fun S => keys.bind fun k => family k S) fuel state input =
        keys.bind fun k => runMiddleHybrid E A lam N crs msk istar payload nonce
          (family k) fuel state input := by
  intro fuel
  induction fuel with
  | zero =>
    intro state input
    simp only [runMiddleHybrid, ppsRunAbortQuery, PMF.bind_const]
  | succ fuel ih =>
    intro state input
    unfold runMiddleHybrid
    simp only [ppsRunAbortQuery]
    rw [PMF.bind_comm keys (A.activate lam state input)]
    congr 1
    funext r
    cases decPMove r.2 with
    | guess b => simp only [PMF.bind_const]
    | setS S =>
      by_cases hSet : S ⊆ Finset.Icc 1 N ∧
          ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos hSet, PMF.bind_bind]
      · simp only [if_neg hSet, PMF.bind_const]
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        rw [PMF.bind_comm keys (E.skEnc lam N crs msk i mu)]
        congr 1
        funext ct
        by_cases hCut : decide (ciphertextNonce ct = nonce) = true
        · simp only [if_pos hCut, PMF.bind_const]
        · simp only [if_neg hCut]
          exact ih r.1 ct
      · simp only [if_neg hQuery]
        exact ih r.1 []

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

private theorem length_encElems_checked (q lam base : ℕ) (r : List ℕ) (xs : List (ZMod q)) :
    (encElems q lam base r xs).length = xs.length * (Nat.clog 2 q + lam) := by
  have generic {α : Type} (xs : List α) (f : ℕ → α → Str) (n : ℕ) (hf : ∀ i a, (f i a).length = n) :
      (xs.mapIdx f).flatten.length = xs.length * n := by
    induction xs generalizing f with
    | nil => simp
    | cons x xs ih =>
      rw [List.mapIdx_cons,List.flatten_cons,List.length_append,hf,ih _ (fun i a => hf _ _),
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold encElems
  exact generic _ _ _ (fun _ _ => by simp [AvoidPlast.fixedBits])

/-- Exact width of the intended Figure 1 output for every hardwired tuple,
encoding randomness, and input word. -/
theorem figOut_width_exact (q n m N lam : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    (figOut q n m N lam A s e P et tg i mu r b).length =
      (Nat.clog 2 N*m+n*lam+lam)*(Nat.clog 2 q+lam)+lam := by
  rw [figOut_eq_pre_append_dynamic]
  simp only [figPreOut,figDynamicOut,List.length_append,length_encElems_checked,List.length_ofFn]
  ring

private theorem iidVec_support_coordinate {α : Type} (law : PMF α) (n : ℕ)
    (x : Fin n → α) (hx : x ∈ (iidVec law n).support) (i : Fin n) : x i ∈ law.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [iidVec,PMF.mem_support_bind_iff] at hx
    obtain ⟨a,ha,hm⟩ := hx
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using ha
    · simpa only [Fin.cons_succ] using ih t ht j

/-- Every garbled circuit drawn for an allowed query has exactly the public
ciphertext garbling width. This certifies the XOR substitution used in Hybrid 3. -/
theorem ppsGarbCipherLaw_support_length (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam)
    (crs gk : Str) (i : ℕ) (mu : Str) (hi : i ∈ Finset.Icc 1 N) (hmu : mu.length = lam)
    (hgk : gk ∈ (G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)).support)
    (garbled : Str) (hGar : garbled ∈ (ppsGarbCipherLaw P K G lam N crs gk i mu).support) :
    garbled.length = c46L P sC G lam N := by
  have hN := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  obtain ⟨hq,hn,_⟩ := hP.1 lam N hN
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let count := a+n*lam+lam
  let b := 2^(Nat.clog 2 q+lam)/q
  have hb : 0 < b := Nat.div_pos ((Nat.le_pow_clog (by decide) q).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) hq.pos
  have hs := figCompilerValid_size_pos K sC hK lam N n q hl hN hq
  have hlog : 0 < Nat.clog 2 q := Nat.clog_pos (by decide) hq.one_lt
  have hm : 0 < m := Nat.mul_pos (by omega : 0 < P.n lam N) hlog
  have hWidth : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    exact Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hm) hlog
  unfold ppsGarbCipherLaw at hGar
  simp only [PMF.mem_support_bind_iff] at hGar
  obtain ⟨s,_,e,_,Pm,_,et,_,tg,_,coins,hcoins,hCt⟩ := hGar
  have hcoins' : ∀ y ∈ (List.ofFn coins), y < b := by
    intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    have hj := iidVec_support_coordinate _ count coins hcoins j
    change coins j ∈ (MinSumClust.unifOr (Finset.range b) 0).support at hj
    have hRange : (Finset.range b).Nonempty := ⟨0,Finset.mem_range.mpr hb⟩
    rw [MinSumClust.unifOr,dif_pos hRange,PMF.support_uniformOfFinset] at hj
    exact Finset.mem_range.mp hj
  let A := decMat q n a crs
  let C := K (figCode lam N n q A s e Pm et tg i mu (List.ofFn coins))
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e Pm et tg i mu (List.ofFn coins)
    hi hmu (List.length_ofFn) hcoins'
  let x : Str := List.replicate (c46InLen P lam N) false
  have hEquation := hEval x (by simp [x,c46InLen,n,q,Params.m])
  have hOut : C.outs.length = c46OutLen P lam N := by
    have h := congrArg List.length hEquation
    have hh : C.outs.length = (figOut q n m N lam A s e Pm et tg i mu (List.ofFn coins) x).length := by
      simpa only [C,RestrictedDec.Circuit.eval,List.length_map,m,Params.m,n,q] using h
    exact hh.trans (figOut_width_exact q n m N lam A s e Pm et tg i mu (List.ofFn coins) x)
  have hGarb := hG.1 lam (sC lam N n q) (c46InLen P lam N) hl hs hWidth gk hgk C hSize garbled hCt
  rw [hOut] at hGarb
  exact hGarb

private theorem xorStr_comm_checked (a b : Str) : xorStr a b = xorStr b a := by
  apply List.ext_getElem
  · simp [xorStr,min_comm]
  · intro i hi hj
    simp only [xorStr,List.getElem_zipWith]
    exact Bool.xor_comm _ _

private theorem xorStr_cancel_second (a b : Str) (h : a.length ≤ b.length) :
    xorStr (xorStr a b) b = a := by
  apply List.ext_getElem
  · simp [xorStr,Nat.min_eq_left h]
  · intro i hi hj
    simp only [xorStr,List.getElem_zipWith]
    cases a[i] <;> cases b[i] <;> rfl

/-- Reparameterize the masked challenge by drawing it uniformly before the
garbling. The downstream key draw still uses the exact XOR preimage. -/
theorem uniform_xor_challenge_reparam {α : Type} (L : ℕ) (garbled : PMF Str)
    (hLen : ∀ ct ∈ garbled.support, ct.length = L) (test : Str → Str → PMF α) :
    (garbled.bind fun Ct =>
      (AvgPHETH.uniformDist L).bind fun y => test (xorStr y Ct) y) =
    ((AvgPHETH.uniformDist L).bind fun T =>
      garbled.bind fun Ct => test T (xorStr T Ct)) := by
  rw [PMF.bind_comm (AvgPHETH.uniformDist L) garbled]
  apply key_bind_eq_on_support
  intro Ct hCt
  let observe (T : Str) := test T (xorStr T Ct)
  have h := uniformDist_map_xorStr Ct L (hLen Ct hCt)
  have hSet : (AvgPHETH.uniformDist L).bind
      (fun y => test (xorStr y Ct) y) = (AvgPHETH.uniformDist L).bind (observe ∘ xorStr Ct) := by
    apply key_bind_eq_on_support
    intro y hy
    change test (xorStr y Ct) y = test (xorStr Ct y) (xorStr (xorStr Ct y) Ct)
    rw [xorStr_comm_checked Ct y, xorStr_cancel_second y Ct
      (by rw [uniformDist_support_length hy, hLen Ct hCt])]
  rw [hSet, ← PMF.bind_map, h]

/-- The exact late-garbling transition in the mode and payload games, for any
supported setup information and any permitted challenge-message distribution. -/
theorem ppsHybrid2Run_eq_hybrid3Run (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (A : RestrictedDec.Adversary) (lam N istar : ℕ) (crs gk eqKey nonce : Str)
    (hLam : 1 ≤ lam) (hI : istar ∈ Finset.Icc 1 N) (hNonce : nonce.length = lam)
    (hgk : gk ∈ (G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)).support)
    (hEq : eqKey ∈ (F.sim1 lam (c46L P sC G lam N) nonce).support)
    (muLaw : PMF Str) (hMu : ∀ mu ∈ muLaw.support, mu.length = lam)
    (payload : Bool) (garbledInput : Finset ℕ → Str) (fuel : ℕ) (state : Str) :
    ppsHybrid2Run P K sC H F G A lam N istar crs gk eqKey nonce
      muLaw payload garbledInput fuel state =
    ppsHybrid3Run P K sC H F G A lam N istar crs gk eqKey nonce
      muLaw payload garbledInput fuel state := by
  let E := construction46 P K sC H F G
  let L := c46L P sC G lam N
  let ctLaw := muLaw.bind (ppsGarbCipherLaw P K G lam N crs gk istar)
  let family (key : Str) (S : Finset ℕ) := PMF.pure (BeyondDS.tup [key,garbledInput S])
  let run (mask key : Str) := runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar
    payload nonce (family key) fuel state (BeyondDS.tup [crs,BeyondDS.tup [nonce,mask]])
  have hN := (Finset.mem_Icc.mp hI).1.trans (Finset.mem_Icc.mp hI).2
  have hL : 1 ≤ L := construction46_garbled_width_pos P c hP K sC hK G hG lam N hLam hN
  have hCt : ∀ Ct ∈ ctLaw.support, Ct.length = L := by
    intro Ct hCt
    obtain ⟨mu,hmu,hCt⟩ := (PMF.mem_support_bind_iff _ _ _).mp hCt
    exact ppsGarbCipherLaw_support_length P c hP K sC hK G hG lam N hLam
      crs gk istar mu hI (hMu mu hmu) hgk Ct hCt
  unfold ppsHybrid2Run ppsHybrid3Run
  dsimp only
  trans ctLaw.bind fun Ct =>
    (AvgPHETH.uniformDist L).bind fun y => (F.sim2 eqKey y).bind (run (xorStr y Ct))
  · congr 1
    funext Ct
    apply key_bind_eq_on_support
    intro y hy
    apply key_bind_eq_on_support
    intro key hKey
    have hCorrect := hF.2.1 lam L hLam hL nonce hNonce y
      (uniformDist_support_length hy) eqKey hEq key hKey
    rw [hCorrect.2.1]
    exact runMiddleHybrid_query_keys_agree P K sC H F G A lam N crs key eqKey gk
      istar payload nonce (family key) hCorrect.1 fuel state _
  · rw [uniform_xor_challenge_reparam L ctLaw hCt
      (fun mask y => (F.sim2 eqKey y).bind (run mask))]
    congr 1
    funext mask
    let keys := ctLaw.bind (fun Ct => F.sim2 eqKey (xorStr mask Ct))
    have hFamily (S : Finset ℕ) :
        (ctLaw.bind fun Ct =>
            (F.sim2 eqKey (xorStr mask Ct)).map fun key => BeyondDS.tup [key,garbledInput S]) =
          keys.bind fun key => family key S := by
      simp only [keys,PMF.map,Function.comp_def,family,PMF.bind_bind]
    rw [← show keys.bind (run mask) =
      ctLaw.bind (fun Ct => (F.sim2 eqKey (xorStr mask Ct)).bind (run mask)) by
        unfold keys; rw [PMF.bind_bind]]
    change _ = runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload
      nonce (fun S => ctLaw.bind fun Ct =>
        (F.sim2 eqKey (xorStr mask Ct)).map fun key => BeyondDS.tup [key,garbledInput S])
      fuel state (BeyondDS.tup [crs,BeyondDS.tup [nonce,mask]])
    simp only [hFamily,runMiddleHybrid_key_bind]
    rfl

/-- Lemma 4.16 and the corresponding payload transition. This is an equality
of the entire output distributions for the exact adaptive games. -/
theorem _root_.solution (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (hLam : 1 ≤ lam) :
    ppsHybrid23 P K sC H F G payload false A lam =
      ppsHybrid23 P K sC H F G payload true A lam := by
  unfold ppsHybrid23
  congr 1
  funext initial
  dsimp only
  by_cases hInit : decBin ((BeyondDS.untup initial.2).getD 1 []) ∈
      Finset.Icc 1 (decBin ((BeyondDS.untup initial.2).getD 0 [])) ∧
      (payload = true → ((BeyondDS.untup initial.2).getD 2 []).length = lam)
  · simp only [if_pos hInit, if_true, Bool.false_eq_true, if_false]
    apply key_bind_eq_on_support
    intro nonce hNonce
    congr 1
    funext crs
    apply key_bind_eq_on_support
    intro gk hGk
    apply key_bind_eq_on_support
    intro eqKey hEq
    apply ppsHybrid2Run_eq_hybrid3Run P c hP K sC hK H F hF G hG A
      lam _ _ crs gk eqKey nonce hLam hInit.1 (uniformDist_support_length hNonce) hGk hEq
    intro mu hMu
    cases hPayload : payload
    · simp only [hPayload,Bool.false_eq_true,if_false] at hMu
      exact uniformDist_support_length hMu
    · simp only [hPayload,if_true, PMF.mem_support_pure_iff] at hMu
      exact hMu.symm ▸ hInit.2 hPayload
  · simp only [if_neg hInit]

end PPSLattice

#print axioms solution
