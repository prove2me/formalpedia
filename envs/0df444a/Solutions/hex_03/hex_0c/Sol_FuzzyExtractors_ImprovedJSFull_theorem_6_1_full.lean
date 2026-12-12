-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.theorem_6_1_full
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:14:11.642064+00:00
-- url     : https://prove2.me/submissions/3522131e-a17a-4bad-a27c-1688c02c5a40
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Theorems.hex_ad.hex_3c.Thm_FuzzyExtractors_ImprovedJS_theorem_6_1
import Theorems.hex_d7.hex_04.Thm_FuzzyExtractors_ImprovedJS_pLow_unique
import Theorems.hex_fd.hex_62.Thm_FuzzyExtractors_ImprovedJSFull_sketch_tape
import Theorems.hex_45.hex_43.Thm_FuzzyExtractors_ImprovedJSFull_decoder_tape

open FuzzyExtractors.ImprovedJSFull
open FuzzyExtractors.ImprovedJS
open FuzzyExtractors.Hamming

open Polynomial in
private theorem field_presentation (F : Type) [Field F] [Fintype F] :
    Nonempty (Presentation F) := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
  let Q := minpoly (ZMod p) B.gen
  let digits : ZMod p ≃ Fin p :=
    ⟨fun z => ⟨z.val, z.val_lt⟩, fun i => (i.val : ZMod p),
      fun z => ZMod.natCast_zmod_val z, fun i => Fin.ext <| by
        simpa only [ZMod.val_natCast] using Nat.mod_eq_of_lt i.isLt⟩
  let a : Fin (B.dim + 1) → Fin p := fun i => digits (Q.coeff i.val)
  have hQ : modulusPolynomial p B.dim a = Q := by
    unfold modulusPolynomial
    simp only [a, digits, Equiv.coe_fn_mk, ZMod.natCast_zmod_val]
    rw [Fin.sum_univ_eq_sum_range (fun i => C (Q.coeff i) * X ^ i)]
    simpa only [Q, B.natDegree_minpoly] using Q.as_sum_range_C_mul_X_pow.symm
  let coords := B.basis.equivFun.toEquiv.trans (Equiv.piCongrRight fun _ => digits)
  refine ⟨⟨p, B.dim, Fact.out, B.dim_pos, a, ?_, ?_, ?_, ?_,
    algebraMap (ZMod p) F, B.gen, ?_, coords, ?_, ?_⟩⟩
  · rw [hQ]
    exact minpoly.monic B.isIntegral_gen
  · rw [hQ]
    exact B.natDegree_minpoly
  · rw [hQ]
    exact minpoly.irreducible B.isIntegral_gen
  · exact (AdjoinRoot.equiv' _ B (by rw [← show modulusPolynomial p B.dim a =
        minpoly (ZMod p) B.gen from hQ, AdjoinRoot.aeval_eq]; simp)
        (by rw [hQ]; exact minpoly.aeval _ _)).symm.toRingEquiv
  · rw [hQ, ← aeval_def]
    exact minpoly.aeval _ _
  · intro x
    have hh := (B.basis.sum_repr x).symm
    simp only [Algebra.smul_def, B.coe_basis] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro i _
    change algebraMap (ZMod p) F (((B.basis.repr x i).val : ℕ) : ZMod p) * _ = _
    rw [ZMod.natCast_zmod_val]
  · simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr coords

private theorem fixed_inj {n : ℕ} (w : ℕ) (hn : n ≤ 2 ^ w) :
    Function.Injective (fun x : Fin n => fixedBits w x.val) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact congrFun (List.ofFn_injective h) ⟨i, hi⟩
  · have hb : n ≤ 2 ^ i := hn.trans <| Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hb),
        Nat.testBit_eq_false_of_lt (y.isLt.trans_le hb)]

private theorem flatten_inj {n : ℕ} (w : ℕ) (hn : n ≤ 2 ^ w)
    (xs ys : List (Fin n)) (hl : xs.length = ys.length)
    (h : xs.flatMap (fun x => fixedBits w x.val) =
         ys.flatMap (fun x => fixedBits w x.val)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      have he : (fixedBits w x.val).length = (fixedBits w y.val).length := by simp [fixedBits]
      have hx := fixed_inj w hn (a₁ := x) (a₂ := y) (List.append_inj_left h he)
      have hxs := ih ys (by simpa using hl) (List.append_inj_right h he)
      rw [hx,hxs]

private theorem flatten_len {α : Type} (xs : List α) (f : α → Bits)
    (w : ℕ) (hw : ∀ x, (f x).length = w) :
    (xs.flatMap f).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [hw, ih, Nat.add_mul, Nat.add_comm]

variable {F : Type} [Field F] [Fintype F] (P : Presentation F)

private theorem elem_len (x : F) : (P.encodeElement x).length = P.k * P.digitWidth := by
  unfold Presentation.encodeElement
  rw [flatten_len _ _ P.digitWidth (by simp [fixedBits]), List.length_ofFn]

private theorem storage_all (t : ℕ) : Storage P t := by
  have hc : Fintype.card (Fin t → F) = Fintype.card F ^ t := by simp
  refine ⟨hc, by rw [hc, Nat.cast_pow, Real.logb_pow], ?_, ?_⟩
  · intro a
    unfold Presentation.encodeSketch Presentation.encodeList
    rw [flatten_len _ _ _ (elem_len P), List.length_ofFn, Nat.mul_assoc]
    exact ⟨rfl,rfl⟩
  · let n := Fintype.card (Fin t → F)
    let e := Fintype.equivFin (Fin t → F)
    refine ⟨fun a => fixedBits (Nat.clog 2 n) (e a).val,
      (fixed_inj _ (Nat.le_pow_clog (by decide : 1 < 2) n)).comp e.injective, ?_⟩
    intro a
    simp only [fixedBits, List.length_ofFn]
    rw [← Real.natCeil_logb_natCast]
    simp only [n, hc, Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat]

private theorem mono_time {A C : ℝ} {e d : ℕ} (ha : 0 ≤ A) (hc : A ≤ C) (hd : e ≤ d)
    (s t b : ℕ) : timeBound A e s t b ≤ timeBound C d s t b := by
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul hc (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) b]) hd) (by positivity) (ha.trans hc)

private theorem compact_all : P.Compact 10 1 := by
  have h2 : 1 < 2 := by decide
  have hp := P.prime.one_lt
  have hk := P.positiveDegree
  have hu : P.p ^ P.k ≤ 2 ^ P.universeBits := Nat.le_pow_clog h2 _
  have hk' : P.k ≤ P.universeBits :=
    (Nat.pow_le_pow_iff_right h2).mp ((Nat.pow_le_pow_left hp _).trans hu)
  have hw : P.digitWidth ≤ P.universeBits :=
    Nat.clog_le_of_le_pow ((Nat.le_pow hk).trans hu)
  have hwk : P.k * P.digitWidth ≤ 2 * P.universeBits := by
    have hh : (P.digitWidth - 1) * P.k ≤ P.universeBits := by
      refine (Nat.pow_le_pow_iff_right h2).mp ?_
      rw [Nat.pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_pred_clog_lt_self h2 hp).le _).trans hu
    have hwpos : 0 < P.digitWidth := Nat.clog_pos h2 hp
    rw [Nat.mul_comm, ← Nat.sub_add_cancel (show 1 ≤ P.digitWidth from hwpos), Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨?_, elem_len P, hwk, ?_⟩
  · intro x y h
    apply P.coordinates.injective
    apply List.ofFn_injective
    exact flatten_inj _ (Nat.le_pow_clog h2 P.p) _ _ (by simp) h
  · have hbp : (natBits P.p).length ≤ P.universeBits + 1 := by
      simp only [natBits, fixedBits, List.length_ofFn]
      apply Nat.clog_le_of_le_pow
      have hl := (Nat.le_pow (a := P.p) hk).trans hu
      rw [pow_succ]
      omega
    have hbk : (natBits P.k).length ≤ P.k := by
      simp only [natBits, fixedBits, List.length_ofFn]
      exact Nat.clog_le_of_le_pow (Nat.lt_pow_self h2)
    have he : P.encode.length ≤ 10 * (1 + P.universeBits) := by
      simp only [Presentation.encode, pack, List.flatMap_cons, List.flatMap_nil, List.length_append,
        List.length_replicate, List.length_nil, List.length_cons]
      rw [flatten_len _ _ P.digitWidth (by simp [fixedBits]), List.length_ofFn, Nat.add_mul,
        Nat.one_mul]
      omega
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    simp only [Nat.cast_zero, add_zero, pow_one]
    exact_mod_cast he

variable [DecidableEq F]

omit [Fintype F] in
private theorem decoder_refines {s t : ℕ} (ht : t ≤ s) (a : Fin t → F)
    (r z : SDifS F s) (h : DecoderRoots s t a r z) : recover s t r a = PMF.pure z := by
  unfold recover
  congr 1
  rcases h with ⟨hno, rfl⟩ | ⟨low, hl, hz⟩
  · rw [dif_neg hno]
  · have he : ∃ q, Step3Cond s t a r.val q := ⟨low,hl⟩
    have hq := he.choose_spec
    have hEq := pLow_unique s t ht r.val r.property (fun x => (pHigh s t a).eval x)
      (Classical.choose he) low hq.1 hl.1 hq.2 hl.2
    rw [dif_pos he, hEq]
    rcases hz with ⟨hr, heq⟩ | ⟨hr, heq⟩
    · rw [dif_pos hr]
      exact Subtype.ext heq.symm
    · rw [dif_neg hr, heq]

open Filter Topology
private theorem run_eq (A : Program) (x : Bits) {c c' : ℕ → Bool} (t : ℕ)
    (h : ∀ i < t, c i = c' i) : run A x c t = run A x c' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,h t (by omega), ih (fun i hi => h i (by omega))]

private theorem remains_halted (A : Program) (x : Bits) (c : ℕ → Bool) {t u : ℕ}
    (h : (run A x c t).pc = none) (hu : t ≤ u) : run A x c u = run A x c t := by
  induction u,hu using Nat.le_induction with
  | base => rfl
  | succ u _ ih => rw [run, ih]; simp [step,h]

private theorem firstHalt_succ_iff (A : Program) (x : Bits) (c : ℕ → Bool) (t : ℕ) :
    firstHalt A x c (t+1) ↔ (run A x c t).pc ≠ none ∧ (run A x c (t+1)).pc = none := by
  refine ⟨fun h => ⟨h.2 t (by omega),h.1⟩, fun h => ⟨h.2, ?_⟩⟩
  intro j hj h'
  exact h.1 ((congrArg Configuration.pc (remains_halted A x c h' (Nat.le_of_lt_succ hj))).trans h')

open scoped Classical
private theorem sum_haltMass (A : Program) (x : Bits) (t : ℕ) :
    ∑' out, haltMass A x t out =
      ∑' v : Fin t → Bool, if firstHalt A x (extendCoins v) t then
        PMF.uniformOfFintype (Fin t → Bool) v else 0 := by
  classical
  unfold haltMass
  simp only [PMF.map_apply, eq_comm (a := true), decide_eq_true_eq]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun v => ?_
  by_cases h : firstHalt A x (extendCoins v) t <;> simp [h]


private theorem balance (A : Program) (x : Bits) (t : ℕ) :
    (∑' out, haltMass A x (t+1) out) + survivalMass A x (t+1) = survivalMass A x t := by
  rw [sum_haltMass]
  unfold survivalMass
  simp only [PMF.map_apply, eq_comm (a := true), decide_eq_true_eq]
  rw [← ENNReal.tsum_add, ← (Fin.snocEquiv (fun _ : Fin (t+1) => Bool)).tsum_eq,
    tsum_fintype,tsum_fintype,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp (b : Bool) :
      run A x (extendCoins (Fin.snoc v b)) t = run A x (extendCoins v) t := by
    apply run_eq
    intro i hi
    rw [extendCoins, extendCoins, dif_pos (show i < t+1 by omega), dif_pos hi]
    exact Fin.snoc_castSucc (α := fun _ : Fin (t+1) => Bool) b v ⟨i,hi⟩
  have hinv : ((2 : ENNReal) ^ (t+1))⁻¹ + ((2 : ENNReal) ^ (t+1))⁻¹ =
      ((2 : ENNReal) ^ t)⁻¹ := by
    rw [pow_succ, ENNReal.mul_inv, ← mul_add]
    · rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
    · exact Or.inr (by simp)
    · exact Or.inr (by norm_num)
  have hb (b : Bool) :
      ((if firstHalt A x (extendCoins (Fin.snoc v b)) (t+1) then
          ((2 : ENNReal) ^ (t+1))⁻¹ else 0) +
        (if (run A x (extendCoins (Fin.snoc v b)) (t+1)).pc ≠ none then
          ((2 : ENNReal) ^ (t+1))⁻¹ else 0)) =
        (if (run A x (extendCoins v) t).pc ≠ none then ((2 : ENNReal) ^ (t+1))⁻¹ else 0) := by
    rw [firstHalt_succ_iff, hp]
    by_cases hh : (run A x (extendCoins v) t).pc = none
    · have hn := congrArg Configuration.pc (remains_halted A x (extendCoins (Fin.snoc v b))
        (t := t) (u := t+1) (by rw [hp,hh]) (by omega))
      rw [hp, hh] at hn
      simp [hh,hn]
    · by_cases hh' : (run A x (extendCoins (Fin.snoc v b)) (t+1)).pc = none <;> simp [hh,hh']
  have hs (b : Bool) : Fin.snocEquiv (fun _ : Fin (t+1) => Bool) (b,v) = Fin.snoc v b := rfl
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_bool, hs, hb]
  split <;> simp [hinv]

private theorem finite_implies_halts (A : Program) (x : Bits)
    (hne : expectedSteps A x ≠ ⊤) : AlmostSureHalts A x := by
  let f (t : ℕ) := ∑' out, haltMass A x t out
  have hp (t : ℕ) : (∑ j ∈ Finset.range (t+1), f j) + survivalMass A x t = 1 := by
    induction t with
    | zero =>
      have hs : survivalMass A x 0 = 1 := by
        simp only [survivalMass, PMF.map_apply, run, initial, ne_eq, reduceCtorEq, not_false_eq_true,
          decide_true, ite_true, PMF.tsum_coe]
      rw [hs, Finset.sum_range_one]
      unfold f
      rw [sum_haltMass]
      simp [firstHalt, run, initial]
    | succ t ih =>
      rw [Finset.sum_range_succ, add_assoc, show f (t+1) + survivalMass A x (t+1) =
        survivalMass A x t from balance A x t, ih]
  unfold AlmostSureHalts outputMass
  rw [ENNReal.tsum_comm]
  have hlim := ((ENNReal.tendsto_nat_tsum f).comp (tendsto_add_atTop_nat 1)).add
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (f := survivalMass A x) hne)
  rw [add_zero] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun t => (hp t).symm))

private theorem run_sound (A : Program) (x : Bits) (R : Bits → Prop)
    (hne : expectedSteps A x ≠ ⊤)
    (h : ∀ c t, firstHalt A x c t → R (readOutput (run A x c t) t)) : Realizes A x R := by
  refine ⟨finite_implies_halts A x hne, fun out ho => ?_⟩
  by_contra hno
  apply ho
  unfold outputMass
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  unfold haltMass
  rw [PMF.map_apply]
  apply ENNReal.tsum_eq_zero.mpr
  intro c
  have hh : ¬ (firstHalt A x (extendCoins c) t ∧
      readOutput (run A x (extendCoins c) t) t = out) :=
    fun hc => hno (hc.2 ▸ h _ _ hc.1)
  simp [hh]

private theorem det_step {A : Program} (hA : Deterministic A) (c : Configuration) (b : Bool) :
    step A b c = step A false c := by
  unfold step
  cases h : c.pc with
  | none => rfl
  | some q =>
    simp only
    cases hm : A[q]? with
    | none => rfl
    | some i =>
      have hI := hA i (List.mem_of_getElem? hm)
      cases i <;> first | rfl | contradiction

private theorem det_run {A : Program} (hA : Deterministic A) (x : Bits) (c : ℕ → Bool) (t : ℕ) :
    run A x c t = run A x (fun _ => false) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,run,det_step hA, ih]

private theorem det_sound {A : Program} (hA : Deterministic A) (x : Bits) {t : ℕ}
    (ht : firstHalt A x (fun _ => false) t) :
    Realizes A x (fun out => out = readOutput (run A x (fun _ => false) t) t) ∧
    expectedSteps A x ≤ t := by
  have hb : expectedSteps A x ≤ t := by
    unfold expectedSteps
    calc
      _ ≤ ∑' j : ℕ, if j ∈ Finset.range t then (1 : ENNReal) else 0 := by
        apply ENNReal.tsum_le_tsum
        intro j
        split
        · exact PMF.coe_le_one _ _
        · rename_i hj
          have hh := remains_halted A x (fun _ => false) ht.1
            (show t ≤ j by simpa using hj)
          simp [survivalMass,PMF.map_apply,det_run hA,hh,ht.1]
      _ = t := by
        rw [tsum_eq_sum (s := Finset.range t) (fun j hj => if_neg hj)]
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ENNReal)) (fun j hj => if_pos hj)]
        simp
  refine ⟨run_sound _ _ _ (ne_top_of_le_ne_top (by simp) hb) ?_, hb⟩
  intro c j hj
  have he : j = t := by
    rcases lt_trichotomy j t with h|h|h
    · exact (ht.2 j h (by rw [← det_run hA x c]; exact hj.1)).elim
    · exact h
    · exact (hj.2 t h (by rw [det_run hA]; exact ht.1)).elim
  rw [he,det_run hA]

theorem solution :
    ∃ (C : ℝ) (d : ℕ) (SS Rec : Program), 0 < C ∧ Deterministic SS ∧
      (∀ (F : Type) [Field F] [Fintype F], Nonempty (Presentation F)) ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P : Presentation F),
        P.Compact C d ∧ ∀ (s t : ℕ), t ≤ s → s ≤ Fintype.card F →
          Storage P t ∧ Implements SS Rec P C d s t ∧
          (∀ m : ℝ, IsAvgSecureSketch (sdifDist (𝓤 := F) (s := s)) m
            (m - t * Real.logb 2 (Fintype.card F)) t (sketch s t) (recover s t)) ∧
          (∀ w received : SDifS F s, sdifDist w received ≤ t →
            ∀ xs : List F, Represents xs received →
              Realizes Rec (P.recoveryInput s t xs (sketchCoeffs s t w.val))
                (fun out => ∃ ys : List F, Represents ys w ∧ out = P.encodeList ys)) := by
  obtain ⟨SS, A, e, hdet, hA, hs⟩ := sketch_tape
  obtain ⟨Rec, B, f, hB, hr⟩ := decoder_tape
  let C := max 10 (max A B)
  let d := max 1 (max e f)
  have hC : 10 ≤ C := le_max_left _ _
  have hd : 1 ≤ d := le_max_left _ _
  refine ⟨C, d, SS, Rec, (show (0:ℝ) < 10 by norm_num).trans_le hC, hdet,
    field_presentation, ?_⟩
  intro K _ _ _ Q
  obtain ⟨hi,hl,hw,hb⟩ := compact_all Q
  refine ⟨⟨hi,hl,hw,hb.trans (mono_time (by norm_num) hC hd _ _ _)⟩, ?_⟩
  intro s t ht hn
  have hsec := theorem_6_1 (𝔽 := K) s t ht
  have himpl : Implements SS Rec Q C d s t := by
    constructor
    · intro w xs hxs
      obtain ⟨j, hj, hout, hjb⟩ := hs K Q s t ht hn w xs hxs
      obtain ⟨hreal, hexp⟩ := det_sound hdet _ hj
      rw [hout] at hreal
      exact ⟨hreal, hexp.trans (hjb.trans (mono_time hA.le
        ((le_max_left A B).trans (le_max_right _ _)) ((le_max_left e f).trans
          (le_max_right _ _)) _ _ _))⟩
    · intro r xs hxs a
      obtain ⟨hcost, hrun⟩ := hr K Q s t ht hn r xs hxs a
      refine ⟨run_sound _ _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost) ?_,
        hcost.trans (mono_time hB.le ((le_max_right A B).trans (le_max_right _ _))
          ((le_max_right e f).trans (le_max_right _ _)) _ _ _)⟩
      intro c j hj
      obtain ⟨z,ys,hy,hout,hz⟩ := hrun c j hj
      exact ⟨z,ys,hy,hout,hz,decoder_refines ht a r z hz⟩
  refine ⟨storage_all Q t, himpl, hsec, ?_⟩
  intro w r hdist xs hxs
  obtain ⟨hhalt,hout⟩ := (himpl.2 r xs hxs (sketchCoeffs s t w.val)).1
  refine ⟨hhalt, ?_⟩
  intro out ho
  obtain ⟨z,ys,hy,he,_,hz⟩ := hout out ho
  have hcorr := (hsec 0).1 w r hdist (sketchCoeffs s t w.val)
    (by simp [sketch])
  have hwz : z = w := by
    apply (PMF.mem_support_pure_iff w z).mp
    rw [← hcorr,hz]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact ⟨ys,hwz ▸ hy,he⟩
