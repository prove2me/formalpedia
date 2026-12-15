-- Prove2me | Definitions.hex_5e.hex_4b.Def_NCTBatch216
-- name    : NCTBatch216
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:48:03.474437+00:00
-- url     : https://prove2.me/theorems/5e4b0821-b842-5d7d-9d33-eb97332e32bf
-- title:
--   The proof check of the reduced game
-- statement:
--   The proof check bounds the probability that the decoded polynomial data violate a required constraint. This supplies a loss estimate for the strategy reconstructed from the shorter answers.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/SoundDecoded.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.PcpSampler, MIPRE.Background.Tailored.AnswerReduction.SoundCheck, MIPRE.Background.AnswerReduction.DecideSpec.

import Definitions.hex_7e.hex_ec.Def_NCTBatch207
import Definitions.hex_83.hex_49.Def_NCTBatch180
import Definitions.hex_5e.hex_bd.Def_NCTBatch159
import Definitions.hex_38.hex_95.Def_NCTBatch091
import Definitions.hex_37.hex_6d.Def_NCTBatch090
import Definitions.hex_4e.hex_6c.Def_NCTBatch053
import Definitions.hex_a4.hex_e5.Def_NCTBatch197

/- MIPRE.Background.AnswerReduction.PcpSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The PCP sampler as a directly answered sampler

Piece AR-3d of `planning/answer-reduction.md`: the downsized PCP half of the answer-reduced
sampler as a `CL.DirectSampler` (`MIPRE/Foundations/CL/ProductSamplerProg`), for a family of PCP
parameters whose `m` and `m'` are powers of two (`PcpFamily`), with the effective seed selectors:
the high bits of the seed (`PcpFamily.sel`), the selectors the introspection sampler uses.

* The queries of the downsized presentation, in bits, are the queries of the presentation over
  `F_q` in Shoup bits (`toBits_eval_truncate_pcpCl`, `toBits_mapOfPrefix_pcpCl`,
  `indicatorBits_factorOfPrefix_pcpCl`).
* The parameters at an index (`PcpFamily.pd`) are `k`, `m'` and the six copies' descriptions, in
  unary; a routine computes them. The answer function (`answerProg`) reads the copy and the test
  type off the type and runs the copy's program (`MIPRE/Background/AnswerReduction/StageProg`).
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.CL.CLFun SAT Pcp Cost Cost.PolyTimeFun StageProg
  CL.Detyping.Program

/-! ## The type encoding -/

/-- A test type from its number. -/
def tyOfNat : ℕ → Option LIDT.CL.Ty
  | 0 => some .point
  | 1 => some .aline
  | 2 => some .dline
  | _ => none

instance : SizedEncoding LIDT.CL.Ty where
  encode τ := encode (tyNat τ)
  decode d := (decode d : Option ℕ).bind tyOfNat
  decode_encode τ := by cases τ <;> simp [SizedEncoding.decode_encode, tyNat, tyOfNat]

/-! ## The downsized presentation in bits -/

section Bits

variable (P : PcpParams) (hk : 1 ≤ P.k) [NeZero P.m] {hm : P.m ∣ Fintype.card (Fq P hk)}
  {hm' : P.m' ∣ Fintype.card (Fq P hk)} (S : LIDT.CL.Sel (Fq P hk) P.m hm)
  (S' : LIDT.CL.Sel (Fq P hk) P.m' hm')

theorem ofBits_flatBits (v : Coord P → Fq P hk) :
    ofBits (pcpDim P * P.k) (flatBits P hk v) =
      reindexEquiv (bitIndex P P.k) (downsizeEquiv (basis P hk) v) := by
  rw [← toBits_pcp, ofBits_toBits]

theorem toBits_eval_truncate_pcpCl (t : PcpTy) (j : ℕ) (v : Coord P → Fq P hk) :
    toBits (((pcpCl P hk S S' t).truncate j).eval (ofBits _ (flatBits P hk v))) =
      flatBits P hk (((Pcp.pres P S S' t).truncate j).eval v) := by
  rw [ofBits_flatBits, pcpCl, truncate_reindex, eval_reindex, pcpBin, eval_truncate_downsize,
    toBits_pcp]

theorem toBits_mapOfPrefix_pcpCl (t : PcpTy) (j : ℕ) (u y : Coord P → Fq P hk) :
    toBits ((pcpCl P hk S S' t).mapOfPrefix j (ofBits _ (flatBits P hk u))
      (ofBits _ (flatBits P hk y))) =
      flatBits P hk ((Pcp.pres P S S' t).mapOfPrefix j u y) := by
  rw [ofBits_flatBits, ofBits_flatBits, pcpCl, mapOfPrefix_reindex, pcpBin,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, mapOfPrefix_downsize, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.restrictScalars_apply, toBits_pcp]

theorem indicatorBits_factorOfPrefix_pcpCl (t : PcpTy) (j : ℕ) (u : Coord P → Fq P hk) :
    indicatorBits ((pcpCl P hk S S' t).factorOfPrefix j (ofBits _ (flatBits P hk u))) =
      flatInd P P.k ((Pcp.pres P S S' t).factorOfPrefix j u) := by
  rw [ofBits_flatBits, pcpCl, factorOfPrefix_reindex, pcpBin, factorOfPrefix_downsize,
    indicatorBits, flatInd, List.ofFn_mul]
  congr 1
  apply List.ofFn_inj.mpr
  funext r
  rw [← List.ofFn_const]
  apply List.ofFn_inj.mpr
  funext j'
  congr 1
  rw [Finset.mem_map_equiv, bitIndex_symm, Finset.mem_product]
  simp

end Bits

/-! ## Selectors of power-of-two blocks -/

section Sel

open Introspection.SeedProgram

variable (k : ℕ) (hk : 1 ≤ k) (sz jw : ℕ) (hsz : sz = 2 ^ jw) (hjw : jw ≤ k)

include hsz hjw in
theorem pow_dvd_card : sz ∣ Fintype.card (shoupBinField k hk).carrier := by
  rw [(shoupBinField k hk).card_carrier, hsz]
  exact Nat.pow_dvd_pow 2 hjw

variable [NeZero sz]

/-- **The effective seed selector**: the high `jw` bits of the seed, for blocks of size
`sz = 2^jw`. -/
def powSel : LIDT.CL.Sel (shoupBinField k hk).carrier sz (pow_dvd_card k hk sz jw hsz hjw) :=
  LIDT.CL.Sel.ofSelector _ (fun a => Fin.cast hsz.symm (selector (shoupBinField k hk) jw hjw a))
    (by
      intro i
      rw [Finset.filter_congr (q := fun a => selector (shoupBinField k hk) jw hjw a =
          Fin.cast hsz i) (fun a _ => by simp only [Fin.ext_iff, Fin.val_cast]),
        ← Fintype.card_subtype, card_selector_fiber, (shoupBinField k hk).card_carrier, hsz,
        Nat.pow_div hjw (by norm_num)])

theorem powSel_χ (a : (shoupBinField k hk).carrier) :
    ((powSel k hk sz jw hsz hjw).χ a : ℕ) = (selector (shoupBinField k hk) jw hjw a : ℕ) := rfl

end Sel

/-! ## Families of PCP parameters -/

/-- **A family of PCP parameters** whose `m` and `m'` are powers of two, `2^{jm}` and `2^{jm'}`,
with `jm, jm' ≤ k`: what the effective seed selectors need. -/
structure PcpFamily where
  /-- The parameters at each index. -/
  par : ℕ → PcpParams
  hk : ∀ n, 1 ≤ (par n).k
  /-- `log₂ m`. -/
  jm : ℕ → ℕ
  /-- `log₂ m'`. -/
  jm' : ℕ → ℕ
  m_eq : ∀ n, (par n).m = 2 ^ jm n
  m'_eq : ∀ n, (par n).m' = 2 ^ jm' n
  jm_le : ∀ n, jm n ≤ (par n).k
  jm'_le : ∀ n, jm' n ≤ (par n).k

namespace PcpFamily

variable (F : PcpFamily) (n : ℕ)

instance neZero_m : NeZero (F.par n).m := ⟨by rw [F.m_eq]; positivity⟩

/-- The selector of the first five copies. -/
def sel : LIDT.CL.Sel (Fq (F.par n) (F.hk n)) (F.par n).m
    (pow_dvd_card _ _ _ _ (F.m_eq n) (F.jm_le n)) :=
  powSel (F.par n).k (F.hk n) (F.par n).m (F.jm n) (F.m_eq n) (F.jm_le n)

/-- The selector of the sixth copy. -/
def sel' : LIDT.CL.Sel (Fq (F.par n) (F.hk n)) (F.par n).m'
    (pow_dvd_card _ _ _ _ (F.m'_eq n) (F.jm'_le n)) :=
  powSel (F.par n).k (F.hk n) (F.par n).m' (F.jm' n) (F.m'_eq n) (F.jm'_le n)

/-- The downsized PCP presentation at index `n`. -/
def cl (t : PcpTy) : CLFun 𝔽₂ (Fin (pcpDim (F.par n) * (F.par n).k)) 3 :=
  pcpCl (F.par n) (F.hk n) (F.sel n) (F.sel' n) t

/-- The description of a copy: offset, length, selector width, seed. -/
def desc (c : Fin 6) : Desc :=
  if (c : ℕ) < 5 then (unary (c * (F.par n).m), unary (F.par n).m, unary (F.jm n), unary c)
  else (unary 0, unary (F.par n).m', unary (F.jm' n), unary c)

/-- **The parameters at index `n`**: `k`, `m'` and the six copies' descriptions, in unary. -/
def pd : Data :=
  encode ((unary (F.par n).k, unary (F.par n).m', List.ofFn (F.desc n)) :
    Unary × Unary × List Desc)

end PcpFamily

/-! ## Reading the parameters -/

/-- A list's elements' encodings. -/
def rawListP : PolyTimeFun Data (List Data) := ofEncodeEq rawList encode_rawList

theorem rawList_encode {α : Type*} [SizedEncoding α] (l : List α) :
    rawList (encode l) = l.map encode := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encode_list_cons]; simp only [rawList, ih, List.map_cons]

/-- A unary numeral. -/
def readU : PolyTimeFun Data Unary := (map (const ())).comp rawListP

theorem readU_encode (u : Unary) : readU (encode u) = u := by
  change (rawList (encode u)).map (fun _ => ()) = u
  rw [rawList_encode, List.map_map]
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons, ih]

/-- A copy's description. -/
def readDesc : PolyTimeFun Data Desc :=
  (readU.comp treeHead).pair ((readU.comp (treeHead.comp treeTail)).pair
    ((readU.comp (treeHead.comp (treeTail.comp treeTail))).pair
      (readU.comp (treeTail.comp (treeTail.comp treeTail)))))

theorem readDesc_encode (d : Desc) : readDesc (encode d) = d := by
  obtain ⟨a, b, c, e⟩ := d
  simp only [readDesc, pair_apply, comp_apply, encode_prod, treeHead_cons, treeTail_cons,
    readU_encode]

/-! ## The answer program -/

section Answer

def pdI : PolyTimeFun DirectInput Data := fst
def tagI : PolyTimeFun DirectInput Data := fst.comp snd
def kP : PolyTimeFun DirectInput Unary := readU.comp (treeHead.comp pdI)
def mP : PolyTimeFun DirectInput Unary := readU.comp (treeHead.comp (treeTail.comp pdI))
def descsP : PolyTimeFun DirectInput (List Data) :=
  rawListP.comp (treeTail.comp (treeTail.comp pdI))
def descP : PolyTimeFun DirectInput Desc :=
  readDesc.comp ((ArrayProg.getD Data.nil).comp ((readNat.comp (treeHead.comp tagI)).pair descsP))
def τP : PolyTimeFun DirectInput ℕ := readNat.comp (treeTail.comp tagI)

def kindA : PolyTimeFun DirectInput ℕ := fst.comp (snd.comp snd)
def jA : PolyTimeFun DirectInput ℕ := fst.comp (snd.comp (snd.comp snd))
def uA : PolyTimeFun DirectInput BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def yA : PolyTimeFun DirectInput BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

/-- The copy program's input, read off a direct query. -/
def assemble : PolyTimeFun DirectInput Input :=
  kP.pair (descP.pair (τP.pair (mP.pair (kindA.pair (jA.pair (uA.pair yA))))))

/-- **The answer program** of the PCP sampler: the copy program on the copy the type names. -/
def answerProg : PolyTimeFun DirectInput BitStr := copyProg.comp assemble

/-- The dimension program: `(2m' + 6) k` in unary. -/
def dimProg : PolyTimeFun Data Unary :=
  LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((ap₂ append (readU.comp (treeHead.comp treeTail)) (ap₂ append
      (readU.comp (treeHead.comp treeTail)) (const (unary 6)))).pair (readU.comp treeHead))

end Answer

namespace PcpFamily

variable (F : PcpFamily) (n : ℕ)

theorem answerProg_apply (t : PcpTy) (kind j : ℕ) (u y : BitStr) :
    answerProg (F.pd n, encode t, kind, j, u, y) =
      copyAnswer (unary (F.par n).k) (F.desc n t.1) (tyNat t.2) (unary (F.par n).m') kind j u y := by
  obtain ⟨i, τ⟩ := t
  rw [answerProg, comp_apply, ← copyProg_apply]
  congr 1
  have hi : readNat (encode i) = (i : ℕ) := readNat_encode (i : ℕ)
  have hτ : readNat (encode τ) = tyNat τ := readNat_encode (tyNat τ)
  simp only [assemble, pair_apply, kP, mP, descP, descsP, τP, pdI, tagI, kindA, jA, uA, yA,
    comp_apply, fst_apply, snd_apply, pd, encode_prod, treeHead_cons, treeTail_cons,
    readU_encode, ArrayProg.getD_apply, hi, hτ]
  simp only [rawListP, ofEncodeEq_apply, rawList_encode, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, Fin.eta, Option.map_some,
    Option.getD_some, readDesc_encode]

theorem dimProg_pd : (dimProg (F.pd n)).length = pcpDim (F.par n) * (F.par n).k := by
  simp only [dimProg, comp_apply, pair_apply, ap₂_apply, append_apply, const_apply, pd,
    encode_prod, treeHead_cons, treeTail_cons, readU_encode,
    LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary, List.length_append, pcpDim]

theorem le_lt (t : PcpTy) (h : (t.1 : ℕ) < 5) :
    (t.1 : ℕ) * (F.par n).m + (F.par n).m ≤ (F.par n).m' := regs_le (F.par n) ⟨t.1, h⟩

theorem pres_lt (t : PcpTy) (h : (t.1 : ℕ) < 5) :
    Pcp.pres (F.par n) (F.sel n) (F.sel' n) t =
      (regsAt (F.par n) (t.1 * (F.par n).m) (F.par n).m t.1 (F.le_lt n t h)).pres (F.sel n) t.2 := by
  unfold Pcp.pres
  rw [dif_pos h, regs_eq]
  rfl

theorem pres_ge (t : PcpTy) (h : ¬ (t.1 : ℕ) < 5) :
    Pcp.pres (F.par n) (F.sel n) (F.sel' n) t =
      (regsAt (F.par n) 0 (F.par n).m' t.1 (by simp)).pres (F.sel' n) t.2 := by
  unfold Pcp.pres
  rw [dif_neg h, regs6_eq]
  have h5 : t.1 = 5 := Fin.ext (by have := t.1.isLt; simp; omega)
  rw [h5]

theorem desc_lt (c : Fin 6) (h : (c : ℕ) < 5) :
    F.desc n c = (unary (c * (F.par n).m), unary (F.par n).m, unary (F.jm n), unary c) := by
  simp [desc, h]

theorem desc_ge (c : Fin 6) (h : ¬ (c : ℕ) < 5) :
    F.desc n c = (unary 0, unary (F.par n).m', unary (F.jm' n), unary c) := by
  simp [desc, h]

/-- **The marginals**, by the copy the type names. -/
theorem answer_marginal (t : PcpTy) {j : ℕ} (hj : 1 ≤ j) (v : Coord (F.par n) → Fq (F.par n) (F.hk n)) :
    answerProg (F.pd n, encode t, 1, j, flatBits (F.par n) (F.hk n) v, []) =
      flatBits (F.par n) (F.hk n)
        (((Pcp.pres (F.par n) (F.sel n) (F.sel' n) t).truncate j).eval v) := by
  rw [answerProg_apply]
  by_cases h : (t.1 : ℕ) < 5
  · rw [F.pres_lt n t h, F.desc_lt n t.1 h]
    exact copyAnswer_marginal (F.hk n) _ _ _ t.1 (F.sel n) (F.jm_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj v []
  · rw [F.pres_ge n t h, F.desc_ge n t.1 h]
    exact copyAnswer_marginal (F.hk n) _ _ _ t.1 (F.sel' n) (F.jm'_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj v []

/-- **The stage maps**, by the copy the type names. -/
theorem answer_linear (t : PcpTy) {j : ℕ} (hj : 1 ≤ j)
    (u y : Coord (F.par n) → Fq (F.par n) (F.hk n)) :
    answerProg (F.pd n, encode t, 2, j, flatBits (F.par n) (F.hk n) u,
        flatBits (F.par n) (F.hk n) y) =
      flatBits (F.par n) (F.hk n)
        ((Pcp.pres (F.par n) (F.sel n) (F.sel' n) t).mapOfPrefix (j - 1) u y) := by
  rw [answerProg_apply]
  by_cases h : (t.1 : ℕ) < 5
  · rw [F.pres_lt n t h, F.desc_lt n t.1 h]
    exact copyAnswer_linear (F.hk n) _ _ _ t.1 (F.sel n) (F.jm_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u y
  · rw [F.pres_ge n t h, F.desc_ge n t.1 h]
    exact copyAnswer_linear (F.hk n) _ _ _ t.1 (F.sel' n) (F.jm'_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u y

/-- **The factor spaces**, by the copy the type names. -/
theorem answer_factor (t : PcpTy) {j : ℕ} (hj : 1 ≤ j) (u : Coord (F.par n) → Fq (F.par n) (F.hk n)) :
    answerProg (F.pd n, encode t, 3, j, flatBits (F.par n) (F.hk n) u, []) =
      flatInd (F.par n) (F.par n).k
        ((Pcp.pres (F.par n) (F.sel n) (F.sel' n) t).factorOfPrefix (j - 1) u) := by
  rw [answerProg_apply]
  by_cases h : (t.1 : ℕ) < 5
  · rw [F.pres_lt n t h, F.desc_lt n t.1 h]
    exact copyAnswer_factor (F.hk n) _ _ _ t.1 (F.sel n) (F.jm_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u []
  · rw [F.pres_ge n t h, F.desc_ge n t.1 h]
    exact copyAnswer_factor (F.hk n) _ _ _ t.1 (F.sel' n) (F.jm'_le n)
      (powSel_χ _ _ _ _ _ _) (F.par n) _ t.2 hj u []

theorem exists_flatBits_of_toBits {j : ℕ} (t : PcpTy)
    (x : Fin (pcpDim (F.par n) * (F.par n).k) → 𝔽₂) :
    ∃ u, toBits (((F.cl n t).truncate j).eval x) = flatBits (F.par n) (F.hk n) u :=
  exists_flatBits (F.par n) (F.hk n) (length_toBits _)

/-- **The PCP sampler**, directly answered, given a routine computing its parameters. -/
def directSampler (pp : Prog) (hpp : pp.WellScoped 1)
    (hruns : ∀ n, ∃ t, pp.Runs (encode n) (F.pd n) t) : DirectSampler 3 PcpTy where
  parProg := pp
  parProg_closed := hpp
  pd := F.pd
  parProg_runs := hruns
  dim n := pcpDim (F.par n) * (F.par n).k
  cl := F.cl
  cl_exactlyOn n t := pcpCl_exactlyOn _ _ _ _ t
  dimProg := dimProg
  dimProg_eq := F.dimProg_pd
  answer := answerProg
  answer_marginal n t j z hj hz := by
    obtain ⟨v, rfl⟩ := exists_flatBits (F.par n) (F.hk n) hz
    rw [F.answer_marginal n t hj v]
    exact (toBits_eval_truncate_pcpCl _ _ _ _ t j v).symm
  answer_linear n t j u y hj hu hy := by
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨u', hu'⟩ := F.exists_flatBits_of_toBits n (j := j - 1) t x
    obtain ⟨y', rfl⟩ := exists_flatBits (F.par n) (F.hk n) hy
    rw [hu', F.answer_linear n t hj u' y']
    exact (toBits_mapOfPrefix_pcpCl _ _ _ _ t (j - 1) u' y').symm
  answer_factor n t j u hj hu := by
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨u', hu'⟩ := F.exists_flatBits_of_toBits n (j := j - 1) t x
    rw [hu', F.answer_factor n t hj u']
    exact (indicatorBits_factorOfPrefix_pcpCl _ _ _ _ t (j - 1) u').symm

end PcpFamily

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.Tailored.AnswerReduction.SoundCheck -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Soundness of the answer-reduced game: the proof check

The proof check (II:10468, check 4) at the oracle's point question, read on the oracle's
polynomials (II:10697): the outcomes of Alice's polynomial measurement at the oracle whose
evaluations pass the thirteen checks on at most a fraction `m (5 + 6(d + 1)) / q` of the points
(`Dense` fails) weigh at most twice the extraction's error plus the failure at the type pair
`(O, Point), (O, Point)` (`badDense_le`, `sum_badDense_le`). An outcome's evaluations at a point
pass whenever Bob's point answer passes and agrees with them (`sum_ite_read_le`), and the typed
data checks Bob's point answer (`passV_of_arDt`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset MIPRE.CL MIPRE.SAT MIPRE.LIDT

section Defs

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} (L : PcpDims) (hLM : L.m ≤ 2 ^ j)

/-- The oracle's codeword in a slot. -/
def ocs (s : Slot L) : Fin (slotsOf L .oracle).length := ⟨idxO s, idxO_lt s⟩

/-- **The proof check on a tuple of the oracle's values** at the point `u`, for the circuit's
polynomial `Tc`. -/
def PassV (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (u : Fin (2 ^ j) → Fq t ht)
    (v : Fin (slotsOf L .oracle).length → Fq t ht) : Prop :=
  PassesV Tc (fun s => v (ocs L s)) (ptm L hLM u)

open Classical in
/-- **An outcome of the oracle passes the proof check densely**: its evaluations pass at more than
a fraction `m (5 + 6(d + 1)) / q` of the points, the threshold of the PCP's soundness
(`accepts_of_dense`). -/
def Dense (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (f : PolyR t ht j d L .oracle) : Prop :=
  (L.m : ℝ) * chkDeg 5 d / Fintype.card (Fq t ht) <
    ((univ.filter fun u => PassV L hLM Tc u (evalR u f)).card : ℝ) /
      Fintype.card (Fin (2 ^ j) → Fq t ht)

end Defs

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}

/-- **The proof check** of the second answer at the oracle's point question. -/
theorem passV_of_arDt {z : V.Questions n} {x : Fin (2 ^ j) → Fq t ht} {a b : Verifier.Answers B}
    (h : arDt d hM sel L hLM V n Cc hm B (arQr sel _ .oracle (oq V n .oracle z) (.point x))
      (arQr sel _ .oracle (oq V n .oracle z) (.point x)) a b = true) :
    PassV L hLM (circOf L V n Cc hm z) x (pvR t ht j d L .oracle b) := by
  have h6 := (arPred_of_arDt h).2.2.2.2.2 rfl
  rw [ldQ_arQr, rolePart_arQr] at h6
  exact h6

variable (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d) (hP : ArSampler hM sel V n P)

open Classical in
/-- **Where Alice's polynomials fail the proof check**, at one seed: at most the extraction's
error and the failure at the type pair `(O, Point), (O, Point)`. -/
theorem sum_notPass_le (z : V.Questions n) :
    ∑ w : Fin (D j) → Fq t ht, ∑ f, (if ¬PassV L hLM (circOf L V n Cc hm z) ((regs j).ptOf w)
        (evalR ((regs j).ptOf w) f)
        then M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1 else 0)
      ≤ ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map (evalR ((regs j).ptOf w)))
          ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
            (pvR t ht j d L .oracle))
        + ∑ w, edgeFail T ((.oracle, .point), (.oracle, .point)) z w := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  refine (sum_ite_read_le M T.ψ_unit _ _ (evalR ((regs j).ptOf w)) (pvR t ht j d L .oracle)
    (fun v => ¬PassV L hLM (circOf L V n Cc hm z) ((regs j).ptOf w) v)).trans
    (add_le_add le_rfl ?_)
  exact M.sum_ite_bornProb_le_condFail T.ψ_unit
    (fun b => ¬PassV L hLM (circOf L V n Cc hm z) ((regs j).ptOf w) (pvR t ht j d L .oracle b))
    fun a b h hb => hb (passV_of_arDt (x := (regs j).ptOf w) h)

open Classical in
/-- **The oracle outcomes of Alice that pass the proof check sparsely**, at one seed: at most twice
the errors of `sum_notPass_le`, per vector, once the field has `2 m (5 + 6(d + 1))`
elements. -/
theorem badDense_le (hτ : 2 * (L.m * chkDeg 5 d) ≤ Fintype.card (Fq t ht))
    (z : V.Questions n) :
    ∑ f, (if Dense L hLM (circOf L V n Cc hm z) f then 0
        else M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1)
      ≤ 2 / Fintype.card (Fin (D j) → Fq t ht) *
        (∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map (evalR ((regs j).ptOf w)))
          ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
            (pvR t ht j d L .oracle))
        + ∑ w, edgeFail T ((.oracle, .point), (.oracle, .point)) z w) := by
  set G := GA T hL hd .oracle (oq V n .oracle z)
  set Tc : MvPolynomial (Fin L.m) (Fq t ht) := circOf L V n Cc hm z
  have hW0 : (0 : ℝ) < Fintype.card (Fin (D j) → Fq t ht) := by positivity
  have hq0 : (0 : ℝ) < Fintype.card (Fq t ht) := by positivity
  -- an outcome passing sparsely fails at at least half the vectors
  have hhalf : ∀ f : PolyR t ht j d L .oracle, ¬Dense L hLM Tc f →
      (Fintype.card (Fin (D j) → Fq t ht) : ℝ) / 2 ≤ ∑ w : Fin (D j) → Fq t ht,
        (if ¬PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f) then 1 else 0) := by
    intro f hf
    have hc := LIDT.CL.Regs.card_mul_card_points (regs j) (F := Fq t ht)
    have hs := LIDT.CL.Regs.sum_ptOf (regs j)
      (fun u => (if PassV L hLM Tc u (evalR u f) then (1 : ℝ) else 0))
    simp only [Finset.sum_boole] at hs
    have hcompl : ∑ w : Fin (D j) → Fq t ht,
        (if ¬PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f) then (1 : ℝ) else 0)
        = Fintype.card (Fin (D j) → Fq t ht) - ∑ w : Fin (D j) → Fq t ht,
          (if PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f) then 1 else 0) := by
      have e : ∀ w : Fin (D j) → Fq t ht,
          (if ¬PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f) then (1 : ℝ) else 0)
          = 1 - (if PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f)
            then 1 else 0) := fun w => by
        by_cases h : PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f) <;> simp [h]
      simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    rw [hcompl]
    simp only [Finset.sum_boole]
    rw [hs, nsmul_eq_mul]
    have hτ' : (L.m : ℝ) * chkDeg 5 d / Fintype.card (Fq t ht) ≤ 1 / 2 := by
      rw [div_le_iff₀ hq0]
      have : ((2 * (L.m * chkDeg 5 d) : ℕ) : ℝ) ≤ Fintype.card (Fq t ht) := by
        exact_mod_cast hτ
      push_cast at this
      linarith
    have hd' : ((univ.filter fun u => PassV L hLM Tc u (evalR u f)).card : ℝ)
        ≤ Fintype.card (Fin (2 ^ j) → Fq t ht) / 2 := by
      have hP0 : (0 : ℝ) < Fintype.card (Fin (2 ^ j) → Fq t ht) := by positivity
      have := not_lt.mp hf
      rw [div_le_iff₀ hP0] at this
      nlinarith
    have hWc : (Fintype.card (Fin (D j) → Fq t ht) : ℝ) =
        ((Fintype.card (Fq t ht) ^ (Fintype.card (Fin (D j)) - 2 ^ j) : ℕ) : ℝ) *
          Fintype.card (Fin (2 ^ j) → Fq t ht) := by
      rw [← Nat.cast_mul, hc]
    rw [hWc]
    have hm0 : (0 : ℝ) ≤ ((Fintype.card (Fq t ht) ^ (Fintype.card (Fin (D j)) - 2 ^ j) : ℕ) : ℝ) :=
      by positivity
    nlinarith
  have hsum := sum_notPass_le T hL hd z (hLM := hLM) (Cc := Cc) (hm := hm)
  have hswap : ∑ w : Fin (D j) → Fq t ht, ∑ f,
      (if ¬PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f)
        then M.bornProb (G.op f) 1 else 0)
      = ∑ f, M.bornProb (G.op f) 1 * ∑ w : Fin (D j) → Fq t ht,
        (if ¬PassV L hLM Tc ((regs j).ptOf w) (evalR ((regs j).ptOf w) f) then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_ite, mul_one, mul_zero]
  rw [hswap] at hsum
  have hle : (Fintype.card (Fin (D j) → Fq t ht) : ℝ) / 2 *
      ∑ f, (if Dense L hLM Tc f then 0 else M.bornProb (G.op f) 1)
      ≤ ∑ w, M.dis (G.map (evalR ((regs j).ptOf w)))
          ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
            (pvR t ht j d L .oracle))
        + ∑ w, edgeFail T ((.oracle, .point), (.oracle, .point)) z w := by
    refine le_trans ?_ hsum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have hβ := M.bornProb_nonneg (G.op_nonneg f) zero_le_one
    by_cases hg : Dense L hLM Tc f
    · rw [if_pos hg, mul_zero]
      exact mul_nonneg hβ (Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num)
    · rw [if_neg hg, mul_comm]
      exact mul_le_mul_of_nonneg_left (hhalf f hg) hβ
  have hpos : (0 : ℝ) < (Fintype.card (Fin (D j) → Fq t ht) : ℝ) / 2 := by positivity
  rw [← le_div_iff₀' hpos] at hle
  refine hle.trans (le_of_eq ?_)
  field_simp

include hP in
open Classical in
/-- **The oracle outcomes of Alice that pass the proof check sparsely**, averaged over the seeds:
at most twice the extraction's error plus `162` times the typed failure. -/
theorem sum_badDense_le (hτ : 2 * (L.m * chkDeg 5 d) ≤ Fintype.card (Fq t ht)) :
    ∑ z, ∑ f, (if Dense L hLM (circOf L V n Cc hm z) f then 0
        else M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1)
      ≤ Fintype.card (V.Questions n) * (2 * dS t ht j d L .oracle (9 * (1 - T.value))
        + 162 * (1 - T.value)) := by
  have hW0 : (0 : ℝ) < Fintype.card (Fin (D j) → Fq t ht) := by positivity
  have hE2 := sum_dis_GA_MB_le T hL hd hP .oracle
  have hF := sum_edge_le T hP ((.oracle, .point), (.oracle, .point))
  calc _ ≤ ∑ z, 2 / Fintype.card (Fin (D j) → Fq t ht) *
          (∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
              (evalR ((regs j).ptOf w)))
            ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
              (pvR t ht j d L .oracle))
          + ∑ w, edgeFail T ((.oracle, .point), (.oracle, .point)) z w) :=
        Finset.sum_le_sum fun z _ => badDense_le T hL hd hτ z
    _ = 2 / Fintype.card (Fin (D j) → Fq t ht) *
          (∑ z, ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
              (evalR ((regs j).ptOf w)))
            ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
              (pvR t ht j d L .oracle))
          + ∑ z, ∑ w, edgeFail T ((.oracle, .point), (.oracle, .point)) z w) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 / Fintype.card (Fin (D j) → Fq t ht) *
          (Fintype.card (V.Questions n) * (Fintype.card (Fin (D j) → Fq t ht) *
            dS t ht j d L .oracle (9 * (1 - T.value)))
          + 81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
            (1 - T.value)) := by
        gcongr
    _ = _ := by
        field_simp
        ring

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.AnswerReduction.DecideSpec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The answer-reduced decision, on blocks of bits

Piece AR-3e of `planning/answer-reduction.md`: the decision predicate `accepts` of
`MIPRE/Background/AnswerReduction/Predicate`, rewritten as a function of the `k`-bit blocks a
program reads (`verdictB`), with the field arithmetic done by the introspection stage programs:
the line-versus-point check (`FieldLineCheck.lineCheckProg`), the seed selector, and the line
representatives the sampler's third stage already uses.

* **The low-degree subtests** (`ldB`): of the seeded test's decision, only a point question
  against a line question of the same copy is ever checked, and there it is the line-versus-point
  check on the line the question describes (`ldB_aline`, `ldB_dline`).
* **The five steps** (`sideB`) are organised by what each type pair asks for: at most one
  comparison of two answer blocks (`eqPlan`), one low-degree subtest (`ldPlan`) and one game check
  (`chkPlan`), which are functions of the types alone. `sideB_eq` is `side`.
* **The predicate** (`verdictB_eq`) is the typed predicate `typedPred`, the answers parsed into
  blocks (`parseB`) and the questions' PCP halves split into their three runs.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL SAT Pcp Cost StageProg Introspection.FieldLineCheck
  Introspection.FieldQuestionProgram Introspection.SeedProgram LIDT LIDT.CL

/-! ## Lists of blocks -/

/-- A list cut into `n` consecutive runs of `w` elements. -/
def chunks {α : Type*} (w : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | n + 1, l => l.take w :: chunks w n (l.drop w)

theorem chunks_eq {α : Type*} (w : ℕ) : ∀ (n : ℕ) (l : List α),
    chunks w n l = List.ofFn fun c : Fin n => (l.drop (c * w)).take w
  | 0, _ => rfl
  | n + 1, l => by
    rw [chunks, chunks_eq w n, List.ofFn_succ]
    congr 1
    · simp
    · congr 1
      funext c
      simp only [Fin.val_succ, List.drop_drop, Nat.succ_mul]
      rw [Nat.add_comm w]

theorem chunks_ofFn {α : Type*} (w n : ℕ) (g : Fin n → Fin w → α) :
    chunks w n (List.ofFn fun r : Fin (n * w) => g (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm r).2) = List.ofFn fun c => List.ofFn (g c) := by
  rw [chunks_eq]
  apply congrArg List.ofFn
  funext c
  have hc : (c : ℕ) * w + w ≤ n * w := by
    have := c.isLt
    nlinarith
  apply List.ext_getElem
  · simp; omega
  · intro j h₁ h₂
    simp only [List.length_ofFn] at h₂
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hw : 0 < w := by omega
    congr 1
    · apply Fin.ext
      simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h₂, zero_add]
    · apply Fin.ext
      simp only [finProdFinEquiv_symm_apply, Fin.coe_modNat]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂]

/-! ## The line-versus-point check -/

section Line

variable {k : ℕ} (hk : 1 ≤ k)

local notation "E" => shoupBinField k hk

/-- **The line-versus-point check on blocks**: every codeword's polynomial, evaluated at the
point's parameter on the line, gives the point's value. -/
def lvpB (kU : Unary) (base dir pt : List BitStr) (polys : List (List BitStr))
    (vals : List BitStr) : Bool :=
  (polys.zip vals).all fun fa => lineCheckProg ((kU, base, dir, pt), fa.1, fa.2)

theorem lineParam_eq {m : ℕ} (u₀ w x : Point (E).carrier m) :
    lineParam u₀ w x = parameter u₀ w x := by
  rw [parameter_eq]; rfl

theorem lvpB_eq {m ldc d : ℕ} [NeZero ldc] (u₀ w x : Point (E).carrier m)
    (f : Fin ldc → LinePoly (E).carrier d) (a : Fin ldc → (E).carrier) :
    lvpB (unary k) ((E).vecBits u₀) ((E).vecBits w) ((E).vecBits x)
      (List.ofFn fun j => (E).vecBits (f j)) ((E).vecBits a) = lineVsPoint u₀ w x f a := by
  have hz : (List.ofFn fun j => (E).vecBits (f j)).zip ((E).vecBits a) =
      List.ofFn fun j => ((E).vecBits (f j), (E).toBits (a j)) := by
    apply List.ext_getElem <;> simp [BinField.vecBits]
  rw [lvpB, hz, lineVsPoint]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    lineCheckProg_correct k hk, decide_eq_true_eq, LinePoly.eval, lineParam_eq]
  constructor
  · intro h
    exact ⟨(h 0).1, fun j => (h j).2⟩
  · rintro ⟨h₁, h₂⟩ j
    exact ⟨h₁, h₂ j⟩

end Line

/-! ## The low-degree subtests of a copy -/

/-- The direction of the line a question of test type `τ` describes, from its seed and its
blocks: the selected axis, or the selected diagonal direction. -/
def dirB (kU : Unary) (d : Desc) (τ : ℕ) (s : BitStr) (Y : Blocks) : List BitStr :=
  if τ = 1 then axisDirectionProg ((kU, d.2.2.1, d.2.1), s)
  else selDirL kU d s (sliceL d.1.length d.2.1.length Y.2.1)

/-- **The low-degree subtest of a copy** `d`: the point the question with blocks `X` carries,
against the line of test type `τ` the question with blocks `Y` carries. -/
def ldB (kU : Unary) (d : Desc) (τ : ℕ) (X Y : Blocks) (polys : List (List BitStr))
    (vals : List BitStr) : Bool :=
  let s := seedOf d Y.2.2
  let dir := dirB kU d τ s Y
  lvpB kU (ptMapL kU d τ s dir (sliceL d.1.length d.2.1.length Y.1)) dir
    (sliceL d.1.length d.2.1.length X.1) polys vals

section Copy

variable {k : ℕ} (hk : 1 ≤ k)

local notation "E" => shoupBinField k hk

variable (P : PcpParams)

/-- The three runs of blocks of a vector of `V^pcp`. -/
def blocksV (x : Coord P → (E).carrier) : Blocks :=
  ((E).vecBits (ptOf6 P x), (E).vecBits (dirOf6 P x), (E).vecBits (seedsOf P x))

variable (o sz jw : ℕ) (c : Fin 6) (h : o + sz ≤ P.m') (hjw : jw ≤ k) (hsz2 : sz = 2 ^ jw)
  [NeZero sz] {hsz : sz ∣ Fintype.card (shoupBinField k hk).carrier}
  (S : Sel (shoupBinField k hk).carrier sz hsz)
  (hχ : ∀ a, (S.χ a : ℕ) = (selector (shoupBinField k hk) jw hjw a : ℕ))

local notation "D" => ((unary o, unary sz, unary jw, unary c) : Desc)
local notation "R" => regsAt P o sz c h

omit [NeZero sz] in
theorem seedOf_blocksV (y : Coord P → (E).carrier) :
    seedOf D (blocksV hk P y).2.2 = (E).toBits (y (R).coord) :=
  seedOf_vecBits hk o sz jw c _

omit [NeZero sz] in
theorem pt_blocksV (y : Coord P → (E).carrier) :
    sliceL (unary o).length (unary sz).length (blocksV hk P y).1 = (E).vecBits ((R).ptOf y) := by
  rw [length_unary, length_unary, blocksV, ← vecBits_sliceV hk o sz h]
  rfl

omit [NeZero sz] in
theorem dir_blocksV (y : Coord P → (E).carrier) :
    sliceL (unary o).length (unary sz).length (blocksV hk P y).2.1 =
      (E).vecBits ((R).dirOf y) := by
  rw [length_unary, length_unary, blocksV, ← vecBits_sliceV hk o sz h]
  rfl

include hχ hsz2 in
/-- **The axis-parallel subtest**. -/
theorem ldB_aline {ldc d : ℕ} [NeZero ldc] (xp xq : Coord P → (E).carrier)
    (av : Fin ldc → (E).carrier) (f : Fin ldc → LinePoly (E).carrier d) :
    ldB (unary k) D 1 (blocksV hk P xp) (blocksV hk P xq) (List.ofFn fun j => (E).vecBits (f j))
      ((E).vecBits av) =
    LIDT.CL.accepts hsz (((R).sampleOf S .point xp).question hsz .point)
      (((R).sampleOf S .aline xq).question hsz .aline) (.values av) (.apolys f) := by
  subst hsz2
  simp only [ldB, dirB, if_true, seedOf_blocksV hk P o (2 ^ jw) jw c h]
  rw [axisDirectionProg_correct k hk jw hjw, pt_blocksV hk P o (2 ^ jw) c h,
    pt_blocksV hk P o (2 ^ jw) c h]
  have hs : ∀ a, (Pi.single (selector (E) jw hjw a) 1 : Fin (2 ^ jw) → (E).carrier) =
      Pi.single (S.χ a) 1 := fun a => congrArg (Pi.single · 1) (Fin.ext (hχ a).symm)
  rw [hs]
  have hmap := ptMapL_vecBits hk o (2 ^ jw) jw c S hjw hχ .aline
  simp only [tyNat] at hmap
  rw [hmap, lvpB_eq hk]
  simp only [LIDT.CL.accepts, Sample.question, Regs.sampleOf, Question.fmtOk, subtests,
    Bool.true_and, S.chi_π]
  rfl

include hχ in
/-- **The diagonal subtest**. -/
theorem ldB_dline {ldc d : ℕ} [NeZero ldc] (xp xq : Coord P → (E).carrier)
    (av : Fin ldc → (E).carrier) (f : Fin ldc → LinePoly (E).carrier (sz * d)) :
    ldB (unary k) D 2 (blocksV hk P xp) (blocksV hk P xq) (List.ofFn fun j => (E).vecBits (f j))
      ((E).vecBits av) =
    LIDT.CL.accepts hsz (((R).sampleOf S .point xp).question hsz .point)
      (((R).sampleOf S .dline xq).question hsz .dline) (.values av) (.dpolys f) := by
  simp only [ldB, dirB, show (2 : ℕ) ≠ 1 by decide, if_false, seedOf_blocksV hk P o sz jw c h]
  rw [dir_blocksV hk P o sz c h, pt_blocksV hk P o sz c h, pt_blocksV hk P o sz c h,
    selDirL_vecBits hk o sz jw c S hjw hχ]
  have hmap := ptMapL_vecBits hk o sz jw c S hjw hχ .dline
  simp only [tyNat] at hmap
  rw [hmap, lvpB_eq hk]
  simp only [LIDT.CL.accepts, Sample.question, Regs.sampleOf, Question.fmtOk, subtests,
    Bool.true_and, S.chi_π]
  rfl

end Copy

/-! ## Answers as blocks -/

section Answers

variable {k : ℕ} (hk : 1 ≤ k) {P : PcpParams}

local notation "E" => shoupBinField k hk

/-- The blocks of an answer: its elements' bits. -/
def ansB (u : Ans P (shoupBinField k hk).carrier) : List BitStr := (elems (E) u).map (E).toBits

theorem ofFn_getD (l : List (E).carrier) {N : ℕ} (hN : l.length = N) :
    List.ofFn (fun r : Fin N => l.getD r 0) = l := by
  subst hN
  apply List.ext_getElem
  · simp
  · intro j _ h
    simp [List.getD_eq_getElem?_getD]

theorem elems_ofElems (t : PcpTy) (l : List (E).carrier) (hl : l.length = cnt P t) :
    elems (E) (ofElems (P := P) (E) t l) = l := by
  obtain ⟨i, τ⟩ := t
  unfold cnt at hl
  unfold ofElems
  split_ifs at hl ⊢ with hi
  · cases τ
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      rfl
    · exact ofFn_getD hk l hl
    · exact ofFn_getD hk l hl
  · cases τ
    · exact ofFn_getD hk l hl
    · change List.ofFn (fun r => l.getD (finProdFinEquiv (finProdFinEquiv.symm r)) 0) = l
      simp only [Equiv.apply_symm_apply]
      exact ofFn_getD hk l hl
    · change List.ofFn (fun r => l.getD (finProdFinEquiv (finProdFinEquiv.symm r)) 0) = l
      simp only [Equiv.apply_symm_apply]
      exact ofFn_getD hk l hl

theorem ansB_injective {t : PcpTy} {u v : Ans P (E).carrier} (hu : ansFmt t u = true)
    (hv : ansFmt t v = true) (h : ansB hk u = ansB hk v) : u = v := by
  rw [← ofElems_elems (E) hu, ← ofElems_elems (E) hv]
  congr 1
  have := congrArg (List.map (E).ofBits) h
  simpa only [ansB, List.map_map, Function.comp_def, (E).ofBits_toBits, List.map_id'] using this

theorem ansB_ofElems (t : PcpTy) (bs : List BitStr) (hl : bs.length = cnt P t)
    (hw : ∀ b ∈ bs, b.length = k) :
    ansB hk (ofElems (P := P) (E) t (bs.map (E).ofBits)) = bs := by
  rw [ansB, elems_ofElems hk t _ (by simp [hl]), List.map_map]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro b hb
  exact shoupBinField_toBits_ofBits k hk b (hw b hb)

/-- A point answer of the first five copies is one block. -/
theorem ansB_val1 {i : Fin 6} (hi : (i : ℕ) < 5) {u : Ans P (E).carrier}
    (hu : ansFmt (i, .point) u = true) :
    ∃ av : Fin 1 → (E).carrier, u = .inl (.values av) ∧ ansB hk u = (E).vecBits av ∧
      val1 u = av 0 := by
  rcases u with (av | f | f) | (av | f | f) <;>
    simp [ansFmt, tyFmt, hi] at hu <;> try omega
  refine ⟨av, rfl, ?_, rfl⟩
  simp [ansB, elems, BinField.vecBits]

/-- A point answer of the sixth copy is its `m' + 6` blocks. -/
theorem ansB_val6 {i : Fin 6} (hi : (i : ℕ) = 5) {u : Ans P (E).carrier}
    (hu : ansFmt (i, .point) u = true) :
    ∃ av : Fin (P.m' + 6) → (E).carrier, u = .inr (.values av) ∧ ansB hk u = (E).vecBits av ∧
      vals6 u = av ∧ ∀ j, val6 j u = av j := by
  rcases u with (av | f | f) | (av | f | f) <;>
    simp [ansFmt, tyFmt, hi] at hu
  refine ⟨av, rfl, ?_, rfl, fun _ => rfl⟩
  simp [ansB, elems, BinField.vecBits]

theorem getD_vecBits {N : ℕ} (v : Fin N → (E).carrier) (j : Fin N) :
    ((E).vecBits v).getD j [] = (E).toBits (v j) := by
  simp [BinField.vecBits, List.getD_eq_getElem?_getD]

theorem getD_vecBits' {N : ℕ} (v : Fin N → (E).carrier) (j : ℕ) (hj : j < N) :
    ((E).vecBits v).getD j [] = (E).toBits (v ⟨j, hj⟩) :=
  getD_vecBits hk v ⟨j, hj⟩

theorem toBits_injective : Function.Injective (E).toBits := fun a b h => by
  simpa only [(E).ofBits_toBits] using congrArg (E).ofBits h

end Answers

/-! ## The atoms of the five steps, for a family -/

section Atoms

variable (F : PcpFamily) (n : ℕ)


/-- The number of coefficients of a polynomial of the sixth copy's line answers. -/
def width (m' : ℕ) (τ : LIDT.CL.Ty) : ℕ := if τ = .aline then dPcp + 1 else m' * dPcp + 1

theorem atom_val6_val1 {i i' : Fin 6} (hi : (i : ℕ) = 5) (hi' : (i' : ℕ) < 5)
    {u v : Ans (F.par n) (fld (F.par n) (F.hk n)).carrier} (hu : ansFmt (i, .point) u = true)
    (hv : ansFmt (i', .point) v = true) (j : Fin ((F.par n).m' + 6)) :
    decide (val6 j u = val1 v) = decide ((ansB (F.hk n) u).getD j [] = (ansB (F.hk n) v).getD 0 []) := by
  obtain ⟨av, -, hua, -, hv6⟩ := ansB_val6 (F.hk n) hi hu
  obtain ⟨bv, -, hvb, hv1⟩ := ansB_val1 (F.hk n) hi' hv
  rw [hua, hvb, hv6, hv1, getD_vecBits (F.hk n) av j, getD_vecBits' (F.hk n) bv 0 one_pos]
  simp only [(toBits_injective (F.hk n)).eq_iff]
  rfl

theorem atom_val1_val6 {i i' : Fin 6} (hi : (i : ℕ) < 5) (hi' : (i' : ℕ) = 5)
    {u v : Ans (F.par n) (fld (F.par n) (F.hk n)).carrier} (hu : ansFmt (i, .point) u = true)
    (hv : ansFmt (i', .point) v = true) (j : Fin ((F.par n).m' + 6)) :
    decide (val1 u = val6 j v) = decide ((ansB (F.hk n) u).getD 0 [] = (ansB (F.hk n) v).getD j []) := by
  obtain ⟨av, -, hua, hu1⟩ := ansB_val1 (F.hk n) hi hu
  obtain ⟨bv, -, hvb, -, hv6⟩ := ansB_val6 (F.hk n) hi' hv
  rw [hua, hvb, hv6, hu1, getD_vecBits' (F.hk n) av 0 one_pos, getD_vecBits (F.hk n) bv j]
  simp only [(toBits_injective (F.hk n)).eq_iff]
  rfl

theorem ofFn_one_vecBits {N : ℕ} (g : Fin 1 → Fin N → (fld (F.par n) (F.hk n)).carrier) :
    [(fld (F.par n) (F.hk n)).vecBits (g 0)] = List.ofFn fun j => (fld (F.par n) (F.hk n)).vecBits (g j) := by
  simp [List.ofFn_succ]

/-- **The low-degree subtest of a copy `c ≤ 5`**, on blocks. -/
theorem atom_ld1 (c : Fin 5) {τ' : LIDT.CL.Ty} (hτ' : τ' ≠ .point) {u v : Ans (F.par n) (fld (F.par n) (F.hk n)).carrier}
    (hu : ansFmt (c.castSucc, .point) u = true) (hv : ansFmt (c.castSucc, τ') v = true)
    (x y : Coord (F.par n) → (fld (F.par n) (F.hk n)).carrier) :
    LIDT.CL.accepts (pow_dvd_card _ _ _ _ (F.m_eq n) (F.jm_le n))
      (q1 (F.sel n) c .point x) (q1 (F.sel n) c τ' y) (ans1 u) (ans1 v) =
      ldB (unary (F.par n).k) (F.desc n c.castSucc) (tyNat τ') (blocksV (F.hk n) (F.par n) x) (blocksV (F.hk n) (F.par n) y)
        [ansB (F.hk n) v] (ansB (F.hk n) u) := by
  have hc : ((c.castSucc : Fin 6) : ℕ) < 5 := c.isLt
  obtain ⟨av, rfl, hua, -⟩ := ansB_val1 (F.hk n) hc hu
  rw [hua, F.desc_lt n _ hc]
  simp only [q1, regs_eq, Fin.val_castSucc, ans1]
  cases τ' with
  | point => exact absurd rfl hτ'
  | aline =>
    rcases v with (bv | f | f) | (bv | f | f) <;> simp [ansFmt, tyFmt] at hv <;>
      (try (have := c.isLt; omega))
    have hvb : ansB (F.hk n) (.inl (.apolys f) : Ans (F.par n) (fld (F.par n) (F.hk n)).carrier) = (fld (F.par n) (F.hk n)).vecBits (f 0) := by
      simp [ansB, elems, BinField.vecBits]
    rw [hvb, ofFn_one_vecBits]
    exact (ldB_aline (F.hk n) (F.par n) _ _ _ _ _ (F.jm_le n) (F.m_eq n) (F.sel n)
      (powSel_χ _ _ _ _ _ _) x y av f).symm
  | dline =>
    rcases v with (bv | f | f) | (bv | f | f) <;> simp [ansFmt, tyFmt] at hv <;>
      (try (have := c.isLt; omega))
    have hvb : ansB (F.hk n) (.inl (.dpolys f) : Ans (F.par n) (fld (F.par n) (F.hk n)).carrier) = (fld (F.par n) (F.hk n)).vecBits (f 0) := by
      simp [ansB, elems, BinField.vecBits]
    rw [hvb, ofFn_one_vecBits]
    exact (ldB_dline (F.hk n) (F.par n) _ _ _ _ _ (F.jm_le n) (F.sel n)
      (powSel_χ _ _ _ _ _ _) x y av f).symm

/-- **The low-degree subtest of the sixth copy**, on blocks. -/
theorem atom_ld6 {i : Fin 6} (hi : (i : ℕ) = 5) {τ' : LIDT.CL.Ty} (hτ' : τ' ≠ .point)
    {u v : Ans (F.par n) (fld (F.par n) (F.hk n)).carrier} (hu : ansFmt (i, .point) u = true)
    (hv : ansFmt (i, τ') v = true) (x y : Coord (F.par n) → (fld (F.par n) (F.hk n)).carrier) :
    LIDT.CL.accepts (pow_dvd_card _ _ _ _ (F.m'_eq n) (F.jm'_le n))
      (q6 (F.sel' n) .point x) (q6 (F.sel' n) τ' y) (ans6 u) (ans6 v) =
      ldB (unary (F.par n).k) (F.desc n 5) (tyNat τ') (blocksV (F.hk n) (F.par n) x) (blocksV (F.hk n) (F.par n) y)
        (chunks (width (F.par n).m' τ') ((F.par n).m' + 6) (ansB (F.hk n) v)) (ansB (F.hk n) u) := by
  obtain ⟨av, rfl, hua, -, -⟩ := ansB_val6 (F.hk n) hi hu
  rw [hua, F.desc_ge n 5 (by decide)]
  simp only [q6, regs6_eq, ans6]
  cases τ' with
  | point => exact absurd rfl hτ'
  | aline =>
    rcases v with (bv | f | f) | (bv | f | f) <;> simp [ansFmt, tyFmt, hi] at hv
    have hvb : chunks (width (F.par n).m' .aline) ((F.par n).m' + 6) (ansB (F.hk n) (.inr (.apolys f) :
        Ans (F.par n) (fld (F.par n) (F.hk n)).carrier)) = List.ofFn fun c => (fld (F.par n) (F.hk n)).vecBits (f c) := by
      simp only [ansB, elems, List.map_ofFn, width, if_true, Function.comp_def]
      simpa only [BinField.vecBits, List.map_ofFn, Function.comp_def] using
        chunks_ofFn _ _ fun c j => (fld (F.par n) (F.hk n)).toBits (f c j)
    rw [hvb]
    exact (ldB_aline (F.hk n) (F.par n) _ _ _ _ _ (F.jm'_le n) (F.m'_eq n) (F.sel' n)
      (powSel_χ _ _ _ _ _ _) x y av f).symm
  | dline =>
    rcases v with (bv | f | f) | (bv | f | f) <;> simp [ansFmt, tyFmt, hi] at hv
    have hvb : chunks (width (F.par n).m' .dline) ((F.par n).m' + 6) (ansB (F.hk n) (.inr (.dpolys f) :
        Ans (F.par n) (fld (F.par n) (F.hk n)).carrier)) = List.ofFn fun c => (fld (F.par n) (F.hk n)).vecBits (f c) := by
      simp only [ansB, elems, List.map_ofFn, width, reduceCtorEq, if_false, Function.comp_def]
      simpa only [BinField.vecBits, List.map_ofFn, Function.comp_def] using
        chunks_ofFn _ _ fun c j => (fld (F.par n) (F.hk n)).toBits (f c j)
    rw [hvb]
    exact (ldB_dline (F.hk n) (F.par n) _ _ _ _ _ (F.jm'_le n) (F.sel' n)
      (powSel_χ _ _ _ _ _ _) x y av f).symm

end Atoms

/-! ## The five steps, planned by the types -/

/-- The comparison of two answer blocks a type pair asks for: step 2, an oracle's `Point_6`
component against an isolated player's `Point_v`, or step 4, a copy's point against the
oracle's `Point_6` component. -/
def eqPlan (p q : ArTy) : Option (ℕ × ℕ) :=
  match p.1, q.1 with
  | .oracle, .alice =>
    if (p.2.1 : ℕ) = 5 ∧ p.2.2 = .point ∧ (q.2.1 : ℕ) = 0 ∧ q.2.2 = .point then some (0, 0)
    else none
  | .oracle, .bob =>
    if (p.2.1 : ℕ) = 5 ∧ p.2.2 = .point ∧ (q.2.1 : ℕ) = 1 ∧ q.2.2 = .point then some (1, 0)
    else none
  | .oracle, .oracle =>
    if 2 ≤ (p.2.1 : ℕ) ∧ (p.2.1 : ℕ) < 5 ∧ p.2.2 = .point ∧ (q.2.1 : ℕ) = 5 ∧ q.2.2 = .point then
      some (0, p.2.1)
    else none
  | _, _ => none

/-- The low-degree subtest a type pair asks for: the copy, and whether the line answers carry
`m' + 6` codewords (the sixth copy). -/
def ldPlan (p q : ArTy) : Option (ℕ × Bool) :=
  match p.1, q.1 with
  | .alice, .alice =>
    if (p.2.1 : ℕ) = 0 ∧ (q.2.1 : ℕ) = 0 ∧ p.2.2 = .point ∧ q.2.2 ≠ .point then some (0, false)
    else none
  | .bob, .bob =>
    if (p.2.1 : ℕ) = 1 ∧ (q.2.1 : ℕ) = 1 ∧ p.2.2 = .point ∧ q.2.2 ≠ .point then some (1, false)
    else none
  | .oracle, .oracle =>
    if 2 ≤ (p.2.1 : ℕ) ∧ (p.2.1 : ℕ) < 5 ∧ q.2.1 = p.2.1 ∧ p.2.2 = .point ∧ q.2.2 ≠ .point then
      some (p.2.1, false)
    else if (p.2.1 : ℕ) = 5 ∧ (q.2.1 : ℕ) = 5 ∧ p.2.2 = .point ∧ q.2.2 ≠ .point then
      some (5, true)
    else none
  | _, _ => none

/-- Whether a type asks for the game check: an oracle's `Point_6`. -/
def chkPlan (p : ArTy) : Bool := decide (p.1 = .oracle ∧ (p.2.1 : ℕ) = 5 ∧ p.2.2 = .point)

/-- **One side of the five steps, on blocks**, as its type pair plans it. `chk` is the game
check's verdict. -/
def sideB (kU m'U : Unary) (descs : List Desc) (chk : Bool) (p q : ArTy) (X Y : Blocks)
    (A B : List BitStr) : Bool :=
  (match eqPlan p q with
    | some (α, β) => decide (A.getD α [] = B.getD β [])
    | none => true) &&
  (match ldPlan p q with
    | some (c, ch) => ldB kU (descs.getD c default) (tyNat q.2.2) X Y
        (if ch then chunks (width m'U.length q.2.2) (m'U.length + 6) B else [B]) A
    | none => true) &&
  (!chkPlan p || chk)

section SideEq

theorem chk_eq {C : Prop} [Decidable C] {chk c : Bool} (h : C → chk = c) :
    (!decide C || chk) = (if C then c else true) := by
  by_cases hC : C <;> simp [hC, h]

variable (F : PcpFamily) (n : ℕ) {X : Type*}
  (check : X → (Fin (F.par n).m' → Fq (F.par n) (F.hk n)) →
    (Fin ((F.par n).m' + 6) → Fq (F.par n) (F.hk n)) → Bool)

theorem getD_desc (c : Fin 6) : (List.ofFn (F.desc n)).getD c default = F.desc n c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem sideB_eq (p q : Q (F.par n) (Fq (F.par n) (F.hk n)) X)
    (u v : Ans (F.par n) (Fq (F.par n) (F.hk n)))
    (hu : ansFmt p.1.2 u = true) (hv : ansFmt q.1.2 v = true) (chk : Bool)
    (hchk : chkPlan p.1 = true → chk = check p.2.1 ((regs6 (F.par n)).ptOf p.2.2) (vals6 u)) :
    sideB (unary (F.par n).k) (unary (F.par n).m') (List.ofFn (F.desc n)) chk p.1 q.1
        (blocksV (F.hk n) (F.par n) p.2.2) (blocksV (F.hk n) (F.par n) q.2.2)
        (ansB (F.hk n) u) (ansB (F.hk n) v) =
      side (F.sel n) (F.sel' n) check p q u v := by
  obtain ⟨⟨r, i, τ⟩, x, xv⟩ := p
  obtain ⟨⟨r', i', τ'⟩, y, yv⟩ := q
  simp only at hu hv hchk ⊢
  have hchk' := fun h => hchk (by simpa [chkPlan] using h)
  cases r <;> cases r' <;> simp only [sideB, side, eqPlan, ldPlan, chkPlan, roleIdx] at hchk' ⊢ <;>
    simp only [reduceCtorEq, and_false, false_and, if_false, true_and, and_true, if_true,
      Bool.true_and, Bool.and_true, Fin.val_zero, Fin.val_one, Fin.isValue,
      decide_false, Bool.not_false, Bool.true_or, zero_ne_one, one_ne_zero, and_self,
      IsEmpty.forall_iff] at hchk' ⊢
  · -- two oracles
    rw [chk_eq hchk']
    have hassoc : ∀ a b c d : Bool, (a && b && c && d) = (a && (b && c) && d) := by decide
    conv_rhs => rw [hassoc]
    congr 2
    · split_ifs with hC
      · obtain ⟨-, hi5, rfl, hi', rfl⟩ := hC
        exact (atom_val1_val6 F n hi5 hi' hu hv ⟨i, by omega⟩).symm
      · rfl
    · split_ifs with hB hC hC
      · exact absurd hC.1 (by omega)
      · obtain ⟨-, hi5, hii, rfl, hτ'⟩ := hB
        rw [hii] at hv
        have hi : i = (⟨i, hi5⟩ : Fin 5).castSucc := Fin.ext rfl
        rw [hi] at hu hv
        have := atom_ld1 F n ⟨i, hi5⟩ hτ' hu hv xv yv
        simp only [Bool.and_true, if_false, Bool.false_eq_true]
        rw [this, ← hi, getD_desc]
      · obtain ⟨hi5, hi5', rfl, hτ'⟩ := hC
        have hii : i' = i := Fin.ext (by omega)
        subst hii
        have := atom_ld6 F n hi5 hτ' hu hv xv yv
        simp only [Bool.true_and, if_true]
        rw [this, length_unary]
        exact congrArg (fun d => ldB _ d _ _ _ _ _) (getD_desc F n 5)
      · rfl
  · -- the oracle against Alice
    rw [chk_eq hchk']
    congr 1
    split_ifs with hC
    · obtain ⟨hi5, rfl, hi', rfl⟩ := hC
      exact (atom_val6_val1 F n hi5 (by omega) hu hv ⟨0, by omega⟩).symm
    · rfl
  · -- the oracle against Bob
    rw [chk_eq hchk']
    congr 1
    split_ifs with hC
    · obtain ⟨hi5, rfl, hi', rfl⟩ := hC
      exact (atom_val6_val1 F n hi5 (by omega) hu hv ⟨1, by omega⟩).symm
    · rfl
  · -- Alice against Alice
    split_ifs with hC
    · obtain ⟨hi, hi', rfl, hτ'⟩ := hC
      have e : i = (0 : Fin 5).castSucc := Fin.ext hi
      have e' : i' = (0 : Fin 5).castSucc := Fin.ext hi'
      subst e e'
      rw [atom_ld1 F n 0 hτ' hu hv xv yv]
      simp [List.getD_eq_getElem?_getD]
    · rfl
  · -- Bob against Bob
    split_ifs with hC
    · obtain ⟨hi, hi', rfl, hτ'⟩ := hC
      have e : i = (1 : Fin 5).castSucc := Fin.ext hi
      have e' : i' = (1 : Fin 5).castSucc := Fin.ext hi'
      subst e e'
      rw [atom_ld1 F n 1 hτ' hu hv xv yv]
      simp [List.getD_eq_getElem?_getD]
    · rfl

end SideEq

/-! ## Parsing, and the predicate -/

/-- The number of field elements of an answer of the type `t`, from `m` and `m'` (`cnt`). -/
def cntB (m m' : ℕ) (t : PcpTy) : ℕ :=
  if (t.1 : ℕ) < 5 then
    match t.2 with
    | .point => 1
    | .aline => dPcp + 1
    | .dline => m * dPcp + 1
  else
    match t.2 with
    | .point => m' + 6
    | .aline => (m' + 6) * (dPcp + 1)
    | .dline => (m' + 6) * (m' * dPcp + 1)

theorem cnt_eq (P : PcpParams) (t : PcpTy) : cnt P t = cntB P.m P.m' t := rfl

/-- **The bounded parse into blocks**: a serialized list of `c` blocks of `k` bits. -/
def parseB (k c : ℕ) (s : BitStr) : Option (List BitStr) :=
  match (decode (Data.parse s) : Option (List BitStr)) with
  | some bs => if bs.length = c ∧ ∀ b ∈ bs, b.length = k then some bs else none
  | none => none

theorem parse_eq {k : ℕ} (E : BinField k) {P : PcpParams} (t : PcpTy) (s : BitStr) :
    parse (P := P) E t s = (parseB k (cnt P t) s).map fun bs => ofElems E t (bs.map E.ofBits) := by
  unfold parse parseB
  rcases (decode (Data.parse s) : Option (List BitStr)) with _ | bs
  · rfl
  · dsimp only
    split_ifs <;> rfl

theorem parseB_spec {k c : ℕ} {s : BitStr} {bs : List BitStr} (h : parseB k c s = some bs) :
    bs.length = c ∧ ∀ b ∈ bs, b.length = k := by
  unfold parseB at h
  split at h
  · split_ifs at h with hc
    cases h
    exact hc
  · cases h

/-- **The answer-reduced predicate on blocks**: the equal-type check and both sides. -/
def acceptsB (kU m'U : Unary) (descs : List Desc) (chkP chkQ : Bool) (p q : ArTy)
    (X Y : Blocks) (A B : List BitStr) : Bool :=
  (if p = q then decide (A = B) else true) &&
  sideB kU m'U descs chkP p q X Y A B && sideB kU m'U descs chkQ q p Y X B A

/-- **The typed predicate on bits**: parse both answers into blocks, then decide. -/
def verdictB (kU m'U : Unary) (descs : List Desc) (chkP chkQ : Bool) (p q : ArTy)
    (X Y : Blocks) (a b : BitStr) : Bool :=
  match parseB kU.length (cntB (descs.getD 0 default).2.1.length m'U.length p.2) a,
      parseB kU.length (cntB (descs.getD 0 default).2.1.length m'U.length q.2) b with
  | some A, some B => acceptsB kU m'U descs chkP chkQ p q X Y A B
  | _, _ => false

section VerdictEq

variable (F : PcpFamily) (n : ℕ) {X : Type*}
  (check : X → (Fin (F.par n).m' → Fq (F.par n) (F.hk n)) →
    (Fin ((F.par n).m' + 6) → Fq (F.par n) (F.hk n)) → Bool)

theorem desc_zero_sz : ((List.ofFn (F.desc n)).getD 0 default).2.1.length = (F.par n).m := by
  rw [show (0 : ℕ) = ((0 : Fin 6) : ℕ) from rfl, getD_desc, F.desc_lt n 0 (by decide)]
  exact length_unary _

/-- **The typed predicate is the predicate on bits**: for questions whose PCP halves have the
blocks `blocksV`, and game-check verdicts `chkP`, `chkQ` that are the game check wherever a type
asks for it. -/
theorem verdictB_eq (p q : Q (F.par n) (Fq (F.par n) (F.hk n)) X) (a b : BitStr)
    (chkP chkQ : Bool)
    (hP : ∀ u, parse (fld (F.par n) (F.hk n)) p.1.2 a = some u → chkPlan p.1 = true →
      chkP = check p.2.1 ((regs6 (F.par n)).ptOf p.2.2) (vals6 u))
    (hQ : ∀ v, parse (fld (F.par n) (F.hk n)) q.1.2 b = some v → chkPlan q.1 = true →
      chkQ = check q.2.1 ((regs6 (F.par n)).ptOf q.2.2) (vals6 v)) :
    verdictB (unary (F.par n).k) (unary (F.par n).m') (List.ofFn (F.desc n)) chkP chkQ p.1 q.1
        (blocksV (F.hk n) (F.par n) p.2.2) (blocksV (F.hk n) (F.par n) q.2.2) a b =
      match parse (fld (F.par n) (F.hk n)) p.1.2 a, parse (fld (F.par n) (F.hk n)) q.1.2 b with
      | some u, some v => accepts (F.sel n) (F.sel' n) check p q u v
      | _, _ => false := by
  simp only [verdictB, desc_zero_sz, length_unary, ← cnt_eq, parse_eq]
  rcases hA : parseB (F.par n).k (cnt (F.par n) p.1.2) a with _ | A <;>
    rcases hB : parseB (F.par n).k (cnt (F.par n) q.1.2) b with _ | B <;>
    simp only [Option.map_none, Option.map_some]
  obtain ⟨hAl, hAw⟩ := parseB_spec hA
  obtain ⟨hBl, hBw⟩ := parseB_spec hB
  set u := ofElems (P := F.par n) (fld (F.par n) (F.hk n)) p.1.2
    (A.map (fld (F.par n) (F.hk n)).ofBits)
  set v := ofElems (P := F.par n) (fld (F.par n) (F.hk n)) q.1.2
    (B.map (fld (F.par n) (F.hk n)).ofBits)
  have hpu : parse (fld (F.par n) (F.hk n)) p.1.2 a = some u := by rw [parse_eq, hA]; rfl
  have hqv : parse (fld (F.par n) (F.hk n)) q.1.2 b = some v := by rw [parse_eq, hB]; rfl
  have hu := ansFmt_of_parse _ hpu
  have hv := ansFmt_of_parse _ hqv
  have hAu : ansB (F.hk n) u = A := ansB_ofElems (F.hk n) _ A hAl hAw
  have hBv : ansB (F.hk n) v = B := ansB_ofElems (F.hk n) _ B hBl hBw
  rw [← hAu, ← hBv, acceptsB, accepts, hu, hv, Bool.true_and, Bool.true_and,
    sideB_eq F n check p q u v hu hv chkP (hP u hpu),
    sideB_eq F n check q p v u hv hu chkQ (hQ v hqv)]
  congr 2
  split_ifs with he
  · have he' : p.1.2 = q.1.2 := congrArg Prod.snd he
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact ansB_injective (F.hk n) hu (he' ▸ hv) h
    · intro h
      rw [h]
  · rfl

end VerdictEq

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.Tailored.AnswerReduction.SoundDecoded -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Soundness of the answer-reduced game: the decoded strategy

The last step of the soundness of `𝔄𝔫𝔰ℜ𝔢𝔡` (II:10689–10741): a strategy for the typed
oracularized game of the input (`oGameT`), on the state of the strategy `T` for the answer-reduced
typed game. An oracle measures its polynomial measurement and answers the pair of answers its
polynomials in the two roles' slots decode to (`decO`); an isolated role measures its own and
answers what its polynomials decode to (`decR`). The decoding of two polynomials is the table of
the readable one on the Boolean cube, cut to the question's readable length, then the linear
one's (`decStr`): exactly the answers the PCP's soundness produces (`accepts_of_dense`).

* An oracle's decoded pair is accepted by the input whenever its polynomials are block-local and
  pass the proof check densely (`accepts_decO`): they are then a PCP of individual degree `d`
  (`Pcp.ofPolys`, `vars_toMv_subset`) whose values are their evaluations, passing the thirteen
  checks on a set of density more than `m (5 + 6(d + 1)) / q` (a fibre count from `F^M` to
  `F^m`).
* Each of the nine ordered pairs of roles fails at most an oracle's game check plus the
  disagreement of the polynomials the two answers decode from (`condFail_OO_le`,
  `condFail_Or_le`, ...), and in all the decoded strategy fails at most `errAR` of the typed
  failure (`one_sub_value_decoded_le`), by `SoundIndiff`, `SoundCheck`, `SoundPoly` and the
  extraction.

The decoded measurements are coarse-grainings of the projective polynomial measurements, so the
decoded strategy is a projective strategy in the same model, and no dilation is needed.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset Cost MIPRE.CL MIPRE.SAT MIPRE.LIDT

/-! ## Block-local polynomials -/

/-- **A coefficient vector vanishing off monomials in `S` is a polynomial in the variables of
`S`.** -/
theorem vars_toMv_subset {F : Type*} [Field F] {n d : ℕ}
    (g : LowIndDegPoly (F := F) (m := n) (d := d)) {S : Set (Fin n)}
    (h : ∀ e, g e ≠ 0 → ∀ i, i ∉ S → (e i : ℕ) = 0) : ↑g.toMv.vars ⊆ S := by
  intro i hi
  rw [Finset.mem_coe, MvPolynomial.mem_vars_iff_mem_support] at hi
  obtain ⟨m, hm, him⟩ := hi
  rw [MvPolynomial.mem_support_iff, LowIndDegPoly.toMv, MvPolynomial.coeff_sum] at hm
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_monomial] at he
  by_cases hem : expFinsupp e = m
  · rw [if_pos hem] at he
    by_contra hiS
    rw [← hem, Finsupp.mem_support_iff, expFinsupp_apply] at him
    exact him (h e he i hiS)
  · rw [if_neg hem] at he
    exact absurd rfl he

section Good

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}

theorem get_ocs (s : Slot L) : (slotsOf L .oracle).get (ocs L s) = s :=
  getElem_idxO s

/-- **A block-local outcome's polynomials are in their slots' variables.** -/
theorem good_vars {f : PolyR t ht j d L .oracle} (hf : Good j L hLM f) (s : Slot L) :
    ↑(f (ocs L s)).toMv.vars ⊆ Set.range (Fin.castLE hLM ∘ s.emb) := by
  refine vars_toMv_subset _ fun e he i hi => hf (ocs L s) e he i ?_
  rw [get_ocs]
  simp only [blockM, Finset.mem_image, Finset.mem_univ, true_and]
  rintro ⟨k, rfl⟩
  exact hi ⟨k, rfl⟩

end Good

/-! ## The decoding -/

section Decode

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} (L : PcpDims) (hLM : L.m ≤ 2 ^ j) {ℓV : ℕ}
  (V : TailoredVerifier ℓV) (n : ℕ)

theorem length_rOf_lt (r : Role) : (rOf L r).length < (slotsOf L r).length := by
  cases r <;> simp [slotsOf, rOf, lOf, lSlots]

/-- The first readable codeword of a role. -/
def c0 (r : Role) : Fin (slotsOf L r).length := ⟨0, one_le_length_slotsOf L r⟩

/-- The first linear codeword of a role. -/
def c1 (r : Role) : Fin (slotsOf L r).length := ⟨(rOf L r).length, length_rOf_lt L r⟩

/-- **The answer two polynomials decode to** at a question of the input: the table of the readable
one on the Boolean cube cut to the question's readable length, then the linear one's. -/
def decStr (x : V.Questions n) {k k' : ℕ} (gR : MvPolynomial (Fin k) (Fq t ht))
    (gL : MvPolynomial (Fin k') (Fq t ht)) : Cost.BitStr :=
  (resStr gR).take ((V.tgame n).lenR x) ++ readBlock ((V.tgame n).lenL x) (resZ gL)

theorem length_decStr_le (x : V.Questions n) {k k' : ℕ} (gR : MvPolynomial (Fin k) (Fq t ht))
    (gL : MvPolynomial (Fin k') (Fq t ht)) : (decStr V n x gR gL).length ≤ (V.tgame n).maxLen := by
  simp only [decStr, List.length_append, List.length_take, length_readBlock]
  calc min ((V.tgame n).lenR x) (resStr gR).length + (V.tgame n).lenL x
      ≤ (V.tgame n).lenR x + (V.tgame n).lenL x := by omega
    _ ≤ (V.tgame n).maxLen := Finset.le_sup (f := (V.tgame n).len) (Finset.mem_univ x)

/-- **A role's decoded answer** at a question of the input: its first readable and first linear
polynomials, read on their slots' blocks, decoded. -/
def decR (r : Role) (x : V.Questions n) (g : PolyR t ht j d L r) :
    Verifier.Answers (V.tgame n).maxLen :=
  ⟨decStr V n x (slotOf (Fin.castLE hLM) (Fin.castLE_injective hLM) ((slotsOf L r).get (c0 L r))
      (g (c0 L r)).toMv)
    (slotOf (Fin.castLE hLM) (Fin.castLE_injective hLM) ((slotsOf L r).get (c1 L r))
      (g (c1 L r)).toMv), length_decStr_le V n _ _ _⟩

/-- **The oracle's decoded answer** at a seed: the two roles' answers its polynomials in their
slots decode to. -/
def decO (y : V.Questions n) (f : PolyR t ht j d L .oracle) :
    OAns (Verifier.Answers (V.tgame n).maxLen) :=
  .pair (decR L hLM V n .alice (qA V n y) (restr L .alice f))
    (decR L hLM V n .bob (qB V n y) (restr L .bob f))

end Decode

/-! ## The PCP's soundness, on a block-local outcome passing densely -/

section Accept

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} {L : PcpDims} {hLM : L.m ≤ 2 ^ j} {ℓV : ℕ}
  {V : TailoredVerifier ℓV} {n : ℕ}

/-- The density of the points of `F^M` whose first `m` coordinates satisfy a condition is that of
the points of `F^m` that satisfy it. -/
theorem card_filter_comp_castLE {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {m M : ℕ}
    (h : m ≤ M) (Pr : (Fin m → F) → Prop) [DecidablePred Pr] :
    ((univ.filter fun u : Fin M → F => Pr (u ∘ Fin.castLE h)).card : ℝ) /
        Fintype.card (Fin M → F)
      = ((univ.filter Pr).card : ℝ) / (Fintype.card F : ℝ) ^ m := by
  have hs := MIPRE.CL.sum_comp_injective (F := F) (M := ℝ) (Fin.castLE h)
    (Fin.castLE_injective h) (fun p => if Pr p then (1 : ℝ) else 0)
  simp only [Finset.sum_boole, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [hs, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow]
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [show (Fintype.card F : ℝ) ^ M = (Fintype.card F : ℝ) ^ (M - m) * (Fintype.card F : ℝ) ^ m
    by rw [← pow_add, Nat.sub_add_cancel h]]
  have : (0 : ℝ) < (Fintype.card F : ℝ) ^ (M - m) := by positivity
  field_simp

theorem decR_alice (x : V.Questions n) (f : PolyR t ht j d L .oracle) :
    (decR L hLM V n .alice x (restr L .alice f)).1 =
      (resStr (slotOf (Fin.castLE hLM) (Fin.castLE_injective hLM) Slot.gA
        (f (ocs L .gA)).toMv)).take ((V.tgame n).lenR x) ++
      readBlock ((V.tgame n).lenL x) (resZ (slotOf (Fin.castLE hLM) (Fin.castLE_injective hLM)
        Slot.gLa (f (ocs L .gLa)).toMv)) := rfl

theorem decR_bob (x : V.Questions n) (f : PolyR t ht j d L .oracle) :
    (decR L hLM V n .bob x (restr L .bob f)).1 =
      (resStr (slotOf (Fin.castLE hLM) (Fin.castLE_injective hLM) Slot.gB
        (f (ocs L .gB)).toMv)).take ((V.tgame n).lenR x) ++
      readBlock ((V.tgame n).lenL x) (resZ (slotOf (Fin.castLE hLM) (Fin.castLE_injective hLM)
        Slot.gLb (f (ocs L .gLb)).toMv)) := rfl

/-- **The decoded pair of a block-local outcome passing the proof check densely is accepted**
(cor:functional_viewpoint_final, clause 2, through `accepts_of_dense`). -/
theorem accepts_decO {prm : PolyTimeFun ℕ (Unary × Unary)} {Cc : V.Questions n → Circuit}
    {Tt : ℕ} (H : HonestHyp L V n prm Cc Tt) (hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m)
    (y : V.Questions n) {f : PolyR t ht j d L .oracle} (hg : Good j L hLM f)
    (hdn : Dense L hLM (circOf L V n Cc hm y) f) :
    (V.tgame n).Accepts (qA V n y) (qB V n y)
      (decR L hLM V n .alice (qA V n y) (restr L .alice f)).1
      (decR L hLM V n .bob (qB V n y) (restr L .bob f)).1 := by
  classical
  have hloc : ∀ s, ↑((fun s => (f (ocs L s)).toMv) s).vars ⊆
      Set.range (Fin.castLE hLM ∘ s.emb) := good_vars hg
  have hdeg : (Pcp.ofPolys (Fin.castLE hLM) (Fin.castLE_injective hLM)
      fun s => (f (ocs L s)).toMv).IndDeg d :=
    indDeg_ofPolys _ _ hloc fun s i => LowIndDegPoly.degreeOf_toMv_le _ i
  -- the proof check on the evaluations is the PCP's at the point's first coordinates
  have hpass : ∀ u : Fin (2 ^ j) → Fq t ht,
      PassV L hLM (circOf L V n Cc hm y) u (evalR u f) ↔
        (Pcp.ofPolys (Fin.castLE hLM) (Fin.castLE_injective hLM)
          fun s => (f (ocs L s)).toMv).Passes (circOf L V n Cc hm y) (u ∘ Fin.castLE hLM) := by
    intro u
    have e : (fun s => evalR u f (ocs L s)) = (Pcp.ofPolys (Fin.castLE hLM)
        (Fin.castLE_injective hLM) fun s => (f (ocs L s)).toMv).slotEval
          (u ∘ Fin.castLE hLM) := by
      funext s
      rw [slotEval_ofPolys _ _ hloc u s, LowIndDegPoly.eval_toMv]
      rfl
    rw [PassV, e]
    exact (passes_iff_passesV _ _ _).symm
  have hdens : (L.m : ℝ) * chkDeg 5 d / Fintype.card (Fq t ht) <
      ((univ.filter fun p => (Pcp.ofPolys (Fin.castLE hLM) (Fin.castLE_injective hLM)
        fun s => (f (ocs L s)).toMv).Passes (circOf L V n Cc hm y) p).card : ℝ) /
        (Fintype.card (Fq t ht) : ℝ) ^ L.m := by
    rw [← card_filter_comp_castLE hLM]
    have hfil : (univ.filter fun u : Fin (2 ^ j) → Fq t ht =>
        PassV L hLM (circOf L V n Cc hm y) u (evalR u f)) =
        univ.filter fun u => (Pcp.ofPolys (Fin.castLE hLM) (Fin.castLE_injective hLM)
          fun s => (f (ocs L s)).toMv).Passes (circOf L V n Cc hm y) (u ∘ Fin.castLE hLM) :=
      Finset.filter_congr fun u _ => hpass u
    rw [← hfil]
    exact hdn
  rw [decR_alice, decR_bob]
  -- elaborated before the goal is consulted, so that the PCP is the one of `hdeg`
  have hacc := accepts_of_dense prm V (qA V n y) (qB V n y) H.hℓ H.hdm (H.wf y) (H.inputs y)
    (hm y) (H.desc y) hdeg _ (fun p hp => (Finset.mem_filter.1 hp).2) hdens
  exact hacc

end Accept

/-! ## The decoded strategy -/

section Strategy

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}
  (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d)

variable (V n) in
/-- The input's seeded game on its CL functions one level up. -/
abbrev inCL : SeededGame (V.Questions n) (Verifier.Answers (V.tgame n).maxLen) :=
  SeededGame.ofCL (liftedCl V n) (V.tgame n).toGame.D

variable (V n) in
/-- **The typed oracularized game of the input** at index `n`. -/
abbrev oGameT :=
  CL.Detyping.typedGame roleGraph roleGraph_nonempty (fun _ => roleFamily (liftedCl V n))
    (inCL V n).oaccepts

/-- **Alice's decoded measurements.** -/
def MAd : CL.Detyping.Question Role (Fin (V.sampler.dim n)) →
    POVMIn (OAns (Verifier.Answers (V.tgame n).maxLen)) 𝒜
  | (.oracle, y) => (GA T hL hd .oracle y).map (decO L hLM V n y)
  | (r, x) => (GA T hL hd r x).map fun g => .single (decR L hLM V n r x g)

/-- **Bob's decoded measurements.** -/
def MBd : CL.Detyping.Question Role (Fin (V.sampler.dim n)) →
    POVMIn (OAns (Verifier.Answers (V.tgame n).maxLen)) ℬ
  | (.oracle, y) => (GB T hL hd .oracle y).map (decO L hLM V n y)
  | (r, x) => (GB T hL hd r x).map fun g => .single (decR L hLM V n r x g)

theorem MAd_iso {r : Role} (hr : r ≠ .oracle) (x : V.Questions n) :
    MAd T hL hd (r, x) = (GA T hL hd r x).map fun g => .single (decR L hLM V n r x g) := by
  cases r
  · exact absurd rfl hr
  · rfl
  · rfl

theorem MBd_iso {r : Role} (hr : r ≠ .oracle) (x : V.Questions n) :
    MBd T hL hd (r, x) = (GB T hL hd r x).map fun g => .single (decR L hLM V n r x g) := by
  cases r
  · exact absurd rfl hr
  · rfl
  · rfl

/-- **The decoded strategy**: a projective strategy in the model, on `T`'s state, for the typed
oracularized game of the input. -/
def decoded : M.ProjStrat (oGameT V n) where
  PA := MAd T hL hd
  PB := MBd T hL hd
  projA q := by
    obtain ⟨r, x⟩ := q
    cases r
    · exact POVMIn.isPVMIn_map (extR_proj T hL hd _ _).1 _
    · exact POVMIn.isPVMIn_map (extR_proj T hL hd _ _).1 _
    · exact POVMIn.isPVMIn_map (extR_proj T hL hd _ _).1 _
  projB q := by
    obtain ⟨r, x⟩ := q
    cases r
    · exact POVMIn.isPVMIn_map (extR_proj T hL hd _ _).2 _
    · exact POVMIn.isPVMIn_map (extR_proj T hL hd _ _).2 _
    · exact POVMIn.isPVMIn_map (extR_proj T hL hd _ _).2 _
  ψ_unit := T.ψ_unit

/-! ## The nine pairs of roles -/

/-- The weight of Alice's oracle outcomes whose decoded pair fails the game check. -/
def gcA (y : V.Questions n) : ℝ :=
  ∑ f, (if (inCL V n).gameCheck (.oracle, y) (decO L hLM V n y f) = true then 0
    else M.bornProb ((GA T hL hd .oracle y).op f) 1)

/-- The weight of Bob's oracle outcomes whose decoded pair fails the game check. -/
def gcB (y : V.Questions n) : ℝ :=
  ∑ f, (if (inCL V n).gameCheck (.oracle, y) (decO L hLM V n y f) = true then 0
    else M.bornProb 1 ((GB T hL hd .oracle y).op f))

theorem comp_decO {r : Role} (hr : r ≠ .oracle) (z : V.Questions n)
    (f : PolyR t ht j d L .oracle) :
    MIPRE.AnswerReduction.comp r (decO L hLM V n z f) =
      decR L hLM V n r (oq V n r z) (restr L r f) := by
  cases r
  · exact absurd rfl hr
  · rfl
  · rfl

/-- **Two oracles**: the two game checks and the disagreement of the two measurements. -/
theorem condFail_OO_le (y : V.Questions n) :
    M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd) (.oracle, y) (.oracle, y)
      ≤ gcA T hL hd y + gcB T hL hd y
        + M.dis (GA T hL hd .oracle y) (GB T hL hd .oracle y) := by
  have h := M.condFail_le_of (G := oGameT V n) T.ψ_unit (x := (.oracle, y)) (y := (.oracle, y))
    (MA := MAd T hL hd) (MB := MBd T hL hd)
    (fun a => ¬(SeededGame.shapeOk .oracle a = true ∧
      (inCL V n).gameCheck (.oracle, y) a = true))
    (fun b => ¬(SeededGame.shapeOk .oracle b = true ∧
      (inCL V n).gameCheck (.oracle, y) b = true)) id id (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        subst hab
        show (inCL V n).oaccepts _ _ _ _ = true
        rcases a with ⟨a1, a2⟩ | a1 <;>
          simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer])
  refine h.trans (add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_)) ?_)
  · simp only [MAd]
    rw [M.sum_ite_bornProb_one_map]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · simp only [MBd]
    rw [M.sum_ite_bornProb_one_map']
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · simp only [MAd, MBd, POVMIn.map_map]
    exact M.dis_map_le _ _ _

/-- **An oracle and an isolated role**: the oracle's game check and the disagreement of its
polynomials in the role's slots with the role's. -/
theorem condFail_Or_le {r : Role} (hr : r ≠ .oracle) (z : V.Questions n) :
    M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd) (.oracle, z) (r, oq V n r z)
      ≤ gcA T hL hd z
        + M.dis ((GA T hL hd .oracle z).map (restr L r)) (GB T hL hd r (oq V n r z)) := by
  have h := M.condFail_le_of (G := oGameT V n) T.ψ_unit (x := (.oracle, z))
    (y := (r, oq V n r z)) (MA := MAd T hL hd) (MB := MBd T hL hd)
    (fun a => ¬(SeededGame.shapeOk .oracle a = true ∧
      (inCL V n).gameCheck (.oracle, z) a = true))
    (fun b => ¬SeededGame.shapeOk r b = true) (MIPRE.AnswerReduction.comp r)
    MIPRE.AnswerReduction.sgl (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        show (inCL V n).oaccepts _ _ _ _ = true
        cases r
        · exact absurd rfl hr
        all_goals
          rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
            simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
              SeededGame.gameCheck, MIPRE.AnswerReduction.comp, MIPRE.AnswerReduction.sgl])
  refine h.trans ?_
  have hB : ∑ b, (if ¬SeededGame.shapeOk r b = true then M.bornProb 1
      ((MBd T hL hd (r, oq V n r z)).op b) else 0) = 0 := by
    rw [MBd_iso T hL hd hr, M.sum_ite_bornProb_one_map']
    cases r
    · exact absurd rfl hr
    all_goals simp [SeededGame.shapeOk]
  rw [hB, add_zero]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [MAd]
    rw [M.sum_ite_bornProb_one_map]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · rw [MBd_iso T hL hd hr]
    simp only [MAd, POVMIn.map_map]
    have e1 : (fun f : PolyR t ht j d L .oracle =>
        MIPRE.AnswerReduction.comp r (decO L hLM V n z f)) =
        fun f => decR L hLM V n r (oq V n r z) (restr L r f) :=
      funext fun f => comp_decO hr z f
    have e2 : (fun g : PolyR t ht j d L r => MIPRE.AnswerReduction.sgl
        (OAns.single (decR L hLM V n r (oq V n r z) g))) =
        fun g => decR L hLM V n r (oq V n r z) g := rfl
    rw [e1, e2, ← POVMIn.map_map (GA T hL hd .oracle z) (restr L r)]
    exact M.dis_map_le _ _ _

/-- **An isolated role and an oracle**: the oracle's game check and the disagreement of the role's
polynomials with the oracle's in the role's slots. -/
theorem condFail_rO_le {r : Role} (hr : r ≠ .oracle) (z : V.Questions n) :
    M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd) (r, oq V n r z) (.oracle, z)
      ≤ gcB T hL hd z
        + M.dis (GA T hL hd r (oq V n r z)) ((GB T hL hd .oracle z).map (restr L r)) := by
  have h := M.condFail_le_of (G := oGameT V n) T.ψ_unit (x := (r, oq V n r z))
    (y := (.oracle, z)) (MA := MAd T hL hd) (MB := MBd T hL hd)
    (fun a => ¬SeededGame.shapeOk r a = true)
    (fun b => ¬(SeededGame.shapeOk .oracle b = true ∧
      (inCL V n).gameCheck (.oracle, z) b = true)) MIPRE.AnswerReduction.sgl
    (MIPRE.AnswerReduction.comp r) (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        show (inCL V n).oaccepts _ _ _ _ = true
        cases r
        · exact absurd rfl hr
        all_goals
          rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
            simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
              SeededGame.gameCheck, MIPRE.AnswerReduction.comp, MIPRE.AnswerReduction.sgl])
  refine h.trans ?_
  have hA : ∑ a, (if ¬SeededGame.shapeOk r a = true then
      M.bornProb ((MAd T hL hd (r, oq V n r z)).op a) 1 else 0) = 0 := by
    rw [MAd_iso T hL hd hr, M.sum_ite_bornProb_one_map]
    cases r
    · exact absurd rfl hr
    all_goals simp [SeededGame.shapeOk]
  rw [hA, zero_add]
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [MBd]
    rw [M.sum_ite_bornProb_one_map']
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [decO, SeededGame.shapeOk, true_and]
    split_ifs <;> simp_all
  · rw [MAd_iso T hL hd hr]
    simp only [MBd, POVMIn.map_map]
    have e1 : (fun f : PolyR t ht j d L .oracle =>
        MIPRE.AnswerReduction.comp r (decO L hLM V n z f)) =
        fun f => decR L hLM V n r (oq V n r z) (restr L r f) :=
      funext fun f => comp_decO hr z f
    have e2 : (fun g : PolyR t ht j d L r => MIPRE.AnswerReduction.sgl
        (OAns.single (decR L hLM V n r (oq V n r z) g))) =
        fun g => decR L hLM V n r (oq V n r z) g := rfl
    rw [e1, e2, ← POVMIn.map_map (GB T hL hd .oracle z) (restr L r)]
    exact M.dis_map_le _ _ _

/-- **An isolated role against itself**: the disagreement of the two polynomial
measurements. -/
theorem condFail_rr_le {r : Role} (hr : r ≠ .oracle) (x : V.Questions n) :
    M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd) (r, x) (r, x)
      ≤ M.dis (GA T hL hd r x) (GB T hL hd r x) := by
  have h := M.condFail_le_of (G := oGameT V n) T.ψ_unit (x := (r, x)) (y := (r, x))
    (MA := MAd T hL hd) (MB := MBd T hL hd)
    (fun a => ¬SeededGame.shapeOk r a = true) (fun b => ¬SeededGame.shapeOk r b = true)
    id id (fun a b ha hb hab => by
        simp only [not_not] at ha hb
        subst hab
        show (inCL V n).oaccepts _ _ _ _ = true
        cases r
        · exact absurd rfl hr
        all_goals
          rcases a with ⟨a1, a2⟩ | a1 <;>
            simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
              SeededGame.gameCheck])
  refine h.trans ?_
  have hA : ∑ a, (if ¬SeededGame.shapeOk r a = true then
      M.bornProb ((MAd T hL hd (r, x)).op a) 1 else 0) = 0 := by
    rw [MAd_iso T hL hd hr, M.sum_ite_bornProb_one_map]
    cases r
    · exact absurd rfl hr
    all_goals simp [SeededGame.shapeOk]
  have hB : ∑ b, (if ¬SeededGame.shapeOk r b = true then
      M.bornProb 1 ((MBd T hL hd (r, x)).op b) else 0) = 0 := by
    rw [MBd_iso T hL hd hr, M.sum_ite_bornProb_one_map']
    cases r
    · exact absurd rfl hr
    all_goals simp [SeededGame.shapeOk]
  rw [hA, hB, zero_add, zero_add, MAd_iso T hL hd hr, MBd_iso T hL hd hr, POVMIn.map_map,
    POVMIn.map_map]
  exact M.dis_map_le _ _ _

/-- **Two different isolated roles** never fail: only the shapes are checked. -/
theorem condFail_rr'_le {r r' : Role} (hr : r ≠ .oracle) (hr' : r' ≠ .oracle) (hrr : r ≠ r')
    (x x' : V.Questions n) :
    M.condFail (oGameT V n) (MAd T hL hd) (MBd T hL hd) (r, x) (r', x') ≤ 0 := by
  have h := M.condFail_le_of (G := oGameT V n) T.ψ_unit (x := (r, x)) (y := (r', x'))
    (MA := MAd T hL hd) (MB := MBd T hL hd)
    (fun a => ¬SeededGame.shapeOk r a = true) (fun b => ¬SeededGame.shapeOk r' b = true)
    (fun _ => ()) (fun _ => ()) (fun a b ha hb _ => by
        simp only [not_not] at ha hb
        show (inCL V n).oaccepts _ _ _ _ = true
        cases r <;> cases r'
        all_goals first
          | exact absurd rfl hr
          | exact absurd rfl hr'
          | exact absurd rfl hrr
          | (rcases a with ⟨a1, a2⟩ | a1 <;> rcases b with ⟨b1, b2⟩ | b1 <;>
              simp_all [SeededGame.oaccepts, SeededGame.shapeOk, SeededGame.oracleVsPlayer,
                SeededGame.gameCheck]))
  refine h.trans (le_of_eq ?_)
  have hA : ∑ a, (if ¬SeededGame.shapeOk r a = true then
      M.bornProb ((MAd T hL hd (r, x)).op a) 1 else 0) = 0 := by
    rw [MAd_iso T hL hd hr, M.sum_ite_bornProb_one_map]
    cases r
    · exact absurd rfl hr
    all_goals simp [SeededGame.shapeOk]
  have hB : ∑ b, (if ¬SeededGame.shapeOk r' b = true then
      M.bornProb 1 ((MBd T hL hd (r', x')).op b) else 0) = 0 := by
    rw [MBd_iso T hL hd hr', M.sum_ite_bornProb_one_map']
    cases r'
    · exact absurd rfl hr'
    all_goals simp [SeededGame.shapeOk]
  rw [hA, hB, MIPRE.AnswerReduction.dis_map_const M T.ψ_unit]
  norm_num

/-! ## The game checks -/

theorem gameCheck_decO {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp L V n prm Cc Tt) (y : V.Questions n) {f : PolyR t ht j d L .oracle}
    (hg : Good j L hLM f) (hdn : Dense L hLM (circOf L V n Cc hm y) f) :
    (inCL V n).gameCheck (.oracle, y) (decO L hLM V n y f) = true := by
  have h := accepts_decO H hm y hg hdn
  simp only [inCL, SeededGame.gameCheck, SeededGame.ofCL, decO]
  simp only [liftedCl, CLFun.eval_liftTo]
  exact decide_eq_true h

open Classical in
/-- **Alice's oracle fails the game check** at most on the outcomes that are not block-local or
pass the proof check sparsely. -/
theorem gcA_le {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ} (H : HonestHyp L V n prm Cc Tt)
    (y : V.Questions n) :
    gcA T hL hd y ≤ ∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle y).op f) 1)
      + ∑ f, (if Dense L hLM (circOf L V n Cc hm y) f then 0
        else M.bornProb ((GA T hL hd .oracle y).op f) 1) := by
  unfold gcA
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  have hβ := M.bornProb_nonneg ((GA T hL hd .oracle y).op_nonneg f) zero_le_one
  by_cases hg : Good j L hLM f
  · by_cases hdn : Dense L hLM (circOf L V n Cc hm y) f
    · rw [if_pos (gameCheck_decO H y hg hdn), if_pos hg, if_pos hdn, add_zero]
    · rw [if_pos hg, if_neg hdn, zero_add]
      split_ifs <;> linarith
  · rw [if_neg hg]
    split_ifs <;> linarith

open Classical in
/-- **Bob's oracle fails the game check** at most on the outcomes that are not block-local or
pass the proof check sparsely, which weigh at most those of Alice's and the two measurements'
disagreement. -/
theorem gcB_le {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ} (H : HonestHyp L V n prm Cc Tt)
    (y : V.Questions n) :
    gcB T hL hd y ≤ M.dis (GA T hL hd .oracle y) (GB T hL hd .oracle y)
      + (∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle y).op f) 1)
      + ∑ f, (if Dense L hLM (circOf L V n Cc hm y) f then 0
        else M.bornProb ((GA T hL hd .oracle y).op f) 1)) := by
  have h : ∑ b, (if ¬(Good j L hLM b ∧ Dense L hLM (circOf L V n Cc hm y) b)
      then M.bornProb 1 ((GB T hL hd .oracle y).op b) else 0)
      ≤ M.dis ((GA T hL hd .oracle y).map id) ((GB T hL hd .oracle y).map id)
        + ∑ a, (if ¬(Good j L hLM a ∧ Dense L hLM (circOf L V n Cc hm y) a)
          then M.bornProb ((GA T hL hd .oracle y).op a) 1 else 0) :=
    sum_ite_read_le' M T.ψ_unit (GA T hL hd .oracle y) (GB T hL hd .oracle y) id id
      (fun f => ¬(Good j L hLM f ∧ Dense L hLM (circOf L V n Cc hm y) f))
  have hdis := M.dis_map_le (GA T hL hd .oracle y) (GB T hL hd .oracle y) id
  have hB : gcB T hL hd y ≤ ∑ f, (if ¬(Good j L hLM f ∧ Dense L hLM (circOf L V n Cc hm y) f)
      then M.bornProb 1 ((GB T hL hd .oracle y).op f) else 0) := by
    unfold gcB
    refine Finset.sum_le_sum fun f _ => ?_
    have hβ := M.bornProb_nonneg zero_le_one ((GB T hL hd .oracle y).op_nonneg f)
    by_cases hgd : Good j L hLM f ∧ Dense L hLM (circOf L V n Cc hm y) f
    · rw [if_pos (gameCheck_decO H y hgd.1 hgd.2), if_neg (not_not.mpr hgd)]
    · rw [if_pos hgd]
      split_ifs <;> linarith
  have hA : ∑ f, (if ¬(Good j L hLM f ∧ Dense L hLM (circOf L V n Cc hm y) f)
      then M.bornProb ((GA T hL hd .oracle y).op f) 1 else 0)
      ≤ ∑ f, (if Good j L hLM f then 0 else M.bornProb ((GA T hL hd .oracle y).op f) 1)
        + ∑ f, (if Dense L hLM (circOf L V n Cc hm y) f then 0
          else M.bornProb ((GA T hL hd .oracle y).op f) 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    have hβ := M.bornProb_nonneg ((GA T hL hd .oracle y).op_nonneg f) zero_le_one
    by_cases hg : Good j L hLM f <;> by_cases hdn : Dense L hLM (circOf L V n Cc hm y) f <;>
      simp [hg, hdn, hβ]
  linarith

end Strategy

end MIPRE.Tailored.AnsRed.Typed

end
end


