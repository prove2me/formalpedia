-- Prove2me | Definitions.hex_27.hex_06.Def_NCTBatch230
-- name    : NCTBatch230
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:53:23.561716+00:00
-- url     : https://prove2.me/theorems/2706c821-8075-50f0-abbf-a653c30587de
-- title:
--   Cost of computing answer reduction parameters
-- statement:
--   The parameter program returns the field sizes and length data required for shorter answers. Explicit bounds account for its running time when called by the verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/AnswerReduction/Construction.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.ArRoutine, MIPRE.Background.AnswerReduction.ParamsCost, MIPRE.Background.Tailored.AnswerReduction.ArLen, MIPRE.Background.AnswerReduction.DeciderCost, MIPRE.Background.AnswerReduction.SamplerCost.

import Definitions.hex_b9.hex_09.Def_NCTBatch224
import Definitions.hex_d3.hex_b6.Def_NCTBatch223
import Definitions.hex_c0.hex_92.Def_NCTBatch174
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_36.hex_62.Def_NCTBatch187

/- MIPRE.Background.Tailored.AnswerReduction.ArRoutine -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The parameter routine of the answer-reduced verifier

Slice P4h of `planning/aldous-lyons-track.md`. At an index `n` the output verifier of the answer
reduction runs at parameters — the field width `t`, the selector width `j` with `M = 2^j`, the
degree `d` and the dimensions `ℓ, ◇, r, s` of the PCP — that grow like a power of `(λn + 1)^μ`.
Its programs read them in unary, which no polynomial-time function of the index can write: the
index is read in binary. So, as the MIP* answer reduction's parameter routine
(`MIPRE.AnswerReduction.parProg`), the parameters are computed by a program run as a stage of
the output's programs, on `((λ, μ, σ), n)`, and the cost of that stage is bounded separately.

* `ArParams`, `arParams`: the parameters at an index, in unary, with data for the circuit
  function; `readParams` reads them back.
* `ArRoutine`: the parameter functions, the closed program `parCore` computing them, and the
  circuit function `circF` giving the circuit of a seed from the input verifier's programs, the
  parameters and the seed's two questions, well formed with the PCP's `nIn` inputs and `s`
  gates. The routine is fixed in P4i.
* `ArRoutine.toLd`: the routine of the low-degree half of the sampler (`LdRoutine`), the
  parameter program projected to the half's parameters.
* `ArRoutine.circ`: the circuit of each seed of the input verifier.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT

/-! ## The parameters at an index -/

/-- **The parameters of the answer-reduced verifier at an index**, in unary: the field width `t`,
the selector width `j`, `M = 2^j`, the degree `d`, the dimensions `ℓ, ◇, r, s` of the PCP, then
data for the circuit function. -/
abbrev ArParams : Type := Unary × Unary × Unary × Unary × Unary × Unary × Unary × Unary × Data

/-- The parameters of the typed data, as `ArParams`. -/
def arParams (t j d : ℕ) (L : PcpDims) (e : Data) : ArParams :=
  (unary t, unary j, unary (2 ^ j), unary d, unary L.ℓ, unary L.dm, unary L.r, unary L.s, e)

theorem unary_ext {u v : Unary} (h : u.length = v.length) : u = v := by
  rw [← unary_length u, ← unary_length v, h]

/-- The field width. -/
def pT : PolyTimeFun ArParams Unary := fst
/-- The selector width. -/
def pJ : PolyTimeFun ArParams Unary := fst.comp snd
/-- `M = 2^j`. -/
def pM : PolyTimeFun ArParams Unary := fst.comp (snd.comp snd)
/-- The degree. -/
def pD : PolyTimeFun ArParams Unary := fst.comp (snd.comp (snd.comp snd))
/-- The window width `ℓ` of the PCP. -/
def pL : PolyTimeFun ArParams Unary := fst.comp (snd.comp (snd.comp (snd.comp snd)))
/-- The index width `◇` of the PCP. -/
def pDm : PolyTimeFun ArParams Unary := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
/-- The witness index width `r` of the PCP. -/
def pR : PolyTimeFun ArParams Unary :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
/-- The number `s` of gates of the circuits. -/
def pS : PolyTimeFun ArParams Unary :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
/-- The data of the circuit function. -/
def pE : PolyTimeFun ArParams Data :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))

section Read

variable (t j d : ℕ) (L : PcpDims) (e : Data)

@[simp] theorem pT_arParams : pT (arParams t j d L e) = unary t := rfl
@[simp] theorem pJ_arParams : pJ (arParams t j d L e) = unary j := rfl
@[simp] theorem pM_arParams : pM (arParams t j d L e) = unary (2 ^ j) := rfl
@[simp] theorem pD_arParams : pD (arParams t j d L e) = unary d := rfl
@[simp] theorem pL_arParams : pL (arParams t j d L e) = unary L.ℓ := rfl
@[simp] theorem pDm_arParams : pDm (arParams t j d L e) = unary L.dm := rfl
@[simp] theorem pR_arParams : pR (arParams t j d L e) = unary L.r := rfl
@[simp] theorem pS_arParams : pS (arParams t j d L e) = unary L.s := rfl
@[simp] theorem pE_arParams : pE (arParams t j d L e) = e := rfl

end Read

/-- The `i`-th field of a nested pair. -/
def fieldAt : ℕ → PolyTimeFun Data Data
  | 0 => treeHead
  | i + 1 => (fieldAt i).comp treeTail

/-- The tail of a nested pair after `i` fields. -/
def tailAt : ℕ → PolyTimeFun Data Data
  | 0 => PolyTimeFun.id Data
  | i + 1 => (tailAt i).comp treeTail

/-- **The parameters, read back.** -/
def readParams : PolyTimeFun Data ArParams :=
  (AnswerReduction.readU.comp (fieldAt 0)).pair ((AnswerReduction.readU.comp (fieldAt 1)).pair
    ((AnswerReduction.readU.comp (fieldAt 2)).pair ((AnswerReduction.readU.comp (fieldAt 3)).pair
      ((AnswerReduction.readU.comp (fieldAt 4)).pair ((AnswerReduction.readU.comp
        (fieldAt 5)).pair ((AnswerReduction.readU.comp (fieldAt 6)).pair
          ((AnswerReduction.readU.comp (fieldAt 7)).pair (tailAt 8))))))))

@[simp] theorem readParams_encode (p : ArParams) : readParams (encode p) = p := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, e⟩ := p
  simp only [readParams, fieldAt, tailAt, pair_apply, comp_apply, encode_prod, treeHead_cons,
    treeTail_cons, AnswerReduction.readU_encode, PolyTimeFun.id_apply, encode_data]

/-- The parameters of the low-degree half, `LdFamily.pd`: `t`, `M` and the copy's description. -/
def ldPdF : PolyTimeFun ArParams Data :=
  Detyping.Program.encoded.comp
    (pT.pair (pM.pair ((const (unary 0)).pair (pM.pair (pJ.pair (const (unary 0)))))))

theorem ldPdF_arParams (F : LdFamily) (n d : ℕ) (L : PcpDims) (e : Data) :
    ldPdF (arParams (F.t n) (F.j n) d L e) = F.pd n := by
  simp only [ldPdF, comp_apply, pair_apply, const_apply, Detyping.Program.encoded_apply,
    pT_arParams, pM_arParams, pJ_arParams, LdFamily.pd, ldDesc]

/-! ## The routine -/

/-- The input of the circuit function: the input verifier's programs, `(λ, μ, σ)`, the index,
the parameters, and the two questions of a seed. -/
abbrev CircIn : Type := (Prog × Prog × Prog) × (ℕ × ℕ × ℕ) × ℕ × ArParams × BitStr × BitStr

/-- **A parameter routine of the answer-reduced verifier**: the parameters at each `(λ, μ, σ)`
and index, a closed program computing them from `((λ, μ, σ), n)`, and a polynomial-time circuit
function, whose circuits are well formed with the PCP's `nIn` inputs and `s` gates. -/
structure ArRoutine where
  /-- The field and selector widths. -/
  fam : ℕ → ℕ → ℕ → LdFamily
  /-- The degree. -/
  d : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- The dimensions of the PCP. -/
  L : ℕ → ℕ → ℕ → ℕ → PcpDims
  hLM : ∀ lam mu sigma n, (L lam mu sigma n).m ≤ 2 ^ (fam lam mu sigma).j n
  /-- The data of the circuit function. -/
  extra : ℕ → ℕ → ℕ → ℕ → Data
  /-- The parameter program. -/
  parCore : Prog
  closed : parCore.WellScoped 1
  runs : ∀ lam mu sigma n, ∃ τ, parCore.Runs (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
    (encode (arParams ((fam lam mu sigma).t n) ((fam lam mu sigma).j n) (d lam mu sigma n)
      (L lam mu sigma n) (extra lam mu sigma n))) τ
  /-- The circuit function. -/
  circF : PolyTimeFun CircIn Circuit
  circ_wf : ∀ inp, (circF inp).WellFormed
  circ_inputs : ∀ (V : Prog × Prog × Prog) lam mu sigma n (x y : BitStr),
    (circF (V, (lam, mu, sigma), n, arParams ((fam lam mu sigma).t n) ((fam lam mu sigma).j n)
      (d lam mu sigma n) (L lam mu sigma n) (extra lam mu sigma n), x, y)).inputs =
      (L lam mu sigma n).nIn
  circ_size : ∀ (V : Prog × Prog × Prog) lam mu sigma n (x y : BitStr),
    (circF (V, (lam, mu, sigma), n, arParams ((fam lam mu sigma).t n) ((fam lam mu sigma).j n)
      (d lam mu sigma n) (L lam mu sigma n) (extra lam mu sigma n), x, y)).size =
      (L lam mu sigma n).s

namespace ArRoutine

variable (R : ArRoutine) (lam mu sigma n : ℕ)

/-- The parameters at `(λ, μ, σ)` and `n`. -/
def params : ArParams :=
  arParams ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
    (R.L lam mu sigma n) (R.extra lam mu sigma n)

theorem parCore_runs : ∃ τ, R.parCore.Runs (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
    (encode (R.params lam mu sigma n)) τ :=
  R.runs lam mu sigma n

/-! ### The low-degree half's routine -/

/-- The parameter program, projected to the parameters of the low-degree half. -/
def ldCore : Prog := seqProg R.parCore (ldPdF.comp readParams).code

theorem ldCore_closed : R.ldCore.WellScoped 1 := seqProg_closed R.closed (PolyTimeFun.closed _)

theorem ldCore_runs : ∃ τ, R.ldCore.Runs (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
    ((R.fam lam mu sigma).pd n) τ := by
  obtain ⟨τ₁, h₁⟩ := R.parCore_runs lam mu sigma n
  obtain ⟨τ₂, -, h₂⟩ := (ldPdF.comp readParams).computes (encode (R.params lam mu sigma n))
  have e : (ldPdF.comp readParams) (encode (R.params lam mu sigma n)) =
      (R.fam lam mu sigma).pd n := by
    rw [comp_apply, readParams_encode, params, ldPdF_arParams]
  rw [e, encode_data, encode_data] at h₂
  exact ⟨_, seqProg_runs (PolyTimeFun.closed _) h₁ h₂⟩

/-- **The routine of the low-degree half**: the projected parameter program, with `(λ, μ, σ)`
hardcoded. -/
def toLd : LdRoutine where
  fam := R.fam
  parPF := (PolyTimeFun.smn (ℕ × ℕ × ℕ)).comp ((const R.ldCore).pair (PolyTimeFun.id _))
  closed _ _ _ := hardcode_wellScoped R.ldCore_closed _
  runs lam mu sigma n := by
    obtain ⟨τ, h⟩ := R.ldCore_runs lam mu sigma n
    rw [encode_prod] at h
    exact ⟨_, hardcode_time R.ldCore_closed h⟩

@[simp] theorem toLd_fam : R.toLd.fam = R.fam := rfl

/-! ### The circuits -/

/-- **The circuit of a seed** of the input verifier: the circuit function at the seed's two
questions. -/
def circ {ℓ : ℕ} (V : TailoredVerifier ℓ) (z : V.Questions n) : Circuit :=
  R.circF (V.progs, (lam, mu, sigma), n, R.params lam mu sigma n,
    CL.toBits ((V.sampler.cl n .alice).eval z), CL.toBits ((V.sampler.cl n .bob).eval z))

theorem circ_inputs' {ℓ : ℕ} (V : TailoredVerifier ℓ) (z : V.Questions n) :
    (R.circ lam mu sigma n V z).inputs = (R.L lam mu sigma n).nIn :=
  R.circ_inputs V.progs lam mu sigma n _ _

theorem circ_size' {ℓ : ℕ} (V : TailoredVerifier ℓ) (z : V.Questions n) :
    (R.circ lam mu sigma n V z).size = (R.L lam mu sigma n).s :=
  R.circ_size V.progs lam mu sigma n _ _

theorem circ_wires {ℓ : ℕ} (V : TailoredVerifier ℓ) (z : V.Questions n) :
    (R.circ lam mu sigma n V z).inputs + (R.circ lam mu sigma n V z).size =
      (R.L lam mu sigma n).m := by
  rw [R.circ_inputs', R.circ_size']
  rfl

end ArRoutine

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.AnswerReduction.ParamsCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The running time of the parameter routine

Piece AR-3f of `planning/answer-reduction.md`. The routine `parProg` of answer reduction computes
the PCP's parameters `pd n` by loops whose lengths are the *values* `λ`, `n`, `μ`, `Q = (λn + 1)^μ`
and the parameters `k, m, s`; so its time is polynomial in those values, and dominated in the
sense of `MIPRE.Pipeline.PDom` by any `W ≥ Q, λ, σ, n` at `K = μ` (`parProg_time`), provided the
PCP's parameters are polynomial in `(log n, log T, Q, σ)` (`ParamsBound`), as the paper's
`pcpparams` are. The bit length of `T = 2^{(Q + 5)(μ + 1)}` is `(Q + 5)(μ + 1) + 1`, a product of a
quantity below `W` and one below `K + 1`.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun CL.Detyping.Program Pipeline SAT StageProg

/-- **The PCP's parameters are polynomial** in `(log n, log T, Q, σ)`, by the polynomial `R`. -/
def ParamsBound (PD : PcpDecider) (R : Polynomial ℕ) : Prop :=
  ∀ n T Q σ, (PD.params n T Q σ).k + (PD.params n T Q σ).m + (PD.params n T Q σ).s ≤
    R.eval (Nat.size n + Nat.size T + Q + σ)

/-- The constant dominating the routine's linear quantities. -/
abbrev linC : ℕ := 40 + 2 * 40 + 40 + 3

theorem pdLin {W X K v : ℕ} (hX : 1 ≤ X) (h : v ≤ 40 * W + 40 * (K + 1) + 40) :
    PDom W X K linC 1 0 v :=
  PDom.ofLin hX h

/-- A linear function of `W` and `K + 1` plus a square in `W`: the routine's quantities, `λn + 1`
among them. -/
theorem pdQ {W X K v : ℕ} (hX : 1 ≤ X)
    (h : v ≤ 40 * W + 40 * (K + 1) + 40 + 4 * (W + 1) ^ 2) : PDom W X K (linC + 4) 2 0 v := by
  have h1 : PDom W X K linC 1 0 (40 * W + 40 * (K + 1) + 40) := pdLin hX le_rfl
  have h2 : PDom W X K 4 2 0 (4 * (W + 1) ^ 2) := PDom.ofMono (by simp)
  exact ((h1.add hX h2).mono hX le_rfl (by simp) (by simp)).of_le h

theorem lam_mul_add_one_le (lam n W : ℕ) (hl : lam ≤ W) (hn : n ≤ W) :
    lam * n + 1 ≤ (W + 1) ^ 2 := by
  have := Nat.mul_le_mul hl hn
  nlinarith

theorem size_X0 (lam mu sigma n : ℕ) :
    (Data.cons (encode (lam, mu, sigma)) (encode n)).size =
      esize lam + esize mu + esize sigma + esize n + 3 := by
  simp only [Data.size_cons, encode_prod]
  change esize lam + (esize mu + esize sigma + 1) + 1 + esize n + 1 = _
  omega

open ParRoutine in
/-- **The running time of the budgets' routine.** -/
theorem budCore_time : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → lam ≤ W → sigma ≤ W → n ≤ W →
    PRuns W X mu c m e budCore (.cons (encode (lam, mu, sigma)) (encode n))
      (encode (arQ lam mu n, tPcp lam mu n)) := by
  obtain ⟨cu, mu', eu, hu⟩ := PRuns.toUnary (linC + 4) 2 0
  obtain ⟨cp, mp, ep, hp⟩ := PRuns.pow (linC + 4) 2 0
  obtain ⟨c1, m1, e1, h1⟩ := PRuns.stage pre1 post1 (linC + 4) 2 0 cu mu' eu
  obtain ⟨c2, m2, e2, h2⟩ := PRuns.stage pre2 post2 (linC + 4) 2 0 cu mu' eu
  obtain ⟨c3, m3, e3, h3⟩ := PRuns.stage pre3 postKeep (linC + 4) 2 0 cp mp ep
  obtain ⟨c4, m4, e4, h4⟩ := PRuns.stage preMu postBud (linC + 4) 2 0 cu mu' eu
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hQ hl hs hn => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    have en := esize_nat_le_four n
    have hb := lam_mul_add_one_le lam n W hl hn
    let X0 : Data := .cons (encode (lam, mu, sigma)) (encode n)
    have hX0 : X0.size = esize lam + esize mu + esize sigma + esize n + 3 := size_X0 _ _ _ _
    let lam' : ℕ := if n = 0 then 0 else lam
    have hl' : lam' ≤ lam := by by_cases h : n = 0 <;> simp [lam', h]
    have hlm : lam' * n = lam * n := by by_cases hn : n = 0 <;> simp [lam', hn]
    -- stage 1: `λ'` in unary
    have S1 := h1 (W := W) (K := mu) toUnaryProg_closed X0 (encode lam') X0 _ hX
      (by
        by_cases hn : n = 0
        · subst hn
          have h0 : (encode (0 : ℕ) : Data) = .nil := rfl
          simp [pre1, X0, lam', encode_prod, treeEq_apply, h0]
        · have : (encode n : Data) ≠ .nil := by
            intro h
            exact hn (encode_injective (h.trans rfl : (encode n : Data) = encode (0 : ℕ)))
          simp [pre1, hD, X0, lam', hn, encode_prod, treeEq_apply, this])
      (pdQ hX (by omega)) (hu (W := W) (K := mu) lam' hX (pdQ hX (by omega)))
    let X1 : Data := .cons (encode (unary lam')) X0
    have hX1 : X1.size = 2 * lam' + 1 + X0.size + 1 := by
      simp only [X1, Data.size_cons]; rw [show (encode (unary lam') : Data).size =
        esize (unary lam') from rfl, esize_unary]
    have hp1 : post1 (X0, encode (unary lam')) = X1 := by
      simp [post1, X1]
    rw [hp1] at S1
    -- stage 2: `n` in unary
    have S2 := h2 (W := W) (K := mu) toUnaryProg_closed X1 (encode n) X1 _ hX rfl
      (pdQ hX (by omega))
      (hu (W := W) (K := mu) n hX (pdQ hX (by omega)))
    have hpost2 : post2 (X1, encode (unary n)) =
        .cons (encode (unary (lam * n + 1), mu)) X0 := by
      simp only [post2, ap₂_apply, treePair_apply, comp_apply, fst_apply, snd_apply,
        treeHead_cons, treeTail_cons, readUnary_encode, cons_apply, const_apply, pair_apply,
        LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary, encoded_apply,
        unary_mul_succ, X1, X0, encode_prod, hlm]
    rw [hpost2] at S2
    -- stage 3: `Q = (λn + 1)^μ` in unary
    let X2 : Data := .cons (encode (unary (lam * n + 1), mu)) X0
    have hX2 : X2.size = 2 * (lam * n + 1) + 1 + esize mu + 1 + X0.size + 1 := by
      simp only [X2, Data.size_cons, encode_prod]
      rw [show (encode (unary (lam * n + 1)) : Data).size = esize (unary (lam * n + 1)) from rfl,
        esize_unary]
      rfl
    have S3 := h3 (W := W) (K := mu) powProg_closed X2 (encode (unary (lam * n + 1), mu)) X0 _
      hX rfl
      (pdQ hX (by omega))
      (hp (W := W) (K := mu) (unary (lam * n + 1)) mu hX (by simp) (pdQ hX (by simp; omega))
        (pdQ hX (by omega))
        (pdQ hX (by simp only [length_unary]; change arQ lam mu n ≤ _; omega)))
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply, length_unary] at S3
    -- stage 4: `μ` in unary, then `(Q, T)`
    let X3 : Data := .cons (encode (unary (arQ lam mu n))) X0
    have hX3 : X3.size = 2 * arQ lam mu n + 1 + X0.size + 1 := by
      simp only [X3, Data.size_cons]
      rw [show (encode (unary (arQ lam mu n)) : Data).size = esize (unary (arQ lam mu n)) from rfl,
        esize_unary]
    have S4 := h4 (W := W) (K := mu) toUnaryProg_closed X3 (encode mu) X3 _ hX
      (by simp [preMu, X3, X0, encode_prod]) (pdQ hX (by omega))
      (hu (W := W) (K := mu) mu hX (pdQ hX (by omega)))
    have hpost4 : postBud (X3, encode (unary mu)) = encode (arQ lam mu n, tPcp lam mu n) := by
      simp only [postBud, comp_apply, pair_apply, fst_apply, snd_apply, treeHead_cons,
        readUnary_encode, map_apply, ap₂_apply, append_apply, const_apply, addUnary_apply,
        length_unary, encoded_apply, X3, cons_apply, LowDegree.DegreeArithmetic.mulUnaryProg_apply,
        List.length_append, List.length_cons]
      rw [map_const_toFun, length_unary, PolyTimeFun.bitsValue_apply, bitsVal_pow, zero_add]
    rw [hpost4] at S4
    exact PRuns.seq hX (seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
        seqProg_closed (stageProg_closed _ powProg_closed _)
          (stageProg_closed _ toUnaryProg_closed _)) S1 <|
      PRuns.seq hX (seqProg_closed (stageProg_closed _ powProg_closed _)
        (stageProg_closed _ toUnaryProg_closed _)) S2 <|
      PRuns.seq hX (stageProg_closed _ toUnaryProg_closed _) S3 S4⟩

/-- The argument of the parameter bound, `|n| + |T| + Q + σ`. -/
theorem size_tPcp (lam mu n : ℕ) :
    Nat.size (tPcp lam mu n) = (arQ lam mu n + 5) * (mu + 1) + 1 := by
  rw [tPcp, Nat.size_pow]

/-- **The PCP's parameters are dominated**, with the contexts that hold them. -/
theorem params_pdom (PD : PcpDecider) (R : Polynomial ℕ) : ∃ c m e, ∀ {W X : ℕ},
    ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X → arQ lam mu n ≤ W → sigma ≤ W → n ≤ W →
    PDom W X mu c m e (20 * ((arPar PD lam mu sigma n).k + (arPar PD lam mu sigma n).m +
      (arPar PD lam mu sigma n).s) + 20) := by
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n hX hQ hs hn => by
    have hsn : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have h1 : PDom W X mu _ _ _ (Nat.size n + arQ lam mu n + sigma + 1) := pdLin hX (by omega)
    have h2 : PDom W X mu _ _ _ ((arQ lam mu n + 5) * (mu + 1)) :=
      (pdLin hX (by omega : arQ lam mu n + 5 ≤ 40 * W + 40 * (mu + 1) + 40)).mul
        (pdLin hX (by omega : mu + 1 ≤ 40 * W + 40 * (mu + 1) + 40))
    have h3 := (h1.add hX h2).poly hX R
    have hk := hR n (tPcp lam mu n) (arQ lam mu n) sigma
    rw [size_tPcp] at hk
    have h4 : R.eval (Nat.size n + ((arQ lam mu n + 5) * (mu + 1) + 1) + arQ lam mu n + sigma) ≤
        R.eval (Nat.size n + arQ lam mu n + sigma + 1 + (arQ lam mu n + 5) * (mu + 1)) :=
      polynomial_eval_mono _ (by omega)
    exact (((PDom.const 20).mul (h3.of_le (hk.trans h4))).add hX (PDom.const 20)).of_le
      (by simp only [arPar]; omega)⟩

/-- The context after the budgets, `((Q, T), (λ, μ, σ), n)`, is dominated. -/
theorem ctxQT_pdom : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X → arQ lam mu n ≤ W →
    lam ≤ W → sigma ≤ W → n ≤ W →
    PDom W X mu c m e (Data.cons (encode (arQ lam mu n, tPcp lam mu n))
      (.cons (encode (lam, mu, sigma)) (encode n))).size := by
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hQ hl hs hn => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    have en := esize_nat_le_four n
    have eQ := esize_nat_le_four (arQ lam mu n)
    have eT := esize_nat_le (tPcp lam mu n)
    rw [size_tPcp] at eT
    have h2 : PDom W X mu _ _ _ ((arQ lam mu n + 5) * (mu + 1)) :=
      (pdLin hX (by omega : arQ lam mu n + 5 ≤ 40 * W + 40 * (mu + 1) + 40)).mul
        (pdLin hX (by omega : mu + 1 ≤ 40 * W + 40 * (mu + 1) + 40))
    have hsz : (Data.cons (encode (arQ lam mu n, tPcp lam mu n))
        (.cons (encode (lam, mu, sigma)) (encode n))).size =
        esize (arQ lam mu n) + esize (tPcp lam mu n) + 1 +
          (esize lam + esize mu + esize sigma + esize n + 3) + 1 := by
      rw [← size_X0]; simp only [Data.size_cons, encode_prod]; rfl
    rw [hsz]
    exact (((PDom.const 4).mul h2).add hX (pdLin hX
      (by omega : 4 * arQ lam mu n + 1 + 5 + 1 + (4 * lam + 1 + (4 * mu + 1) + (4 * sigma + 1) +
        (4 * n + 1) + 3) + 1 ≤ 40 * W + 40 * (mu + 1) + 40))).of_le (by omega)⟩

open ParRoutine in
/-- **The running time of the routine's core**, on `((λ, μ, σ), n)`. -/
theorem parCore_time (PD : PcpDecider) (R : Polynomial ℕ) : ∃ c m e, ∀ {W X : ℕ},
    ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → lam ≤ W → sigma ≤ W → n ≤ W →
    PRuns W X mu c m e (ParRoutine.core PD) (.cons (encode (lam, mu, sigma)) (encode n))
      ((family PD lam mu sigma).pd n) := by
  obtain ⟨cb, mb, eb, hb⟩ := budCore_time
  obtain ⟨cA, mA, eA, hA⟩ := PRuns.stage (ap₂ treePair (PolyTimeFun.id Data)
    (PolyTimeFun.id Data)) postKeep linC 1 0 cb mb eb
  obtain ⟨cx, mx, ex, hx⟩ := ctxQT_pdom
  obtain ⟨cq, mq, eq, hq⟩ := params_pdom PD R
  obtain ⟨cP, mP, eP, hP⟩ := PRuns.ptf (paramsP PD) cx mx ex
  obtain ⟨cu, mu', eu, hu⟩ := PRuns.toUnary cq mq eq
  obtain ⟨c4, m4, e4, h4⟩ := PRuns.stage pre4 postKeep cq mq eq cu mu' eu
  obtain ⟨c5, m5, e5, h5⟩ := PRuns.stage pre5 postKeep cq mq eq cu mu' eu
  obtain ⟨c6, m6, e6, h6⟩ := PRuns.stage pre6 post6 cq mq eq cu mu' eu
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n hX hQ hl hs hn => by
    set P := arPar PD lam mu sigma n with hPdef
    have hq' := hq (W := W) hR lam mu sigma n hX hQ hs hn
    rw [← hPdef] at hq'
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    have en := esize_nat_le_four n
    let X0 : Data := .cons (encode (lam, mu, sigma)) (encode n)
    have hX0 : X0.size = esize lam + esize mu + esize sigma + esize n + 3 := size_X0 _ _ _ _
    have SA := hA (W := W) (K := mu) budCore_closed X0 X0 X0 _ hX (by simp)
      (pdLin hX (by omega)) (hb (W := W) lam mu sigma n hX hQ hl hs hn)
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at SA
    let X1 : Data := .cons (encode (arQ lam mu n, tPcp lam mu n)) X0
    have SP := hP (W := W) (K := mu) X1 hX (hx lam mu sigma n hX hQ hl hs hn)
    have hp : paramsP PD X1 = encode (P.k, P.m, P.s) := by
      simp only [paramsP, comp_apply, pair_apply, treeHead_cons, treeTail_cons, readNat_encode,
        encoded_apply, X1, X0, encode_prod, PD.paramsProg_eq]
      rfl
    rw [encode_data, hp, encode_data] at SP
    have ek := esize_nat_le_four P.k
    have emm := esize_nat_le_four P.m
    have ess := esize_nat_le_four P.s
    let X3 : Data := encode (P.k, P.m, P.s)
    have hX3 : X3.size = esize P.k + esize P.m + esize P.s + 2 := by
      simp only [X3, encode_prod, Data.size_cons]
      change esize P.k + (esize P.m + esize P.s + 1) + 1 = _
      omega
    have S4 := h4 (W := W) (K := mu) toUnaryProg_closed X3 (encode P.k) X3 _ hX rfl
      (hq'.of_le (by omega)) (hu (W := W) (K := mu) P.k hX (hq'.of_le (by omega)))
    let X4 : Data := .cons (encode (unary P.k)) X3
    have hX4 : X4.size = 2 * P.k + 1 + X3.size + 1 := by
      simp only [X4, Data.size_cons]
      rw [show (encode (unary P.k) : Data).size = esize (unary P.k) from rfl, esize_unary]
    have S5 := h5 (W := W) (K := mu) toUnaryProg_closed X4 (encode P.m) X4 _ hX rfl
      (hq'.of_le (by omega)) (hu (W := W) (K := mu) P.m hX (hq'.of_le (by omega)))
    let X5 : Data := .cons (encode (unary P.m)) X4
    have hX5 : X5.size = 2 * P.m + 1 + X4.size + 1 := by
      simp only [X5, Data.size_cons]
      rw [show (encode (unary P.m) : Data).size = esize (unary P.m) from rfl, esize_unary]
    have S6 := h6 (W := W) (K := mu) toUnaryProg_closed X5 (encode P.s) X5 _ hX rfl
      (hq'.of_le (by omega)) (hu (W := W) (K := mu) P.s hX (hq'.of_le (by omega)))
    rw [post6_apply] at S6
    exact PRuns.seq hX (seqProg_closed (PolyTimeFun.closed _) <|
        seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
        seqProg_closed (stageProg_closed _ toUnaryProg_closed _)
          (stageProg_closed _ toUnaryProg_closed _)) SA <|
      PRuns.seq hX (seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
        seqProg_closed (stageProg_closed _ toUnaryProg_closed _)
          (stageProg_closed _ toUnaryProg_closed _)) SP <|
      PRuns.seq hX (seqProg_closed (stageProg_closed _ toUnaryProg_closed _)
          (stageProg_closed _ toUnaryProg_closed _)) S4 <|
      PRuns.seq hX (stageProg_closed _ toUnaryProg_closed _) S5 S6⟩

/-- **The running time of the parameter routine** `parProg`, on the index `n`. -/
theorem parProg_time (PD : PcpDecider) (R : Polynomial ℕ) : ∃ c m e, ∀ {W X : ℕ},
    ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → lam ≤ W → sigma ≤ W → n ≤ W →
    PRuns W X mu c m e (parProg PD lam mu sigma) (encode n) ((family PD lam mu sigma).pd n) := by
  obtain ⟨c, m, e, h⟩ := parCore_time PD R
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n hX hQ hl hs hn => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    have en := esize_nat_le_four n
    exact PRuns.hardcode hX (ParRoutine.core_closed PD)
      (h (W := W) hR lam mu sigma n hX hQ hl hs hn)
      (pdLin hX (by
        simp only [encode_prod, Data.size_cons]
        change esize lam + (esize mu + esize sigma + 1) + 1 ≤ _
        omega))
      (pdLin hX (by change esize n ≤ _; omega))⟩

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArLen -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The answer-length calculator of the answer-reduced verifier

Slice P4h of `planning/aldous-lyons-track.md`: the answer-length calculator of the output
tailored verifier of the answer reduction. At a detyped question, the presented game's lengths
are those of the type its graph view decodes to (`TypedData.detype`), and the typed lengths are
products: an answer of type `(r, S)` has a codeword count of the role — the oracle's readable or
linear count, or one for an isolated role — times the coefficients of a codeword at `S` — one,
`d + 1` or `M d + 1` — times the field width `t` (`Typed.lenR`, `Typed.lenL`).

On `(n, x, κ)`, with `(λ, μ, σ)` hardcoded, the calculator first runs the parameter program of
the routine (`ArRoutine.parCore`) on `((λ, μ, σ), n)`, as a stage: the parameters are written in
unary and grow like a power of `(λn + 1)^μ`, which no polynomial-time function of the binary
index can write. Then the polynomial-time function `lenF` reads the graph view of `x`, decodes it
with `κ` into the indices of the two factors by a finite table (`finiteFunction`, `idxAt`), and
multiplies the selected factors with `t` in unary; an undecodable view gives `0`.

* `lenD_lenIs`: what the calculator outputs on every input;
* `lenD_lenIs_question`: at a detyped question, the length of the type it decodes to;
* `lenD_presented`: the length half of `TailoredVerifier.MeetsAt`.
-/
noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun Cost.Data MIPRE.CL MIPRE.CL.CLFun MIPRE.CL.Detyping MIPRE.SAT

/-! ## The factors of a length -/

/-- The index of a role's codeword count at a kind: the oracle's readable (`0`) or linear (`1`)
count, or the one codeword of an isolated role (`2`). -/
def cntIdx : Role → Bool → ℕ
  | .oracle, false => 0
  | .oracle, true => 1
  | _, _ => 2

/-- The index of a type's number of coefficients: one, `d + 1`, `M d + 1`. -/
def ncIdx : LIDT.CL.Ty → ℕ
  | .point => 0
  | .aline => 1
  | .dline => 2

/-- The parameters of the lengths, in unary: the field width `t`, the oracle's readable and linear
codeword counts, `d + 1` and `M d + 1`. -/
abbrev LenPar := Unary × Unary × Unary × Unary × Unary

/-- The parameters of the typed data, in unary. -/
def lenPar (t j d : ℕ) (L : PcpDims) : LenPar :=
  (unary t, unary (rOf L .oracle).length, unary (lOf L .oracle).length, unary (d + 1),
    unary (2 ^ j * d + 1))

/-- The length at a pair of indices: the selected count, times the selected number of
coefficients, times `t`; `0` out of range. -/
def lenOfIdx (p : LenPar) (ik : ℕ × ℕ) : ℕ :=
  [p.2.1.length, p.2.2.1.length, 1].getD ik.1 0 *
    [1, p.2.2.2.1.length, p.2.2.2.2.length].getD ik.2 0 * p.1.length

/-- **The typed lengths are the selected products.** -/
theorem lenOfIdx_lenPar (t j d : ℕ) (L : PcpDims) (u : Role × LIDT.CL.Ty) (κ : Bool) :
    lenOfIdx (lenPar t j d L) (cntIdx u.1 κ, ncIdx u.2) =
      if κ then lenL t j d L u else lenR t j d L u := by
  obtain ⟨r, S⟩ := u
  cases κ <;> cases r <;> cases S <;>
    simp [lenOfIdx, lenPar, cntIdx, ncIdx, lenL, lenR, ncoef, rOf, lOf, length_unary]

/-! ## The decoding of a question -/

/-- The number of bits of a graph view of the answer-reduced types. -/
abbrev gdA : ℕ := graphDim (Role × LIDT.CL.Ty)

/-- The indices at a graph view and a kind: those of the type it decodes to, `(3, 3)` when it
does not decode. -/
def idxAt (g : Graph.Coord (Role × LIDT.CL.Ty) → 𝔽₂) (κ : Bool) : ℕ × ℕ :=
  ((decodeView arGraph g).map fun p => (cntIdx p.2.1 κ, ncIdx p.2.2)).getD (3, 3)

/-- The finite table: from the bits of a graph view and a kind, the indices. -/
def tabA (p : (Fin gdA → 𝔽₂) × Bool) : ℕ × ℕ :=
  idxAt (pull graphEquiv.toEmbedding p.1) p.2

/-- The parameters of the lengths, from the routine's parameters: `t`, the oracle's readable
count `6 + m + 2ℓ + ◇' + 3r` and linear count `5 + ◇' + 2ℓ + 3◇` (with `◇' = 2ℓ + 3◇ + 6` the
width of an index of `O` and `m` the number of wires), `d + 1` and `M d + 1`. -/
def lenParF : PolyTimeFun ArParams LenPar :=
  let oW := ap₂ append pL (ap₂ append pL (ap₂ append (AnswerReduction.ParRoutine.timesU 3 |>.comp
    pDm) (const (unary 6))))
  let nIn := ap₂ append (ap₂ append pL (const (unary 1))) (ap₂ append (ap₂ append pL
    (const (unary 1))) (ap₂ append (ap₂ append oW (const (unary 1))) (ap₂ append
      ((AnswerReduction.ParRoutine.timesU 3).comp pR) (const (unary 6)))))
  let m := ap₂ append nIn pS
  let rc := ap₂ append (const (unary 6)) (ap₂ append m (ap₂ append pL (ap₂ append pL
    (ap₂ append oW ((AnswerReduction.ParRoutine.timesU 3).comp pR)))))
  let lc := ap₂ append (const (unary 5)) (ap₂ append oW (ap₂ append pL (ap₂ append pL
    ((AnswerReduction.ParRoutine.timesU 3).comp pDm))))
  pT.pair (rc.pair (lc.pair ((ap₂ append pD (const (unary 1))).pair
    (ap₂ append (LowDegree.DegreeArithmetic.mulUnaryProg.comp (pM.pair pD)) (const (unary 1))))))

theorem lenParF_arParams (t j d : ℕ) (L : PcpDims) (e : Data) :
    lenParF (arParams t j d L e) = lenPar t j d L := by
  simp only [lenParF, lenPar, pair_apply, ap₂_apply, comp_apply, const_apply, append_apply,
    pT_arParams, pL_arParams, pDm_arParams, pR_arParams, pS_arParams, pD_arParams, pM_arParams,
    Prod.mk.injEq, true_and]
  refine ⟨unary_ext ?_, unary_ext ?_, unary_ext ?_, unary_ext ?_⟩ <;>
    simp only [List.length_append, length_unary, AnswerReduction.ParRoutine.timesU_apply,
      LowDegree.DegreeArithmetic.mulUnaryProg_apply, rOf, lOf, length_rSlots, length_lSlots,
      PcpDims.m, PcpDims.nIn, PcpDims.oW] <;> ring

/-- The input of the calculator's function: the parameters, the question and the kind. -/
abbrev LenIn := ArParams × BitStr × Bool

/-- **The calculator's function**, on the parameters, the question and the kind. -/
def lenF : PolyTimeFun LenIn Unary :=
  let p := lenParF.comp fst
  let ik := (finiteFunction tabA).comp
    (((Program.readVector gdA).comp (fst.comp snd)).pair (snd.comp snd))
  let cnt := (ArrayProg.getD ([] : Unary)).comp ((fst.comp ik).pair
    ((fst.comp (snd.comp p)).cons ((fst.comp (snd.comp (snd.comp p))).cons
      (const [unary 1]))))
  let nc := (ArrayProg.getD ([] : Unary)).comp ((snd.comp ik).pair
    ((const (unary 1)).cons ((fst.comp (snd.comp (snd.comp (snd.comp p)))).cons
      ((snd.comp (snd.comp (snd.comp (snd.comp p)))).cons (const [])))))
  LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((LowDegree.DegreeArithmetic.mulUnaryProg.comp (cnt.pair nc)).pair (fst.comp p))

theorem getD_unary_length (l : List ℕ) (i : ℕ) :
    ((l.map unary).getD i ([] : Unary)).length = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp [length_unary]
    | succ i => simpa using ih i

theorem length_lenF (p : ArParams) (x : BitStr) (κ : Bool) :
    (lenF (p, x, κ)).length = lenOfIdx (lenParF p) (idxAt (graphOfBits x) κ) := by
  have h1 : (finiteFunction tabA) (Program.readVector gdA x, κ) = idxAt (graphOfBits x) κ := rfl
  simp only [lenF, comp_apply, pair_apply, fst_apply, snd_apply, cons_apply, const_apply,
    ArrayProg.getD_apply, LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary, h1,
    lenOfIdx]
  congr 2
  · have := getD_unary_length [(lenParF p).2.1.length, (lenParF p).2.2.1.length, 1]
      (idxAt (graphOfBits x) κ).1
    simpa [unary_length] using this
  · have := getD_unary_length [1, (lenParF p).2.2.2.1.length, (lenParF p).2.2.2.2.length]
      (idxAt (graphOfBits x) κ).2
    simpa [unary_length] using this

/-! ## The calculator -/

/-- The parameter stage's argument, on `((λ, μ, σ), (n, x, κ))`: `((λ, μ, σ), n)`. -/
def parArg : PolyTimeFun Data Data := ap₂ treePair treeHead (treeHead.comp treeTail)

/-- The calculator's input, read after the parameter stage. -/
def lenRead : PolyTimeFun Data LenIn :=
  (readParams.comp (fieldAt 0)).pair ((Program.readBits.comp (fieldAt 3)).pair
    (Program.rawTruthProg.comp (tailAt 4)))

namespace ArRoutine

variable (R : ArRoutine)

/-- **The calculator's core**, on `((λ, μ, σ), (n, x, κ))`: the parameter stage, then `lenF`. -/
def lenCore : Prog := seqProg (AnswerReduction.stg parArg R.parCore) (lenF.comp lenRead).code

theorem lenCore_closed : R.lenCore.WellScoped 1 :=
  seqProg_closed (AnswerReduction.stg_closed _ R.closed) (PolyTimeFun.closed _)

/-- **The answer-length calculator at `(λ, μ, σ)`**: the core with `(λ, μ, σ)` hardcoded. -/
def lenD (lam mu sigma : ℕ) : Decider :=
  ⟨hardcode R.lenCore (encode ((lam, mu, sigma) : ℕ × ℕ × ℕ)),
    hardcode_wellScoped R.lenCore_closed _⟩

/-- Its program, from `(λ, μ, σ)`, in polynomial time. -/
def lenPF : PolyTimeFun (ℕ × ℕ × ℕ) Prog :=
  (PolyTimeFun.smn (ℕ × ℕ × ℕ)).comp ((const R.lenCore).pair (PolyTimeFun.id _))

theorem lenPF_eq (lam mu sigma : ℕ) : R.lenPF (lam, mu, sigma) = (R.lenD lam mu sigma).prog :=
  rfl

/-- **What the calculator outputs**, on every input: the length of the type the question's graph
view decodes to, at the parameters of the index. -/
theorem lenD_lenIs (lam mu sigma n : ℕ) (x : BitStr) (κ : Bool) :
    LenIs (R.lenD lam mu sigma) n x κ
      (lenOfIdx (lenPar ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
        (R.L lam mu sigma n)) (idxAt (graphOfBits x) κ)) := by
  set X0 : Data := .cons (encode ((lam, mu, sigma) : ℕ × ℕ × ℕ)) (encode (n, x, κ))
  have r1 := AnswerReduction.stg_runs parArg R.closed X0 (encode (R.params lam mu sigma n))
    (by simpa [parArg, X0, encode_prod] using R.parCore_runs lam mu sigma n)
  obtain ⟨t2, -, r2⟩ := (lenF.comp lenRead).computes (.cons (encode (R.params lam mu sigma n)) X0)
  have hr : lenRead (.cons (encode (R.params lam mu sigma n)) X0) =
      (R.params lam mu sigma n, x, κ) := by
    simp only [lenRead, X0, fieldAt, tailAt, encode_prod, pair_apply, comp_apply,
      treeHead_cons, treeTail_cons, readParams_encode, Program.readBits_encode,
      Program.rawTruthProg_encode_bool, PolyTimeFun.id_apply]
  rw [encode_data, comp_apply, hr] at r2
  obtain ⟨t, ht⟩ := AnswerReduction.ParRoutine.seq_runs (PolyTimeFun.closed _) r1 ⟨t2, r2⟩
  refine ⟨_, _, hardcode_time R.lenCore_closed ht, ?_⟩
  rw [← unary_length (lenF _), encode_unary, length_spineList_ofNat, length_lenF, params,
    lenParF_arParams]

/-- **The calculator at a detyped question**: the length of the type the question decodes to,
`0` when it does not decode. -/
theorem lenD_lenIs_question (lam mu sigma n : ℕ) {s : ℕ}
    (q : Detyping.Coord (Role × LIDT.CL.Ty) (Fin s) → 𝔽₂) (κ : Bool) :
    LenIs (R.lenD lam mu sigma) n (toBits (DeciderProgram.vectorEquiv s q)) κ
      (((typeOf arGraph q).map fun u =>
        lenOfIdx (lenPar ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
          (R.d lam mu sigma n) (R.L lam mu sigma n)) (cntIdx u.1 κ, ncIdx u.2)).getD 0) := by
  have h := R.lenD_lenIs lam mu sigma n (toBits (DeciderProgram.vectorEquiv s q)) κ
  rw [show DeciderProgram.vectorEquiv s q = push (registerEquiv s).toEmbedding q from rfl,
    DeciderProgram.graphOfBits_register] at h
  have e : ((typeOf arGraph q).map fun u =>
      lenOfIdx (lenPar ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n)
        (R.d lam mu sigma n) (R.L lam mu sigma n)) (cntIdx u.1 κ, ncIdx u.2)).getD 0 =
      lenOfIdx (lenPar ((R.fam lam mu sigma).t n) ((R.fam lam mu sigma).j n) (R.d lam mu sigma n)
        (R.L lam mu sigma n)) (idxAt (pull Function.Embedding.inl q) κ) := by
    unfold idxAt typeOf
    cases decodeView arGraph (pull Function.Embedding.inl q) with
    | none => simp [lenOfIdx]
    | some p => rfl
  rw [e]
  exact h

/-- **The length half of `TailoredVerifier.MeetsAt`**: the calculator outputs the presented
game's lengths at the detyped questions, at the routine's parameters. -/
theorem lenD_presented (lam mu sigma : ℕ) {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ}
    {Cc : V.Questions n → Circuit}
    {hm : ∀ z, (Cc z).inputs + (Cc z).size = (R.L lam mu sigma n).m} {ℓ : ℕ}
    {P : Bool → Role × LIDT.CL.Ty →
      CLFun (ZMod 2) (Fin (V.sampler.dim n + D ((R.fam lam mu sigma).j n) *
        (R.fam lam mu sigma).t n)) ℓ} {B : ℕ}
    (q : Detyping.Coord (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D ((R.fam lam mu sigma).j n) *
      (R.fam lam mu sigma).t n)) → 𝔽₂) :
    LenIs (R.lenD lam mu sigma) n (toBits (DeciderProgram.vectorEquiv _ q)) false
        ((arPresented (R.d lam mu sigma n) ((R.fam lam mu sigma).dvd n)
          ((R.fam lam mu sigma).sel n) (R.L lam mu sigma n) (R.hLM lam mu sigma n) V n Cc hm P
          B).lenR q) ∧
      LenIs (R.lenD lam mu sigma) n (toBits (DeciderProgram.vectorEquiv _ q)) true
        ((arPresented (R.d lam mu sigma n) ((R.fam lam mu sigma).dvd n)
          ((R.fam lam mu sigma).sel n) (R.L lam mu sigma n) (R.hLM lam mu sigma n) V n Cc hm P
          B).lenL q) := by
  constructor
  · have h := R.lenD_lenIs_question lam mu sigma n q false
    simp only [lenOfIdx_lenPar, Bool.false_eq_true, ite_false] at h
    exact h
  · have h := R.lenD_lenIs_question lam mu sigma n q true
    simp only [lenOfIdx_lenPar, ite_true] at h
    exact h

end ArRoutine

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.AnswerReduction.DeciderCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The running time of the typed answer-reduced decider

Piece AR-3f of `planning/answer-reduction.md`, for `lem:ar-typed-decider`. The decider's eight
stages (`MIPRE/Background/AnswerReduction/ArDecider`) are, in cost: the parameter routine and the
budgets' routine (`parCore_time`, `budCore_time`); four calls to the input sampler through the
universal machine, each on a marginal query of a constant-size header and the oracle half of a
question (`size_margQuery_le`), so that one call costs `Q (c W)^μ` when the oracle halves are at
most `W` long (`PDom.ofCall`); two runs of the PCP verifier and the final verdict,
polynomial-time functions of the context. So the decider's time on `(n, d)` is dominated by
`(C (W + 1)^M X^E)^{μ + 1}` (`typedDecider_time`) whenever `|d|` is, for any `W` above
`Q = (λn + 1)^μ`, `λ`, `σ`, `n` and both input programs' sizes, when the input sampler runs within
`Q (|d| + 1)^μ` and the two questions' oracle halves are at most `W` long — as they are on every
input the detyping compiler hands the decider. No answer is ever handed to the input decider.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun CL CL.Detyping.Program Pipeline SAT Pcp StageProg ParRoutine

/-! ## Sizes -/

/-- **A marginal query is linear in the input.** -/
theorem size_margQuery_le (ℓ : ℕ) (w : Player) (ob : BitStr) (d : Data) (hob : ob.length ≤ d.size) :
    (encode ((1 : ℕ), w, ℓ + 1, ob, ([] : BitStr)) : Data).size ≤ 4 * d.size + 4 * ℓ + 40 := by
  have h1 := esize_bitStr_le ob
  have h2 := esize_nat_le_four (ℓ + 1)
  have h3 : esize w ≤ 3 := by cases w <;> decide
  have h4 : esize (1 : ℕ) ≤ 5 := by decide
  have h5 : esize ([] : BitStr) = 1 := rfl
  simp only [encode_prod, Data.size_cons]
  change esize (1 : ℕ) + (esize w + (esize (ℓ + 1) + (esize ob + esize ([] : BitStr) + 1) + 1) +
    1) + 1 ≤ _
  omega

/-- The cost of one marginal call through the universal machine, before the machine's overhead:
the input sampler's program, the query, and the input sampler's time on it. -/
theorem margCall_pdom (ℓ : ℕ) : ∃ c m e, ∀ {W X K : ℕ} (sp : Prog) (n Q : ℕ) (q : Data)
    (t : ℕ), 1 ≤ X → esize sp ≤ W → n ≤ W → Q ≤ W → q.size + 1 ≤ (4 * ℓ + 44) * (W + 1) →
    t ≤ Q * (q.size + 1) ^ K →
    PDom W X K c m e (esize sp + (Data.cons (encode n) q).size + t) := by
  exact ⟨_, _, _, fun {W X K} sp n Q q t hX hsp hn hQ hq ht => by
    have en := esize_nat_le_four n
    have hq' : q.size + 1 ≤ (4 * ℓ + 44) * (W + 1) ^ 1 * X ^ 0 := by
      simpa only [pow_zero, pow_one, Nat.mul_one] using hq
    have hcall := PDom.ofCall hQ hq' ht
    have hlin : PDom W X K _ _ _ (esize sp + esize n + 1) :=
      PDom.ofAffine (a := 5) (b := 2) (by omega)
    have hqs : PDom W X K _ _ _ q.size :=
      PDom.ofAffine (a := 4 * ℓ + 44) (b := 4 * ℓ + 44) (by nlinarith)
    refine ((hlin.add hX hqs).add hX hcall).of_le ?_
    simp only [Data.size_cons]
    change esize sp + (esize n + q.size + 1) + t ≤ _
    omega⟩

/-- A context grows by one result. -/
theorem next_pdom (c m e c' m' e' : ℕ) : ∃ C M E, ∀ {W X K : ℕ} (x r : Data), 1 ≤ X →
    PDom W X K c m e x.size → PDom W X K c' m' e' r.size → PDom W X K C M E (Data.cons r x).size :=
  ⟨_, _, _, fun x r hX hx hr => by
    simpa only [Data.size_cons, Nat.add_comm r.size] using (hx.add hX hr).add hX (PDom.const 1)⟩

/-- The hardcoded data `(S̄, D̄, λ, μ, σ)`, at `K = μ`. -/
theorem hdat_pdom : ∃ c m e, ∀ {W X K : ℕ} (sp dp : Prog) (lam sigma : ℕ), 1 ≤ X →
    esize sp ≤ W → esize dp ≤ W → lam ≤ W → sigma ≤ W →
    PDom W X K c m e (encode (sp, dp, lam, K, sigma) : Data).size := by
  exact ⟨_, _, _, fun {W X K} sp dp lam sigma hX hsp hdp hl hs => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four K
    have es := esize_nat_le_four sigma
    refine (pdLin hX (by omega : esize sp + esize dp + (4 * lam + 1) + (4 * K + 1) +
      (4 * sigma + 1) + 4 ≤ 40 * W + 40 * (K + 1) + 40)).of_le ?_
    simp only [encode_prod, Data.size_cons]
    change esize sp + (esize dp + (esize lam + (esize K + esize sigma + 1) + 1) + 1) + 1 ≤ _
    omega⟩

/-- The index and the rest of the input. -/
theorem input_pdom (cd md ed : ℕ) : ∃ c m e, ∀ {W X K : ℕ} (n : ℕ) (d : Data), 1 ≤ X →
    n ≤ W → PDom W X K cd md ed d.size → PDom W X K c m e (Data.cons (encode n) d).size := by
  exact ⟨_, _, _, fun {W X K} n d hX hn hd => by
    have en := esize_nat_le_four n
    refine ((PDom.ofAffine (a := 4) (b := 2) (by omega : esize n + 1 ≤ 4 * W + 2)).add hX
      hd).of_le ?_
    simp only [Data.size_cons]
    change esize n + d.size + 1 ≤ _
    omega⟩

/-- **The running time of the typed answer-reduced decider**, on every input `(n, d)` whose size is
dominated and whose two question fields have oracle halves no longer than `W` — as the detyped
decider's inputs have: their oracle halves are the input sampler's questions. -/
theorem typedDecider_time (ℓ : ℕ) (PD : PcpDecider) (R : Polynomial ℕ) (cd md ed : ℕ) :
    ∃ C M E, ∀ {W X : ℕ} (V : Verifier (ℓ + 1)) (lam mu sigma n : ℕ), ParamsBound PD R →
    1 ≤ X → arQ lam mu n ≤ W → lam ≤ W → sigma ≤ W → n ≤ W → esize V.sampler.prog ≤ W →
    esize V.decider.prog ≤ W → V.sampler.TimeBoundAt n (arQ lam mu n) mu →
    ∀ d : Data, PDom W X mu cd md ed d.size →
    (readBits (treeHead (treeTail d))).length ≤ W + (dB PD lam mu sigma n).length →
    (readBits (treeHead (treeTail (treeTail (treeTail d))))).length ≤
      W + (dB PD lam mu sigma n).length →
    ∃ r t, PDom W X mu C M E t ∧
      (typedDecider PD V lam mu sigma).prog.Runs (.cons (encode n) d) r t := by
  obtain ⟨cH, mH, eH, hH⟩ := hdat_pdom
  obtain ⟨cI, mI, eI, hI⟩ := input_pdom cd md ed
  obtain ⟨c0, m0, e0, h0⟩ := next_pdom cI mI eI cH mH eH
  obtain ⟨cp, mp, ep, hp⟩ := parCore_time PD R
  obtain ⟨c1, m1, e1, h1⟩ := PRuns.stage (ap₂ treePair (argPar 0) (PolyTimeFun.id Data))
    postKeep c0 m0 e0 cp mp ep
  obtain ⟨x1c, x1m, x1e, hx1⟩ := next_pdom c0 m0 e0 cp mp ep
  obtain ⟨cb, mb, eb, hb⟩ := budCore_time
  obtain ⟨c2, m2, e2, h2⟩ := PRuns.stage (ap₂ treePair (argPar 1) (PolyTimeFun.id Data))
    postKeep x1c x1m x1e cb mb eb
  obtain ⟨x2c, x2m, x2e, hx2⟩ := next_pdom x1c x1m x1e cb mb eb
  obtain ⟨cm, mm, em, hm⟩ := margCall_pdom ℓ
  obtain ⟨cu, mu', eu, hu⟩ := PRuns.univ cm mm em
  obtain ⟨c3, m3, e3, h3⟩ := PRuns.stage (ap₂ treePair (argMarg ℓ 2 2 .alice) (PolyTimeFun.id Data))
    postKeep x2c x2m x2e cu mu' eu
  obtain ⟨x3c, x3m, x3e, hx3⟩ := next_pdom x2c x2m x2e cu mu' eu
  obtain ⟨c4, m4, e4, h4⟩ := PRuns.stage (ap₂ treePair (argMarg ℓ 3 2 .bob) (PolyTimeFun.id Data))
    postKeep x3c x3m x3e cu mu' eu
  obtain ⟨x4c, x4m, x4e, hx4⟩ := next_pdom x3c x3m x3e cu mu' eu
  obtain ⟨c5, m5, e5, h5⟩ := PRuns.stage (ap₂ treePair (argMarg ℓ 4 4 .alice) (PolyTimeFun.id Data))
    postKeep x4c x4m x4e cu mu' eu
  obtain ⟨x5c, x5m, x5e, hx5⟩ := next_pdom x4c x4m x4e cu mu' eu
  obtain ⟨c6, m6, e6, h6⟩ := PRuns.stage (ap₂ treePair (argMarg ℓ 5 4 .bob) (PolyTimeFun.id Data))
    postKeep x5c x5m x5e cu mu' eu
  obtain ⟨x6c, x6m, x6e, hx6⟩ := next_pdom x5c x5m x5e cu mu' eu
  obtain ⟨a7c, a7m, a7e, ha7⟩ := PRuns.ptf_size (argVer 6 2 1 5 3 2) x6c x6m x6e
  obtain ⟨v7c, v7m, v7e, hv7⟩ := PRuns.ptf PD.verify a7c a7m a7e
  obtain ⟨c7, m7, e7, h7⟩ := PRuns.stage (ap₂ treePair (argVer 6 2 1 5 3 2) (PolyTimeFun.id Data))
    postKeep x6c x6m x6e v7c v7m v7e
  obtain ⟨x7c, x7m, x7e, hx7⟩ := next_pdom x6c x6m x6e v7c v7m v7e
  obtain ⟨a8c, a8m, a8e, ha8⟩ := PRuns.ptf_size (argVer 7 4 3 6 2 1) x7c x7m x7e
  obtain ⟨v8c, v8m, v8e, hv8⟩ := PRuns.ptf PD.verify a8c a8m a8e
  obtain ⟨c8, m8, e8, h8⟩ := PRuns.stage (ap₂ treePair (argVer 7 4 3 6 2 1) (PolyTimeFun.id Data))
    postKeep x7c x7m x7e v8c v8m v8e
  obtain ⟨x8c, x8m, x8e, hx8⟩ := next_pdom x7c x7m x7e v8c v8m v8e
  obtain ⟨cf, mf, ef, hf⟩ := PRuns.ptf (verdictP.comp readV) x8c x8m x8e
  exact ⟨_, _, _, fun {W X} V lam mu sigma n hR hX hQ hl hs hn hsp hdp hS d hd hxd hyd => by
    have hu' := selfUniversal.closed
    have hv' := PD.verify.closed
    set H : Data := encode (V.sampler.prog, V.decider.prog, lam, mu, sigma) with hHdef
    have pH : PDom W X mu cH mH eH H.size :=
      hH V.sampler.prog V.decider.prog lam sigma hX hsp hdp hl hs
    have pI : PDom W X mu cI mI eI (Data.cons (encode n) d).size :=
      hI n d hX hn hd
    set X0 : Data := .cons H (.cons (encode n) d) with hX0def
    have pX0 : PDom W X mu c0 m0 e0 X0.size := h0 _ _ hX pI pH
    -- stage 1
    have hpre1 : (ap₂ treePair (argPar 0) (PolyTimeFun.id Data)) X0 =
        .cons (.cons (encode (lam, mu, sigma)) (encode n)) X0 := by
      simp [argPar, lmsD, hdat, inp, X0, H, encode_prod]
    have P1 := hp (W := W) (X := X) hR lam mu sigma n hX hQ hl hs hn
    have S1 := h1 (ParRoutine.core_closed PD) X0 _ X0 _ hX hpre1 pX0 P1
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S1
    set X1 : Data := .cons ((family PD lam mu sigma).pd n) X0 with hX1def
    have pX1 : PDom W X mu x1c x1m x1e X1.size := hx1 _ _ hX pX0 P1.size_le
    -- stage 2
    have hpre2 : (ap₂ treePair (argPar 1) (PolyTimeFun.id Data)) X1 =
        .cons (.cons (encode (lam, mu, sigma)) (encode n)) X1 := by
      simp [argPar, lmsD, hdat, inp, X1, X0, H, encode_prod]
    have P2 := hb (W := W) (X := X) lam mu sigma n hX hQ hl hs hn
    have S2 := h2 budCore_closed X1 _ X1 _ hX hpre2 pX1 P2
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S2
    set X2 : Data := .cons (encode (arQ lam mu n, tPcp lam mu n)) X1 with hX2def
    have pX2 : PDom W X mu x2c x2m x2e X2.size := hx2 _ _ hX pX1 P2.size_le
    -- stages 3 to 6: the marginals
    have marg : ∀ (j i : ℕ) (w : Player) (Xj : Data),
        spD j Xj = encode V.sampler.prog → inp j 0 Xj = encode n →
        pdD j Xj = (family PD lam mu sigma).pd n →
        (readBits (inp j i Xj)).length ≤ W + (dB PD lam mu sigma n).length →
        ∃ r, PRuns W X mu cu mu' eu selfUniversal.univ (argMarg ℓ j i w Xj) r := by
      intro j i w Xj hspj hnj hpdj hlen
      rw [argMarg_general V n j i w Xj hspj hnj]
      set q : Data := encode ((1 : ℕ), w, ℓ + 1, oBits j i Xj, ([] : BitStr))
      have hob : (oBits j i Xj).length ≤ W := by
        obtain ⟨-, -, hdim⟩ := pdD_eq PD lam mu sigma n Xj hpdj
        simp only [oBits, comp_apply, pair_apply, hdim, leftBP_apply, qBits, List.length_take]
        omega
      have hq : q.size + 1 ≤ (4 * ℓ + 44) * (W + 1) := by
        have : q.size ≤ 4 * W + 4 * ℓ + 40 := by
          have h := esize_bitStr_le (oBits j i Xj)
          have h2 := esize_nat_le_four (ℓ + 1)
          have h3 : esize w ≤ 3 := by cases w <;> decide
          have h4 : esize (1 : ℕ) ≤ 5 := by decide
          have h5 : esize ([] : BitStr) = 1 := rfl
          simp only [q, encode_prod, Data.size_cons]
          change esize (1 : ℕ) + (esize w + (esize (ℓ + 1) + (esize (oBits j i Xj) +
            esize ([] : BitStr) + 1) + 1) + 1) + 1 ≤ _
          omega
        nlinarith
      obtain ⟨r, t, ht, hr⟩ := hS q
      exact ⟨r, hu V.sampler.prog (.cons (encode n) q) r t hX hr
        (hm V.sampler.prog n (arQ lam mu n) q t hX hsp hn hQ hq ht)⟩
    obtain ⟨rxA, P3⟩ := marg 2 2 .alice X2
      (by simp [spD, hdat, X2, X1, X0, H, encode_prod]) (by simp [inp, X2, X1, X0])
      (by simp [pdD, res, X2, X1]) (by simpa [inp, X2, X1, X0, tails, comp_apply] using hxd)
    have S3 := h3 hu' X2 _ X2 _ hX (by simp) pX2 P3
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S3
    set X3 : Data := .cons rxA X2 with hX3def
    have pX3 : PDom W X mu x3c x3m x3e X3.size := hx3 _ _ hX pX2 P3.size_le
    obtain ⟨rxB, P4⟩ := marg 3 2 .bob X3
      (by simp [spD, hdat, X3, X2, X1, X0, H, encode_prod]) (by simp [inp, X3, X2, X1, X0])
      (by simp [pdD, res, X3, X2, X1]) (by simpa [inp, X3, X2, X1, X0, tails, comp_apply] using hxd)
    have S4 := h4 hu' X3 _ X3 _ hX (by simp) pX3 P4
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S4
    set X4 : Data := .cons rxB X3 with hX4def
    have pX4 : PDom W X mu x4c x4m x4e X4.size := hx4 _ _ hX pX3 P4.size_le
    obtain ⟨ryA, P5⟩ := marg 4 4 .alice X4
      (by simp [spD, hdat, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [inp, X4, X3, X2, X1, X0]) (by simp [pdD, res, X4, X3, X2, X1])
      (by simpa [inp, X4, X3, X2, X1, X0, tails, comp_apply] using hyd)
    have S5 := h5 hu' X4 _ X4 _ hX (by simp) pX4 P5
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S5
    set X5 : Data := .cons ryA X4 with hX5def
    have pX5 : PDom W X mu x5c x5m x5e X5.size := hx5 _ _ hX pX4 P5.size_le
    obtain ⟨ryB, P6⟩ := marg 5 4 .bob X5
      (by simp [spD, hdat, X5, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [inp, X5, X4, X3, X2, X1, X0]) (by simp [pdD, res, X5, X4, X3, X2, X1])
      (by simpa [inp, X5, X4, X3, X2, X1, X0, tails, comp_apply] using hyd)
    have S6 := h6 hu' X5 _ X5 _ hX (by simp) pX5 P6
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S6
    set X6 : Data := .cons ryB X5 with hX6def
    have pX6 : PDom W X mu x6c x6m x6e X6.size := hx6 _ _ hX pX5 P6.size_le
    -- stages 7 and 8: the game checks
    obtain ⟨c7i, e7⟩ : ∃ c : PcpInput, argVer 6 2 1 5 3 2 X6 = encode c :=
      ⟨_, argVer_general V 6 2 1 5 3 2 X6
        (by simp [dpD, hdat, X6, X5, X4, X3, X2, X1, X0, H, encode_prod])⟩
    have pa7 : PDom W X mu a7c a7m a7e (esize c7i) := by
      have := ha7 (W := W) (K := mu) X6 hX pX6
      rw [e7] at this
      exact this
    have P7 := hv7 (W := W) (X := X) (K := mu) c7i hX pa7
    rw [← e7] at P7
    have S7 := h7 hv' X6 _ X6 _ hX (by simp) pX6 P7
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S7
    set X7 : Data := .cons (encode (PD.verify c7i)) X6 with hX7def
    have pX7 : PDom W X mu x7c x7m x7e X7.size := hx7 _ _ hX pX6 P7.size_le
    obtain ⟨c8i, e8⟩ : ∃ c : PcpInput, argVer 7 4 3 6 2 1 X7 = encode c :=
      ⟨_, argVer_general V 7 4 3 6 2 1 X7
        (by simp [dpD, hdat, X7, X6, X5, X4, X3, X2, X1, X0, H, encode_prod])⟩
    have pa8 : PDom W X mu a8c a8m a8e (esize c8i) := by
      have := ha8 (W := W) (K := mu) X7 hX pX7
      rw [e8] at this
      exact this
    have P8 := hv8 (W := W) (X := X) (K := mu) c8i hX pa8
    rw [← e8] at P8
    have S8 := h8 hv' X7 _ X7 _ hX (by simp) pX7 P8
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S8
    set X8 : Data := .cons (encode (PD.verify c8i)) X7 with hX8def
    have pX8 : PDom W X mu x8c x8m x8e X8.size := hx8 _ _ hX pX7 P8.size_le
    -- the verdict
    have P9 := hf (W := W) (X := X) (K := mu) X8 hX pX8
    rw [encode_data] at P9
    have hc := PolyTimeFun.closed (verdictP.comp readV)
    have Pcore := PRuns.seq hX (seqProg_closed (stg_closed _ budCore_closed) <|
        seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hu') <|
        seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hu') <|
        seqProg_closed (stg_closed _ hv') <| seqProg_closed (stg_closed _ hv') hc) S1 <|
      PRuns.seq hX (seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hu') <|
        seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hu') <|
        seqProg_closed (stg_closed _ hv') <| seqProg_closed (stg_closed _ hv') hc) S2 <|
      PRuns.seq hX (seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hu') <|
        seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hv') <|
        seqProg_closed (stg_closed _ hv') hc) S3 <|
      PRuns.seq hX (seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hu') <|
        seqProg_closed (stg_closed _ hv') <| seqProg_closed (stg_closed _ hv') hc) S4 <|
      PRuns.seq hX (seqProg_closed (stg_closed _ hu') <| seqProg_closed (stg_closed _ hv') <|
        seqProg_closed (stg_closed _ hv') hc) S5 <|
      PRuns.seq hX (seqProg_closed (stg_closed _ hv') <| seqProg_closed (stg_closed _ hv') hc) S6 <|
      PRuns.seq hX (seqProg_closed (stg_closed _ hv') hc) S7 <|
      PRuns.seq hX hc S8 P9
    obtain ⟨t, ht, hr⟩ := PRuns.hardcode hX (core_closed PD ℓ) (show PRuns _ _ _ _ _ _ (core PD ℓ)
      (.cons H (.cons (encode n) d)) _ from Pcore) pH pI
    exact ⟨_, t, ht, hr⟩⟩

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.SamplerCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The running time of the typed answer-reduced sampler

Piece AR-3f of `planning/answer-reduction.md`, for `lem:ar-typed-sampler`. The typed sampler is
the product of the oracularized sampler of the input sampler and the directly answered PCP
sampler, whose parameters the routine `parProg` computes
(`MIPRE/Background/AnswerReduction/ArSampler`).
Its time at index `n` is dominated by `(C (W + 1)^M)^{μ + 1}` at degree `E (μ + 1)`
(`typedSampler_time`) for any `W` above `Q = (λn + 1)^μ`, `λ`, `σ`, `n` and the input sampler's
size, when the input sampler runs within `Q (|d| + 1)^μ`: the product's accounting
(`CL.ProductSampler.prog_time`) with the oracularized sampler's (`oracleSampler_timeBound`) and the
routine's (`parProg_time`).
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost CL Pipeline SAT Pcp

/-- The sizes of the two programs the product hardcodes are dominated. -/
theorem progs_size_pdom (PD : PcpDecider) : ∃ c m e, ∀ {W X : ℕ} (sp : Prog) (lam mu sigma : ℕ),
    1 ≤ X → esize sp ≤ W → lam ≤ W → sigma ≤ W →
    PDom W X mu c m e (esize (OracleSampler.prog sp) + esize (parProg PD lam mu sigma)) := by
  exact ⟨_, _, _, fun {W X} sp lam mu sigma hX hsp hl hs => by
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    have h1 : esize (OracleSampler.prog sp) = esize OracleSampler.core + esize sp + 35 :=
      esize_hardcode _ _
    have h2 : esize (parProg PD lam mu sigma) =
        esize (ParRoutine.core PD) + (encode (lam, mu, sigma) : Data).size + 35 :=
      esize_hardcode _ _
    have h3 : (encode (lam, mu, sigma) : Data).size =
        esize lam + (esize mu + esize sigma + 1) + 1 := by
      simp only [encode_prod, Data.size_cons]; rfl
    rw [h1, h2, h3]
    exact ((PDom.const (esize OracleSampler.core + esize (ParRoutine.core PD) + 80)).add hX
      (pdLin hX (by omega : esize sp + (4 * lam + 1) + (4 * mu + 1) + (4 * sigma + 1) ≤
        40 * W + 40 * (mu + 1) + 40))).of_le (by omega)⟩

/-- **The running time of the typed answer-reduced sampler.** -/
theorem typedSampler_time (ℓ : ℕ) (PD : PcpDecider) (R : Polynomial ℕ) : ∃ C M E, ∀ {W : ℕ}
    (S : Sampler (ℓ + 1)) (lam mu sigma n : ℕ), ParamsBound PD R →
    arQ lam mu n ≤ W → lam ≤ W → sigma ≤ W → n ≤ W → esize S.prog ≤ W →
    S.TimeBoundAt n (arQ lam mu n) mu →
    (typedSampler S PD lam mu sigma).TimeBoundAt n ((C * (W + 1) ^ M) ^ (mu + 1))
      (E * (mu + 1)) := by
  obtain ⟨cp, mp, ep, hpp⟩ := parProg_time PD R
  obtain ⟨cs, ms, es, hsz⟩ := progs_size_pdom PD
  obtain ⟨cO, mO, eO, hO⟩ := OracleSampler.oracleSampler_timeBound
  obtain ⟨C, M, E, hP⟩ := ProductSampler.prog_time answerProg dimProg (ℓ + 1) cp mp ep cs ms es
    cO mO eO
  exact ⟨C, M, E, fun {W} S lam mu sigma n hR hQ hl hs hn hSz hS d => by
    obtain ⟨r, t, hPD, hrun⟩ := hP (W := W) (K := mu) (OracleSampler.prog S.prog)
      (parProg PD lam mu sigma) n ((family PD lam mu sigma).pd n) (cO * (W + 1) ^ mO) hn
      (fun hX => hpp hR lam mu sigma n hX hQ hl hs hn)
      (fun hX => hsz S.prog lam mu sigma hX hSz hl hs) le_rfl
      (hO S n (arQ lam mu n) mu W hQ hSz hn hS) d
    exact ⟨r, t, hPD.le_final, hrun⟩⟩

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.Construction -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The answer-reduced verifier

Piece AR-3f of `planning/answer-reduction.md`, concluded: the output of answer reduction as a
normal form verifier (`arVerifier`), the typed answer-reduced verifier through the detyping
compiler at the answer cut `cutVal` (`arCut`); its programs as polynomial-time functions of the
input programs and `(λ, μ, σ)` (`arSamplerProg`, `arCompute`), the sampler's of the input sampler's
alone; and its complexity clause (`arVerifier_within`), the `within` field of the
`AnswerReduction` contract.

The answer cut `32 (k + 1)(m' + 7)^2` is above the length `4 (k + 1) cnt + 1` of the encoding of
every well-formed answer, `cnt ≤ (m' + 6)(7 m' + 1)` field elements of `k` bits
(`MIPRE/Background/AnswerReduction/AnswerFormat`), which completeness (AR-4) needs; and it is
polynomial in the PCP's parameters, which the complexity clause needs.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun CL CL.Detyping.Program Pipeline SAT Pcp StageProg

/-! ## The answer cut -/

/-- The answer cut, `32 (k + 1)(m' + 7)^2`. -/
def cutVal (P : PcpParams) : ℕ := 32 * ((P.k + 1) * (P.m' + 7) * (P.m' + 7))

/-- The answer cut, from the parameters `pd n`, twice. -/
def cutP : PolyTimeFun Data (ℕ × ℕ) :=
  let k1 : PolyTimeFun Data Unary := (const ()).cons (readU.comp treeHead)
  let m7 : PolyTimeFun Data Unary :=
    ap₂ append (readU.comp (treeHead.comp treeTail)) (const (unary 7))
  let L : PolyTimeFun Data Unary := (ParRoutine.timesU 32).comp
    (LowDegree.DegreeArithmetic.mulUnaryProg.comp
      ((LowDegree.DegreeArithmetic.mulUnaryProg.comp (k1.pair m7)).pair m7))
  let Ln : PolyTimeFun Data ℕ := addUnary.comp ((const 0).pair L)
  Ln.pair Ln

variable (PD : PcpDecider) (lam mu sigma : ℕ)

theorem cutP_pd (n : ℕ) :
    cutP ((family PD lam mu sigma).pd n) =
      (cutVal (arPar PD lam mu sigma n), cutVal (arPar PD lam mu sigma n)) := by
  obtain ⟨h1, h2, -⟩ := pd_heads PD lam mu sigma n
  simp only [cutP, pair_apply, comp_apply, addUnary_apply, const_apply, cons_apply, h1, h2,
    ap₂_apply, append_apply, ParRoutine.timesU_apply, LowDegree.DegreeArithmetic.mulUnaryProg_apply,
    length_unary, List.length_cons, List.length_append, cutVal]
  simp [unary]

/-- The cutoff program: the parameter routine, then `cutP`. -/
def cutProg : Prog := seqProg (parProg PD lam mu sigma) cutP.code

/-- **The cutoff program of answer reduction**: both cuts `cutVal`. -/
def arCut : CL.Detyping.CutoffProgram where
  inner n := cutVal (arPar PD lam mu sigma n)
  outer n := cutVal (arPar PD lam mu sigma n)
  prog := cutProg PD lam mu sigma
  closed := seqProg_closed (parProg_closed PD lam mu sigma) cutP.closed
  runs n := by
    obtain ⟨t, h⟩ := parProg_runs PD lam mu sigma n
    obtain ⟨t', -, h'⟩ := cutP.computes ((family PD lam mu sigma).pd n)
    rw [encode_data, cutP_pd] at h'
    exact ⟨_, seqProg_runs cutP.closed h h'⟩

/-! ## The verifier -/

/-- **The answer-reduced verifier** of `V` at `(λ, μ, σ)`: the typed answer-reduced verifier
through the detyping compiler, at the cutoff `arCut`. -/
def arVerifier {ℓ : ℕ} (V : Verifier (ℓ + 1)) : Verifier (level ℓ + 2) :=
  CL.Detyping.DeciderProgram.verifier graph (typedSampler V.sampler PD lam mu sigma)
    (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) (by unfold level; omega)
    (total PD V lam mu sigma)

/-! ## The programs, in polynomial time -/

/-- The parameter routine's program, from `(λ, μ, σ)`. -/
def parPF : PolyTimeFun (ℕ × ℕ × ℕ) Prog :=
  (PolyTimeFun.smn (ℕ × ℕ × ℕ)).comp ((const (ParRoutine.core PD)).pair (PolyTimeFun.id _))

/-- The typed sampler's program, from the input sampler's and `(λ, μ, σ)`. -/
def typedPF (ℓ : ℕ) : PolyTimeFun (Prog × ℕ × ℕ × ℕ) Prog :=
  (PolyTimeFun.smn (Prog × ℕ × Prog)).comp
    ((const (ProductSampler.core answerProg dimProg)).pair
      ((OracleSampler.samplerProgFun.comp fst).pair ((const (ℓ + 1)).pair ((parPF PD).comp snd))))

/-- **The answer-reduced sampler's program**, from the input sampler's and `(λ, μ, σ)`. -/
def arSamplerProg (ℓ : ℕ) : PolyTimeFun (Prog × ℕ × ℕ × ℕ) Prog :=
  (ProgBuild.routeOneCallF (CL.Detyping.Program.route graph)
    (CL.Detyping.Program.post (CL.Detyping.graphDim ArTy))).comp (typedPF PD ℓ)

theorem arSamplerProg_eq {ℓ : ℕ} (V : Verifier (ℓ + 1)) :
    arSamplerProg PD ℓ (V.sampler.prog, lam, mu, sigma) =
      (arVerifier PD lam mu sigma V).sampler.prog := rfl

/-- The typed decider's program, from the input programs and `(λ, μ, σ)`. -/
def typedDPF (ℓ : ℕ) : PolyTimeFun ((Prog × Prog) × ℕ × ℕ × ℕ) Prog :=
  (PolyTimeFun.smn (Prog × Prog × ℕ × ℕ × ℕ)).comp ((const (core PD ℓ)).pair
    ((fst.comp fst).pair ((snd.comp fst).pair snd)))

/-- The cutoff program, from `(λ, μ, σ)`. -/
def cutPF : PolyTimeFun (ℕ × ℕ × ℕ) Prog :=
  ProgBuild.letF.comp ((parPF PD).pair (const cutP.code))

/-- **The answer-reduced decider's program** (`ComputeAnsVerifier`), from the input programs and
`(λ, μ, σ)`. -/
def arCompute (ℓ : ℕ) : PolyTimeFun ((Prog × Prog) × ℕ × ℕ × ℕ) Prog :=
  ProgBuild.letF.comp
    (((ProgBuild.routeOneCallF CL.Detyping.DeciderProgram.dimensionRoute
        CL.Detyping.DeciderProgram.pairPost).comp ((typedPF PD ℓ).comp ((fst.comp fst).pair snd))).pair
      (ProgBuild.letF.comp
        (((ProgBuild.routeOneCallF CL.Detyping.DeciderProgram.cutoffRoute
            CL.Detyping.DeciderProgram.pairPost).comp ((cutPF PD).comp snd)).pair
          ((ProgBuild.routeOneCallF (CL.Detyping.DeciderProgram.route graph)
            CL.Detyping.DeciderProgram.post).comp (typedDPF PD ℓ)))))

theorem arCompute_eq {ℓ : ℕ} (V : Verifier (ℓ + 1)) :
    arCompute PD ℓ ((V.sampler.prog, V.decider.prog), lam, mu, sigma) =
      (arVerifier PD lam mu sigma V).decider.prog := rfl

/-- **The sampler depends only on the input sampler** and `(λ, μ, σ)`
(`lem:ar-sampler-independence`). -/
theorem arVerifier_sampler {ℓ : ℕ} (V V' : Verifier (ℓ + 1)) (h : V.sampler = V'.sampler) :
    (arVerifier PD lam mu sigma V).sampler = (arVerifier PD lam mu sigma V').sampler := by
  simp only [arVerifier, CL.Detyping.DeciderProgram.verifier, h]

/-! ## The complexity clause -/

section Within

variable (R : Polynomial ℕ)

/-- The cutoff program's time. -/
theorem arCut_time : ∃ c m e, ∀ {W X : ℕ}, ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → lam ≤ W → sigma ≤ W → n ≤ W →
    PRuns W X mu c m e (arCut PD lam mu sigma).prog (encode n)
      (encode ((arCut PD lam mu sigma).inner n, (arCut PD lam mu sigma).outer n)) := by
  obtain ⟨cp, mp, ep, hp⟩ := parProg_time PD R
  obtain ⟨cc, mc, ec, hc⟩ := PRuns.ptf cutP cp mp ep
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n hX hQ hl hs hn => by
    have P1 := hp (W := W) (X := X) hR lam mu sigma n hX hQ hl hs hn
    have P2 := hc (W := W) (X := X) (K := mu) ((family PD lam mu sigma).pd n) hX P1.size_le
    rw [encode_data, cutP_pd] at P2
    exact PRuns.seq hX cutP.closed P1 P2⟩

/-- The PCP's parameters, in the form the cut and the dimension use. -/
theorem parA_pdom : ∃ c m e, ∀ {W X : ℕ}, ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → sigma ≤ W → n ≤ W →
    PDom W X mu c m e (20 * ((arPar PD lam mu sigma n).k + (arPar PD lam mu sigma n).m +
      (arPar PD lam mu sigma n).s) + 20) := by
  obtain ⟨c, m, e, h⟩ := params_pdom PD R
  exact ⟨c, m, e, fun hR lam mu sigma n hX hQ hs hn => h hR lam mu sigma n hX hQ hs hn⟩

/-- The answer cut is dominated. -/
theorem cutVal_pdom : ∃ c m e, ∀ {W X : ℕ}, ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → sigma ≤ W → n ≤ W → PDom W X mu c m e (cutVal (arPar PD lam mu sigma n)) := by
  obtain ⟨c, m, e, h⟩ := parA_pdom PD R
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n hX hQ hs hn => by
    have hA := h (W := W) (X := X) hR lam mu sigma n hX hQ hs hn
    set P := arPar PD lam mu sigma n
    have h1 : P.k + 1 ≤ 20 * (P.k + P.m + P.s) + 20 := by omega
    have h2 : P.m' + 7 ≤ 20 * (P.k + P.m + P.s) + 20 := by simp only [PcpParams.m']; omega
    refine ((PDom.const 32).mul (hA.pow 3)).of_le ?_
    simp only [cutVal]
    refine Nat.mul_le_mul_left _ ?_
    calc (P.k + 1) * (P.m' + 7) * (P.m' + 7)
        ≤ (20 * (P.k + P.m + P.s) + 20) * (20 * (P.k + P.m + P.s) + 20) *
          (20 * (P.k + P.m + P.s) + 20) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
      _ = _ := by ring⟩

/-- The PCP half's width is dominated. -/
theorem pcpWidth_pdom : ∃ c m e, ∀ {W X : ℕ}, ParamsBound PD R → ∀ (lam mu sigma n : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → sigma ≤ W → n ≤ W →
    PDom W X mu c m e (pcpDim (arPar PD lam mu sigma n) * (arPar PD lam mu sigma n).k) := by
  obtain ⟨c, m, e, h⟩ := parA_pdom PD R
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n hX hQ hs hn => by
    have hA := h (W := W) (X := X) hR lam mu sigma n hX hQ hs hn
    set P := arPar PD lam mu sigma n
    refine (hA.pow 2).of_le ?_
    rw [pcpDim_eq]
    calc (10 * P.m + 2 * P.s + 16) * P.k
        ≤ (20 * (P.k + P.m + P.s) + 20) * (20 * (P.k + P.m + P.s) + 20) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring⟩

/-- A bound on the size of the answer-reduced types' encodings. -/
theorem exists_esize_arTy_le : ∃ c, ∀ u : ArTy, esize u ≤ c :=
  ⟨Finset.univ.sup (fun u : ArTy => esize u), fun u => Finset.le_sup (Finset.mem_univ u)⟩

/-- The typed inputs the router hands the typed decider are dominated. -/
theorem typedArg_pdom : ∃ c m e, ∀ {W X : ℕ}, ParamsBound PD R → ∀ (lam mu sigma n s : ℕ),
    1 ≤ X → arQ lam mu n ≤ W → sigma ≤ W → n ≤ W →
    s ≤ W + pcpDim (arPar PD lam mu sigma n) * (arPar PD lam mu sigma n).k →
    ∀ (u v : ArTy) (x y a b : BitStr), x.length = s → y.length = s →
    a.length ≤ cutVal (arPar PD lam mu sigma n) → b.length ≤ cutVal (arPar PD lam mu sigma n) →
    PDom W X mu c m e (encode (u, x, v, y, a, b) : Data).size := by
  obtain ⟨cA, hA⟩ := exists_esize_arTy_le
  obtain ⟨cw, mw, ew, hw⟩ := pcpWidth_pdom PD R
  obtain ⟨cc, mc, ec, hc⟩ := cutVal_pdom PD R
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n s hX hQ hs hn hsw u v x y a b hx hy ha hb => by
    have pw := hw (W := W) (X := X) hR lam mu sigma n hX hQ hs hn
    have pc := hc (W := W) (X := X) hR lam mu sigma n hX hQ hs hn
    have pW : PDom W X mu 1 1 0 W := PDom.ofLeW le_rfl
    have e1 := esize_bitStr_le x
    have e2 := esize_bitStr_le y
    have e3 := esize_bitStr_le a
    have e4 := esize_bitStr_le b
    have hu := hA u
    have hv := hA v
    refine ((((PDom.const 8).mul (pW.add hX pw)).add hX ((PDom.const 8).mul pc)).add hX
      (PDom.const (2 * cA + 10))).of_le ?_
    simp only [encode_prod, Data.size_cons]
    change esize u + (esize x + (esize v + (esize y + (esize a + esize b + 1) + 1) + 1) + 1) + 1 ≤ _
    omega⟩

/-- The detyped sampler's dimension is dominated. -/
theorem dim_pdom : ∃ c m e, ∀ {W X : ℕ}, ParamsBound PD R → ∀ (lam mu sigma n d : ℕ), 1 ≤ X →
    arQ lam mu n ≤ W → sigma ≤ W → n ≤ W → d ≤ W →
    PDom W X mu c m e (CL.Detyping.graphDim ArTy + (d +
      pcpDim (arPar PD lam mu sigma n) * (arPar PD lam mu sigma n).k)) := by
  obtain ⟨cw, mw, ew, hw⟩ := pcpWidth_pdom PD R
  exact ⟨_, _, _, fun {W X} hR lam mu sigma n d hX hQ hs hn hd => by
    have pw := hw (W := W) (X := X) hR lam mu sigma n hX hQ hs hn
    exact ((PDom.const (CL.Detyping.graphDim ArTy)).add hX ((PDom.ofLeW hd).add hX pw))⟩

/-- A monomial bound below the output bound. -/
theorem pow_le_pow_of_le {W K c m C M : ℕ} (hc : c ≤ C) (hm : m ≤ M) :
    (c * (W + 1) ^ m) ^ (K + 1) ≤ (C * (W + 1) ^ M) ^ (K + 1) :=
  Nat.pow_le_pow_left (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hm)) _

/-- **The output bounds of answer reduction**: the complexity clause (`arVerifier_within`), and
the answer cut below the same output bound, which completeness needs. -/
theorem arVerifier_bounds (ℓ : ℕ) (hR : ParamsBound PD R) : ∃ (bound : Polynomial ℕ) (deg : ℕ),
    (∀ (V : Verifier (ℓ + 1)) (lam mu sigma n : ℕ), V.Within n (inBudget lam mu n) →
      V.size ≤ sigma → (arVerifier PD lam mu sigma V).Within n
        (Budget.uniform (outBound bound lam mu sigma n) (outDegree deg mu))) ∧
    ∀ lam mu sigma n, cutVal (arPar PD lam mu sigma n) ≤ outBound bound lam mu sigma n := by
  obtain ⟨cT, mT, eT, hT⟩ := typedSampler_time ℓ PD R
  obtain ⟨cs, ms, ds, hs⟩ := CL.Detyping.sampler_time graph cT mT eT
  obtain ⟨cC, mC, eC, hC⟩ := arCut_time PD R
  obtain ⟨cd, md, ed, hd⟩ := typedArg_pdom PD R
  obtain ⟨cD, mD, eD, hD⟩ := typedDecider_time ℓ PD R cd md ed
  obtain ⟨cP, mP, eP, hP⟩ := CL.Detyping.DeciderProgram.prog_time graph cT mT eT cC mC eC cD mD eD
  obtain ⟨cm, mm, em, hdim⟩ := dim_pdom PD R
  obtain ⟨cc, mc, ec, hcut⟩ := cutVal_pdom PD R
  have hcutB : ∀ lam mu sigma n, cutVal (arPar PD lam mu sigma n) ≤
      outBound (Polynomial.C (cs + cP + cm + cc) * (Polynomial.X + 1) ^ (ms + mP + mm + mc))
        lam mu sigma n := by
    intro lam mu sigma n
    set W := arg lam mu sigma n with hWdef
    have hQ : arQ lam mu n ≤ W := by simp only [hWdef, arg, arQ]; omega
    have hs' : sigma ≤ W := by simp only [hWdef, arg]; omega
    have hn : n ≤ W := by simp only [hWdef, arg]; omega
    have hbd : outBound (Polynomial.C (cs + cP + cm + cc) *
        (Polynomial.X + 1) ^ (ms + mP + mm + mc)) lam mu sigma n =
        ((cs + cP + cm + cc) * (W + 1) ^ (ms + mP + mm + mc)) ^ (mu + 1) := by
      simp [outBound, hWdef]
    rw [hbd]
    have h := (hcut (W := W) (X := 1) hR lam mu sigma n le_rfl hQ hs' hn).le_final
    simp only [one_pow, Nat.mul_one] at h
    exact h.trans (pow_le_pow_of_le (by omega) (by omega))
  refine ⟨Polynomial.C (cs + cP + cm + cc) * (Polynomial.X + 1) ^ (ms + mP + mm + mc), ds + eP,
    fun V lam mu sigma n hV hsz => ?_, hcutB⟩
  set W := arg lam mu sigma n with hWdef
  have hQ : arQ lam mu n ≤ W := by simp only [hWdef, arg, arQ]; omega
  have hl : lam ≤ W := by simp only [hWdef, arg]; omega
  have hs' : sigma ≤ W := by simp only [hWdef, arg]; omega
  have hn : n ≤ W := by simp only [hWdef, arg]; omega
  have hSz : esize V.sampler.prog ≤ W :=
    ((le_max_left _ _).trans hsz).trans hs'
  have hDz : esize V.decider.prog ≤ W :=
    ((le_max_right _ _).trans hsz).trans hs'
  have hS : V.sampler.TimeBoundAt n (arQ lam mu n) mu := hV.sampler_time
  have hVd : V.sampler.dim n ≤ W := hV.sampler_dim.trans hQ
  have hbd : outBound (Polynomial.C (cs + cP + cm + cc) * (Polynomial.X + 1) ^ (ms + mP + mm + mc))
      lam mu sigma n = ((cs + cP + cm + cc) * (W + 1) ^ (ms + mP + mm + mc)) ^ (mu + 1) := by
    simp [outBound, hWdef]
  have hTS := hT (W := W) V.sampler lam mu sigma n hR hQ hl hs' hn hSz hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the sampler's time
    simp only [Budget.uniform_S, Budget.uniform_k, hbd, outDegree]
    exact (hs (W := W) (K := mu) (typedSampler V.sampler PD lam mu sigma) (by unfold level; omega)
      n hn hTS).mono (pow_le_pow_of_le (by omega) (by omega))
      (Nat.mul_le_mul_right _ (by omega))
  · -- the dimension
    simp only [Budget.uniform_d, hbd]
    have h := (hdim (W := W) (X := 1) hR lam mu sigma n (V.sampler.dim n) le_rfl hQ hs' hn
      hVd).le_final
    simp only [one_pow, Nat.mul_one] at h
    exact h.trans (pow_le_pow_of_le (by omega) (by omega))
  · -- the decider's time
    simp only [Budget.uniform_D, Budget.uniform_k, hbd, outDegree]
    have hsdim : (typedSampler V.sampler PD lam mu sigma).dim n ≤
        W + pcpDim (arPar PD lam mu sigma n) * (arPar PD lam mu sigma n).k := by
      rw [typedSampler_dim]; omega
    refine (hP (W := W) (K := mu) (typedSampler V.sampler PD lam mu sigma)
      (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) n hn hTS
      (fun hX => hC hR lam mu sigma n hX hQ hl hs' hn)
      (fun {X} hX u v x y a b hx hy ha hb => ?_)).mono
      (pow_le_pow_of_le (by omega) (by omega)) (Nat.mul_le_mul_right _ (by omega))
    have hxl : (readBits (treeHead (treeTail (encode (u, x, v, y, a, b) : Data)))).length ≤
        W + (dB PD lam mu sigma n).length := by
      simp only [encode_prod, treeTail_cons, treeHead_cons, readBits_encode, length_unary, dB]
      omega
    have hyl : (readBits (treeHead (treeTail (treeTail (treeTail
        (encode (u, x, v, y, a, b) : Data)))))).length ≤ W + (dB PD lam mu sigma n).length := by
      simp only [encode_prod, treeTail_cons, treeHead_cons, readBits_encode, length_unary, dB]
      omega
    obtain ⟨r, t, ht, hr⟩ := hD (W := W) (X := X) V lam mu sigma n hR hX hQ hl hs' hn hSz hDz hS
      (encode (u, x, v, y, a, b)) (hd hR lam mu sigma n _ hX hQ hs' hn hsdim u v x y a b hx hy ha hb)
      hxl hyl
    exact ⟨r, t, ht, hr⟩
  · -- the answer cut
    simp only [Budget.uniform_B, hbd]
    exact Verifier.RejectsLong.mono ((hcutB lam mu sigma n).trans hbd.le)
      (CL.Detyping.DeciderProgram.verifier_rejectsLong graph
      (typedSampler V.sampler PD lam mu sigma) (typedDecider PD V lam mu sigma)
      (arCut PD lam mu sigma) _ (total PD V lam mu sigma) n)

/-- **The complexity clause of answer reduction** (`within` of the `AnswerReduction` contract):
an input within `inBudget λ μ n` with `|𝒮|, |𝒟| ≤ σ` gives an output within
`outBound bound λ μ σ n` at degree `outDegree deg μ`, rejecting longer answers, for a polynomial
`bound` and a degree `deg` depending only on the PCP. -/
theorem arVerifier_within (ℓ : ℕ) (hR : ParamsBound PD R) : ∃ (bound : Polynomial ℕ) (deg : ℕ),
    ∀ (V : Verifier (ℓ + 1)) (lam mu sigma n : ℕ), V.Within n (inBudget lam mu n) →
      V.size ≤ sigma → (arVerifier PD lam mu sigma V).Within n
        (Budget.uniform (outBound bound lam mu sigma n) (outDegree deg mu)) :=
  let ⟨bound, deg, h, _⟩ := arVerifier_bounds PD R ℓ hR
  ⟨bound, deg, h⟩

end Within

end MIPRE.AnswerReduction

end

end


