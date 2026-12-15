-- Prove2me | Definitions.hex_c3.hex_9b.Def_NCTBatch194
-- name    : NCTBatch194
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:43:06.213415+00:00
-- url     : https://prove2.me/theorems/c39be297-7598-540a-baae-1391d3d468e7
-- title:
--   Honest answers of the reduced game
-- statement:
--   The honest strategy writes the proof and the original answer data into the designated bits. These assignments respect the linear checks and the signed permutation conditions of the reduced game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/ArFamily.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.Honest, MIPRE.Background.Tailored.AnswerReduction.HonestBits, MIPRE.Background.Tailored.AnswerReduction.Complete.

import Definitions.hex_83.hex_49.Def_NCTBatch180
import Definitions.hex_a6.hex_09.Def_NCTBatch045
import Definitions.hex_e2.hex_67.Def_NCTBatch167
import Definitions.hex_7e.hex_6b.Def_NCTBatch150
import Definitions.hex_58.hex_3c.Def_NCTBatch112
import Definitions.hex_0f.hex_a5.Def_NCTBatch063
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_af.hex_2b.Def_NCTBatch158
import Definitions.hex_94.hex_2d.Def_NCTBatch125

/- MIPRE.Background.Tailored.AnswerReduction.Honest -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The honest answers of the answer-reduced game

The completeness of the answer-reduced game (slice P4d of `planning/aldous-lyons-track.md`): the
honest strategy measures the oracularized input strategy and answers, at a typed question, with
the honest low-degree answers of the polynomials of the honest PCP of the input answers
(cor:functional_viewpoint_final) — the oracle with all of them, an isolated player with the two
of its own answer. This file defines those answers as bit strings and proves the four checks of
the answer-reduced predicate on them, for polynomials of the right shape.

* `encCws`: codewords of field elements as bit strings, the inverse of `cw` (`cw_encCws`);
  `honestBits`: the honest low-degree answer of a tuple of polynomials, which `decAns` reads back
  as `LIDT.CL.honest` (`decAns_honestBits`).
* `ldPolys`: a role's codewords of a PCP, on the test's variables.
* The checks: `accepts_honestBits` (low degree: `LIDT.CL.accepts_honest` on the common sample),
  `isoAgrees_honestBits` (consistency), `indOK_honestBits` (indifference: a polynomial missing a
  variable is constant along its axis), `passesV_honestBits` (the proof check, from the
  identities).
* `honestAns`: the honest answer at a typed question to an answer of the oracularized input game
  (`MIPRE.SeededGame.oracular` of `inSeeded`), and `arPred_honest`, the functional half of
  completeness: at two questions read off one seed, answers the oracularized predicate accepts
  give honest answers the answer-reduced predicate accepts.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.Tailored.Intro MvPolynomial

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## Codewords as bit strings -/

theorem ofBool_decide_eq_one (z : ZMod 2) : (ofBool (decide (z = 1)) : ZMod 2) = z := by
  fin_cases z <;> rfl

variable (t ht) in
/-- **`k` codewords of `nc` field elements as a bit string**, each element as its `t` canonical
bits, codeword after codeword: the layout `cw` reads. -/
def encCws (k nc : ℕ) (coef : ℕ → ℕ → Fq t ht) : BitStr :=
  List.ofFn fun i : Fin (k * nc * t) => decide (shoupCoordinateEquiv t ht
    (coef (i / (nc * t)) (i / t % nc)) ⟨i % t, Nat.mod_lt _ (by omega)⟩ = 1)

theorem length_encCws (k nc : ℕ) (coef : ℕ → ℕ → Fq t ht) :
    (encCws t ht k nc coef).length = k * nc * t :=
  List.length_ofFn

theorem getD_encCws {k nc : ℕ} (coef : ℕ → ℕ → Fq t ht) {c e i : ℕ} (hc : c < k) (he : e < nc)
    (hi : i < t) :
    (encCws t ht k nc coef).getD ((c * nc + e) * t + i) false =
      decide (shoupCoordinateEquiv t ht (coef c e) ⟨i, hi⟩ = 1) := by
  have hce : c * nc + e < k * nc := by nlinarith
  have hlt : (c * nc + e) * t + i < k * nc * t := by nlinarith
  rw [encCws, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
  have h1 : ((c * nc + e) * t + i) / (nc * t) = c := by
    rw [show (c * nc + e) * t + i = (e * t + i) + c * (nc * t) by ring,
      Nat.add_mul_div_right _ _ (Nat.mul_pos (by omega) (by omega)),
      Nat.div_eq_of_lt (by nlinarith), zero_add]
  have h2 : ((c * nc + e) * t + i) / t % nc = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
      Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  have h3 : ((c * nc + e) * t + i) % t = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  simp only [h1, h2, h3]

variable (j d : ℕ)

/-- **`cw` reads the codewords back.** -/
theorem cw_encCws (S : LIDT.CL.Ty) {k : ℕ} (coef : ℕ → ℕ → Fq t ht) {c e : ℕ} (hc : c < k)
    (he : e < ncoef j d S) : cw t ht j d S (encCws t ht k (ncoef j d S) coef) c e = coef c e := by
  unfold cw elt
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [getD_encCws coef hc he i.2, ofBool_decide_eq_one]

/-! ## Honest low-degree answers -/

variable {j} (hM : 2 ^ j ∣ Fintype.card (Fq t ht))

/-- **The coefficients of the honest answer** of a tuple of polynomials to a question: the values
at a point, the coefficients of the restrictions to a line. -/
def honestCoef {k : ℕ} (G : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht)) :
    LIDT.CL.Question (Fq t ht) (2 ^ j) → ℕ → ℕ → Fq t ht
  | .point u, c, _ => if hc : c < k then eval u (G ⟨c, hc⟩) else 0
  | .aline u₀ s, c, e => if hc : c < k then
      (lineRestrict u₀ (Pi.single (LIDT.CL.chi hM s) 1) (G ⟨c, hc⟩)).coeff e else 0
  | .dline u₀ _ v, c, e => if hc : c < k then (lineRestrict u₀ v (G ⟨c, hc⟩)).coeff e else 0

/-- **The honest answer of a tuple of polynomials** to a question of the low-degree type `S`, as a
bit string. -/
def honestBits (S : LIDT.CL.Ty) {k : ℕ} (G : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht))
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) : BitStr :=
  encCws t ht k (ncoef j d S) (honestCoef hM G q)

theorem length_honestBits (S : LIDT.CL.Ty) {k : ℕ}
    (G : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht))
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) :
    (honestBits d hM S G q).length = k * ncoef j d S * t :=
  length_encCws _ _ _

theorem honestCoef_congr {k k' : ℕ} {G : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht)}
    {G' : Fin k' → MvPolynomial (Fin (2 ^ j)) (Fq t ht)} {c c' : ℕ} (hc : c < k) (hc' : c' < k')
    (h : G ⟨c, hc⟩ = G' ⟨c', hc'⟩) (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) (e : ℕ) :
    honestCoef hM G q c e = honestCoef hM G' q c' e := by
  cases q <;> simp only [honestCoef, dif_pos hc, dif_pos hc', h]

variable {L : PcpDims} (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)

/-- **`decAns` reads the honest answer back** at a question the presentation computes. -/
theorem decAns_honestBits (r : Role)
    (G : Fin (slotsOf L r).length → MvPolynomial (Fin (2 ^ j)) (Fq t ht))
    (S : LIDT.CL.Ty) (x : Fin (D j) → Fq t ht) :
    decAns t ht j d L r S (honestBits d hM S G ((regs j).questionOf sel S x)) =
      LIDT.CL.honest hM (d := d) G ((regs j).questionOf sel S x) := by
  cases S
  · simp only [decAns, LIDT.CL.Regs.questionOf, LIDT.CL.honest]
    congr 1
    funext c
    rw [honestBits, cw_encCws j d .point _ c.2 (by simp [ncoef])]
    simp [honestCoef]
  · simp only [decAns, LIDT.CL.Regs.questionOf, LIDT.CL.honest]
    congr 1
    funext c e
    rw [honestBits, cw_encCws j d .aline _ c.2 (by have := e.2; simp only [ncoef]; omega)]
    simp [honestCoef, LIDT.CL.lineCo]
  · simp only [decAns, LIDT.CL.Regs.questionOf, LIDT.CL.honest]
    congr 1
    funext c e
    rw [honestBits, cw_encCws j d .dline _ c.2 (by have := e.2; simp only [ncoef]; omega)]
    simp [honestCoef, LIDT.CL.lineCo]

theorem sampleOf_question_ty (S S' τ : LIDT.CL.Ty) (x : Fin (D j) → Fq t ht) :
    ((regs j).sampleOf sel S x).question hM τ = ((regs j).sampleOf sel S' x).question hM τ := by
  cases τ <;> rfl

/-- **The low-degree check accepts honest answers** of one tuple of polynomials of individual
degree at most `d`, at two questions of one sample. -/
theorem accepts_honestBits (r : Role)
    (G : Fin (slotsOf L r).length → MvPolynomial (Fin (2 ^ j)) (Fq t ht))
    (hG : ∀ c i, (G c).degreeOf i ≤ d) (S₁ S₂ : LIDT.CL.Ty) (x : Fin (D j) → Fq t ht) :
    LIDT.CL.accepts hM ((regs j).questionOf sel S₁ (((regs j).pres sel S₁).eval x))
      ((regs j).questionOf sel S₂ (((regs j).pres sel S₂).eval x))
      (decAns t ht j d L r S₁ (honestBits d hM S₁ G
        ((regs j).questionOf sel S₁ (((regs j).pres sel S₁).eval x))))
      (decAns t ht j d L r S₂ (honestBits d hM S₂ G
        ((regs j).questionOf sel S₂ (((regs j).pres sel S₂).eval x)))) = true := by
  rw [decAns_honestBits, decAns_honestBits, LIDT.CL.Regs.questionOf_eval,
    LIDT.CL.Regs.questionOf_eval, sampleOf_question_ty hM sel S₂ S₁ S₂]
  exact LIDT.CL.accepts_honest hG _ S₁ S₂

/-! ## A role's codewords of a PCP -/

variable (L) (hLM : L.m ≤ 2 ^ j)

/-- **A role's codewords of a PCP**, on the low-degree test's variables. -/
def ldPolys (P : Pcp L (Fq t ht)) (r : Role) :
    Fin (slotsOf L r).length → MvPolynomial (Fin (2 ^ j)) (Fq t ht) :=
  fun c => rename (Fin.castLE hLM) (P.slotPoly ((slotsOf L r).get c))

variable {L}

theorem ldPolys_eq (P : Pcp L (Fq t ht)) (r : Role) (c : Fin (slotsOf L r).length) :
    ldPolys L hLM P r c = rename (Fin.castLE hLM ∘ ((slotsOf L r).get c).emb)
      (P.slot ((slotsOf L r).get c)) := by
  rw [ldPolys, Pcp.slotPoly, rename_rename]

theorem degreeOf_ldPolys {P : Pcp L (Fq t ht)} {d' : ℕ} (hP : P.IndDeg d') (hd : d' ≤ d)
    (r : Role) (c : Fin (slotsOf L r).length) (i : Fin (2 ^ j)) :
    (ldPolys L hLM P r c).degreeOf i ≤ d := by
  rw [ldPolys_eq]
  exact (degreeOf_rename_le_of_injective ((Fin.castLE_injective hLM).comp
    ((slotsOf L r).get c).emb_injective) (hP.slot _) i).trans hd

theorem degreeOf_rename_eq_zero {k N : ℕ} {f : Fin k → Fin N} (hf : Function.Injective f)
    (p : MvPolynomial (Fin k) (Fq t ht)) {i : Fin N} (hi : ∀ a, f a ≠ i) :
    (rename f p).degreeOf i = 0 := by
  classical
  rw [degreeOf_def, degrees_rename_of_injective hf, Multiset.count_eq_zero]
  intro h
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
  exact hi a ha

/-- **Indifference holds of honest answers**: a codeword whose block misses the direction of an
axis-parallel line does not involve that variable, so it is constant along the line. -/
theorem indOK_honestBits (r : Role) (P : Pcp L (Fq t ht)) (S : LIDT.CL.Ty)
    (x : Fin (D j) → Fq t ht) :
    IndOK t ht j d L hM hLM r (honestBits d hM S (ldPolys L hLM P r) ((regs j).questionOf sel S x))
      ((regs j).questionOf sel S x) := by
  cases S
  · trivial
  · intro c hc e he
    rw [honestBits, cw_encCws j d .aline _ c.2 (by simp only [ncoef]; omega)]
    simp only [LIDT.CL.Regs.questionOf, honestCoef, dif_pos c.2, Fin.eta]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have h0 : (ldPolys L hLM P r c).degreeOf (LIDT.CL.chi hM (sel.π (x (regs j).coord))) = 0 := by
      rw [ldPolys_eq]
      exact degreeOf_rename_eq_zero ((Fin.castLE_injective hLM).comp
        ((slotsOf L r).get c).emb_injective) _
        fun a ha => hc (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
    have := natDegree_lineRestrict_single_le ((regs j).ptOf x)
      (LIDT.CL.chi hM (sel.π (x (regs j).coord))) (ldPolys L hLM P r c)
    omega
  · trivial

/-- **Consistency holds of honest answers**: an isolated role's codewords of a PCP agreeing with
another in the role's slots are that PCP's oracle codewords in those slots. -/
theorem isoAgrees_honestBits (r : Role) (P Q : Pcp L (Fq t ht))
    (hPQ : ∀ s ∈ slotsOf L r, P.slot s = Q.slot s) (S : LIDT.CL.Ty)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) :
    IsoAgrees t ht j d L r S (honestBits d hM S (ldPolys L hLM P r) q)
      (honestBits d hM S (ldPolys L hLM Q .oracle) q) := by
  intro c e he
  rw [honestBits, honestBits, cw_encCws j d S _ c.2 he, cw_encCws j d S _ (idxO_lt _) he]
  refine honestCoef_congr hM c.2 (idxO_lt _) ?_ q e
  have hs : (slotsOf L .oracle).get ⟨idxO ((slotsOf L r).get c), idxO_lt _⟩ =
      (slotsOf L r).get c := getElem_idxO _
  have hm : (slotsOf L r).get c ∈ slotsOf L r := by
    rw [List.get_eq_getElem]
    exact List.getElem_mem _
  simp only [ldPolys, Fin.eta]
  rw [hs, Pcp.slotPoly, Pcp.slotPoly, hPQ _ hm]

/-- **The proof check holds of the oracle's honest point answer** for a PCP satisfying the
identities: its values are the PCP's values at the point. -/
theorem passesV_honestBits (P : Pcp L (Fq t ht)) (T : MvPolynomial (Fin L.m) (Fq t ht))
    (hP : P.Identities T) (x : Fin (D j) → Fq t ht) :
    PassesV T (vals t ht j d L (honestBits d hM .point (ldPolys L hLM P .oracle)
        ((regs j).questionOf sel .point x)))
      (ptm L hLM ((regs j).questionOf sel .point x).base) := by
  have e : vals t ht j d L (honestBits d hM .point (ldPolys L hLM P .oracle)
      ((regs j).questionOf sel .point x)) =
        P.slotEval (ptm L hLM ((regs j).questionOf sel .point x).base) := by
    funext s
    rw [vals, honestBits, cw_encCws j d .point _ (idxO_lt s) (by simp [ncoef])]
    simp only [LIDT.CL.Regs.questionOf, honestCoef, dif_pos (idxO_lt s),
      LIDT.CL.Question.base, ldPolys, List.get_eq_getElem, getElem_idxO, eval_rename,
      Pcp.eval_slotPoly, ptm]
  rw [e, ← passes_iff_passesV]
  exact hP.passes _

/-! ## The honest answers at typed questions -/

section Answers

variable (L) {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ)
  (Cc : V.Questions n → Circuit) (hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m)

/-- Alice's question map of the input sampler at index `n`. -/
abbrev qA (z : V.Questions n) : V.Questions n := (V.sampler.cl n .alice).eval z

/-- Bob's question map of the input sampler at index `n`. -/
abbrev qB (z : V.Questions n) : V.Questions n := (V.sampler.cl n .bob).eval z

/-- **The input's `n`-th game as a seeded game**, the oracularization's input. -/
def inSeeded : SeededGame (V.Questions n) (Verifier.Answers (V.tgame n).maxLen) :=
  ⟨qA V n, qB V n, (V.tgame n).toGame.D⟩

variable (t ht) in
/-- **The honest PCP a role answers from**, at its question, for an answer of the oracularized
game: the oracle's of the pair at the questions of the seed, an isolated player's of its own
answer paired with itself (whose polynomials in the player's slots are the oracle's, by
`slot_pairPcp_alice` and `slot_pairPcp_bob`). -/
def rolePcp {B : ℕ} : Role → OAns (Verifier.Answers B) → V.Questions n → Pcp L (Fq t ht)
  | .oracle, .pair a b, z =>
      pairPcp L V n (circOf L V n Cc hm z) (Cc z) (qA V n z) (qB V n z) a.1 b.1
  | .alice, .single a, x => pairPcp L V n (circOf L V n Cc hm x) (Cc x) x x a.1 a.1
  | .bob, .single b, y => pairPcp L V n (circOf L V n Cc hm y) (Cc y) y y b.1 b.1
  | _, _, z => pairPcp L V n (circOf L V n Cc hm z) (Cc z) z z [] []

theorem indDeg_rolePcp {B : ℕ} (r : Role) (o : OAns (Verifier.Answers B)) (z : V.Questions n) :
    (rolePcp t ht L V n Cc hm r o z).IndDeg 17 := by
  cases r <;> cases o <;> exact indDeg_pairPcp _ _ _ _ _ _ _ _

/-- **The honest answer at a typed question** to an answer of the oracularized game: the honest
low-degree answers of the role's codewords of its PCP, at the question's low-degree question. -/
def honestAns {B : ℕ}
    (u : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t)))
    (o : OAns (Verifier.Answers B)) : BitStr :=
  honestBits d hM u.1.2 (ldPolys L hLM (rolePcp t ht L V n Cc hm u.1.1 o
    (rolePart t j (V.sampler.dim n) u.2)) u.1.1) (ldQ t ht j (V.sampler.dim n) sel u.1.2 u.2)

theorem length_honestAns {B : ℕ}
    (u : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t)))
    (o : OAns (Verifier.Answers B)) :
    (honestAns d hM L sel hLM V n Cc hm u o).length = len t j d L u.1 := by
  rw [honestAns, length_honestBits, len_eq]

/-- **The functional half of completeness**: at two typed questions read off one seed — the
oracularized input question of the seed's input part in each role, and the low-degree questions
of the seed's low-degree part — answers the oracularized predicate accepts give honest answers the
answer-reduced predicate accepts, when the honest PCPs of accepted answers satisfy the checks
(`HonestHyp`) and the degree `d` is at least `17`. -/
theorem arPred_honest {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp L V n prm Cc Tt) (hd : 17 ≤ d) (s : Fin (V.sampler.dim n + D j * t) → 𝔽₂)
    (u v : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t)))
    (hu : rolePart t j _ u.2 = ((inSeeded V n).oquestion u.1.1 (leftPart s)).2)
    (hv : rolePart t j _ v.2 = ((inSeeded V n).oquestion v.1.1 (leftPart s)).2)
    (hu' : ldPart t ht j _ u.2 = ((regs j).pres sel u.1.2).eval (ldPart t ht j _ s))
    (hv' : ldPart t ht j _ v.2 = ((regs j).pres sel v.1.2).eval (ldPart t ht j _ s))
    (o₁ o₂ : OAns (Verifier.Answers (V.tgame n).maxLen))
    (hacc : (inSeeded V n).oaccepts ((inSeeded V n).oquestion u.1.1 (leftPart s))
      ((inSeeded V n).oquestion v.1.1 (leftPart s)) o₁ o₂ = true) :
    ArPred t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm) u v
      (honestAns d hM L sel hLM V n Cc hm u o₁) (honestAns d hM L sel hLM V n Cc hm v o₂) := by
  obtain ⟨⟨r₁, S₁⟩, c₁⟩ := u
  obtain ⟨⟨r₂, S₂⟩, c₂⟩ := v
  simp only at hu hv hu' hv' hacc ⊢
  set z := leftPart s
  set x₀ := ldPart t ht j _ s
  have hq₁ : ldQ t ht j _ sel S₁ c₁ =
      (regs j).questionOf sel S₁ (((regs j).pres sel S₁).eval x₀) := by
    rw [ldQ, hu']
  have hq₂ : ldQ t ht j _ sel S₂ c₂ =
      (regs j).questionOf sel S₂ (((regs j).pres sel S₂).eval x₀) := by
    rw [ldQ, hv']
  simp only [SeededGame.oaccepts, Bool.and_eq_true, SeededGame.oquestion_fst] at hacc
  obtain ⟨⟨⟨⟨⟨⟨hs₁, hs₂⟩, hg₁⟩, hg₂⟩, hrr⟩, hov₁⟩, hov₂⟩ := hacc
  -- an oracle's answer is a pair the input game accepts
  have horacle : ∀ (o : OAns (Verifier.Answers (V.tgame n).maxLen)),
      SeededGame.shapeOk .oracle o = true →
      (inSeeded V n).gameCheck ((inSeeded V n).oquestion .oracle z) o = true →
      ∃ a b : Verifier.Answers (V.tgame n).maxLen, o = .pair a b ∧
        (V.tgame n).Accepts (qA V n z) (qB V n z) a.1 b.1 := by
    intro o h1 h2
    cases o with
    | pair a b =>
      refine ⟨a, b, rfl, ?_⟩
      simpa [SeededGame.gameCheck, inSeeded, TailoredGame.toGame] using h2
    | single a => simp [SeededGame.shapeOk] at h1
  have hdeg : ∀ (r : Role) (o : OAns (Verifier.Answers (V.tgame n).maxLen)) (z' : V.Questions n),
      ∀ c i,
      (ldPolys L hLM (rolePcp t ht L V n Cc hm r o z') r c).degreeOf i ≤ d := fun r o z' c i =>
    degreeOf_ldPolys d hLM (indDeg_rolePcp L V n Cc hm r o z') hd r c i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the low-degree checks, at one role: one PCP, by check 2(a)
    rintro r rfl rfl
    have ho : o₁ = o₂ := by simpa using hrr
    subst ho
    simp only [honestAns]
    rw [hu, ← hv, hq₁, hq₂]
    exact accepts_honestBits d hM sel _ _ (hdeg _ _ _) S₁ S₂ x₀
  · -- the consistency checks, at one low-degree type: the isolated player's polynomials
    rintro rfl
    have hq : ldQ t ht j _ sel S₁ c₁ = ldQ t ht j _ sel S₁ c₂ := by rw [hq₁, hq₂]
    cases r₁ <;> cases r₂ <;> try trivial
    · -- the oracle, then Alice
      obtain ⟨a, b, rfl, hab⟩ := horacle o₁ hs₁ hg₁
      cases o₂ with
      | pair _ _ => simp [SeededGame.shapeOk] at hs₂
      | single a' =>
        have haa : a = a' := by simpa [SeededGame.oracleVsPlayer] using hov₁
        subst haa
        show IsoAgrees t ht j d L .alice S₁ (honestAns d hM L sel hLM V n Cc hm _ _)
          (honestAns d hM L sel hLM V n Cc hm _ _)
        simp only [honestAns]
        rw [hu, hv, hq]
        refine isoAgrees_honestBits d hM hLM .alice _ _ (fun s' hs' => ?_) S₁ _
        exact slot_pairPcp_alice V n _ _ _ _ _ _ _
          (by rw [hab.1]; exact Nat.le_add_right _ _) (H.lenR _) s' hs'
    · -- the oracle, then Bob
      obtain ⟨a, b, rfl, hab⟩ := horacle o₁ hs₁ hg₁
      cases o₂ with
      | pair _ _ => simp [SeededGame.shapeOk] at hs₂
      | single b' =>
        have hbb : b = b' := by simpa [SeededGame.oracleVsPlayer] using hov₁
        subst hbb
        show IsoAgrees t ht j d L .bob S₁ (honestAns d hM L sel hLM V n Cc hm _ _)
          (honestAns d hM L sel hLM V n Cc hm _ _)
        simp only [honestAns]
        rw [hu, hv, hq]
        exact isoAgrees_honestBits d hM hLM .bob _ _
          (fun s' hs' => slot_pairPcp_bob V n _ _ _ _ _ _ _ _ _ _ s' hs') S₁ _
    · -- Alice, then the oracle
      obtain ⟨a, b, rfl, hab⟩ := horacle o₂ hs₂ hg₂
      cases o₁ with
      | pair _ _ => simp [SeededGame.shapeOk] at hs₁
      | single a' =>
        have haa : a = a' := by simpa [SeededGame.oracleVsPlayer] using hov₂
        subst haa
        show IsoAgrees t ht j d L .alice S₁ (honestAns d hM L sel hLM V n Cc hm _ _)
          (honestAns d hM L sel hLM V n Cc hm _ _)
        simp only [honestAns]
        rw [hu, hv, hq]
        refine isoAgrees_honestBits d hM hLM .alice _ _ (fun s' hs' => ?_) S₁ _
        exact slot_pairPcp_alice V n _ _ _ _ _ _ _
          (by rw [hab.1]; exact Nat.le_add_right _ _) (H.lenR _) s' hs'
    · -- Bob, then the oracle
      obtain ⟨a, b, rfl, hab⟩ := horacle o₂ hs₂ hg₂
      cases o₁ with
      | pair _ _ => simp [SeededGame.shapeOk] at hs₁
      | single b' =>
        have hbb : b = b' := by simpa [SeededGame.oracleVsPlayer] using hov₂
        subst hbb
        show IsoAgrees t ht j d L .bob S₁ (honestAns d hM L sel hLM V n Cc hm _ _)
          (honestAns d hM L sel hLM V n Cc hm _ _)
        simp only [honestAns]
        rw [hu, hv, hq]
        exact isoAgrees_honestBits d hM hLM .bob _ _
          (fun s' hs' => slot_pairPcp_bob V n _ _ _ _ _ _ _ _ _ _ s' hs') S₁ _
  · -- indifference of the first answer
    simp only [honestAns]
    rw [hq₁]
    exact indOK_honestBits d hM sel hLM r₁ _ S₁ _
  · -- indifference of the second answer
    simp only [honestAns]
    rw [hq₂]
    exact indOK_honestBits d hM sel hLM r₂ _ S₂ _
  · -- the proof check of the first answer
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨a, b, rfl, hab⟩ := horacle o₁ hs₁ hg₁
    simp only [honestAns]
    rw [hu, hq₁]
    exact passesV_honestBits d hM sel hLM _ _ (H.identities hm z hab) _
  · -- the proof check of the second answer
    intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨a, b, rfl, hab⟩ := horacle o₂ hs₂ hg₂
    simp only [honestAns]
    rw [hv, hq₂]
    exact passesV_honestBits d hM sel hLM _ _ (H.identities hm z hab) _

end Answers

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.HonestBits -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The answer bits of the honest answers

The honest strategy of the answer-reduced game data-processes the measurements of a Z-aligned
permutation strategy of the input (slice P4d of `planning/aldous-lyons-track.md`). Its answer bits
are signed permutations, diagonal at the readable bits, because of how they depend on the input
answers (cor:encodings, II:1150):

* a readable bit reads only the readable codewords (`getD_honestBits_readable`), so it is a
  function of the readable input bits (`getD_pairPcp_readable`);
* every bit is, the readable input bits fixed, `F₂`-affine in the linear input bits
  (`ofBool_getD_pairPcp_affine`): the honest PCP is affine in the linear tables, and its values,
  restrictions and the canonical bits of field elements are additive.

`ControlledBits` turns these into the bit properties: `isXBit_diag`, `isZBit_diag` for an isolated
player, who measures the input strategy at its question, and `isXBit_pair`, `isZBit_pair` for the
oracle, who measures the input strategy at both questions of its seed.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.Tailored.Intro MvPolynomial

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} (d : ℕ) (hM : 2 ^ j ∣ Fintype.card (Fq t ht))

/-! ## The bits of an honest answer -/

theorem getD_honestBits (S : LIDT.CL.Ty) {k : ℕ}
    (G : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht)) (q : LIDT.CL.Question (Fq t ht) (2 ^ j))
    {i : ℕ} (hi : i < k * ncoef j d S * t) :
    (honestBits d hM S G q).getD i false = decide (shoupCoordinateEquiv t ht
      (honestCoef hM G q (i / (ncoef j d S * t)) (i / t % ncoef j d S))
        ⟨i % t, Nat.mod_lt _ (by omega)⟩ = 1) := by
  rw [honestBits, encCws, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

theorem getD_honestBits_of_le (S : LIDT.CL.Ty) {k : ℕ}
    (G : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht)) (q : LIDT.CL.Question (Fq t ht) (2 ^ j))
    {i : ℕ} (hi : k * ncoef j d S * t ≤ i) : (honestBits d hM S G q).getD i false = false :=
  List.getD_eq_default _ _ (by rw [length_honestBits]; exact hi)

theorem honestCoef_add {k : ℕ} (G G' : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht))
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) (c e : ℕ) :
    honestCoef hM (G + G') q c e = honestCoef hM G q c e + honestCoef hM G' q c e := by
  cases q <;> simp only [honestCoef] <;> split_ifs <;>
    simp [lineRestrict, map_add, Polynomial.coeff_add]

/-- **A bit of honest answers is `F₂`-affine in the codewords.** -/
theorem ofBool_getD_honestBits_affine (S : LIDT.CL.Ty) {k : ℕ}
    {G₁₂ G₀ G₁ G₂ : Fin k → MvPolynomial (Fin (2 ^ j)) (Fq t ht)}
    (hG : ∀ c, G₁₂ c + G₀ c = G₁ c + G₂ c) (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) (i : ℕ) :
    (ofBool ((honestBits d hM S G₁₂ q).getD i false) : ZMod 2) +
        ofBool ((honestBits d hM S G₀ q).getD i false) =
      ofBool ((honestBits d hM S G₁ q).getD i false) +
        ofBool ((honestBits d hM S G₂ q).getD i false) := by
  by_cases hi : i < k * ncoef j d S * t
  · simp only [getD_honestBits d hM S _ q hi, ofBool_decide_eq_one]
    have key : ∀ c e, honestCoef hM G₁₂ q c e + honestCoef hM G₀ q c e =
        honestCoef hM G₁ q c e + honestCoef hM G₂ q c e := fun c e => by
      rw [← honestCoef_add, ← honestCoef_add, show G₁₂ + G₀ = G₁ + G₂ from funext hG]
    have := congrArg (fun x => shoupCoordinateEquiv t ht x ⟨i % t, Nat.mod_lt _ (by omega)⟩)
      (key (i / (ncoef j d S * t)) (i / t % ncoef j d S))
    simpa only [map_add, Pi.add_apply] using this
  · simp only [getD_honestBits_of_le d hM S _ q (not_lt.1 hi)]

variable {L : PcpDims} (hLM : L.m ≤ 2 ^ j)

/-- **A readable bit of an honest answer reads only the readable codewords.** -/
theorem getD_honestBits_readable (r : Role) (S : LIDT.CL.Ty) {P P' : Pcp L (Fq t ht)}
    (h : ∀ s : Slot L, s.readable = true → P.slot s = P'.slot s)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) {i : ℕ} (hi : i < lenR t j d L (r, S)) :
    (honestBits d hM S (ldPolys L hLM P r) q).getD i false =
      (honestBits d hM S (ldPolys L hLM P' r) q).getD i false := by
  have hlen : lenR t j d L (r, S) ≤ (slotsOf L r).length * ncoef j d S * t :=
    (lenR_le_len t j d L (r, S)).trans (len_eq t j d L (r, S)).le
  have hi' : i < (slotsOf L r).length * ncoef j d S * t := lt_of_lt_of_le hi hlen
  have hpos : 0 < ncoef j d S * t := Nat.mul_pos (ncoef_pos j d S) (by omega)
  have hc : i / (ncoef j d S * t) < (rOf L r).length := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    simpa only [lenR, mul_assoc] using hi
  have hc' : i / (ncoef j d S * t) < (slotsOf L r).length := by
    simp only [slotsOf, List.length_append]
    omega
  rw [getD_honestBits d hM S _ q hi', getD_honestBits d hM S _ q hi',
    honestCoef_congr hM hc' hc' (G' := ldPolys L hLM P' r) ?_ q]
  simp only [ldPolys, Pcp.slotPoly, List.get_eq_getElem]
  rw [h _ ((readable_getElem_slotsOf r hc').2 hc)]

variable {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ)

/-- **The readable bits of an honest answer depend only on the readable input bits.** -/
theorem getD_pairPcp_readable (r : Role) (S : LIDT.CL.Ty) (Tc : MvPolynomial (Fin L.m) (Fq t ht))
    (Cc : Circuit) (xq yq : V.Questions n) {a a' b b' : BitStr}
    (ha : a.take ((V.tgame n).lenR xq) = a'.take ((V.tgame n).lenR xq))
    (hb : b.take ((V.tgame n).lenR yq) = b'.take ((V.tgame n).lenR yq))
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) {i : ℕ} (hi : i < lenR t j d L (r, S)) :
    (honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc xq yq a b) r) q).getD i false =
      (honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc xq yq a' b') r) q).getD i false :=
  getD_honestBits_readable d hM hLM r S (slot_pairPcp_readable V n Tc Cc xq yq ha hb) q hi

theorem take_append_of_length {aR : BitStr} {k : ℕ} (h : aR.length = k) (l : BitStr) :
    (aR ++ l).take k = aR := by
  rw [← h, List.take_left]

/-- The codewords of the honest PCP are `F₂`-affine in the linear input bits. -/
theorem ldPolys_pairPcp_affine (r : Role) (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (Cc : Circuit)
    (xq yq : V.Questions n) {aR bR : BitStr} (haR : aR.length = (V.tgame n).lenR xq)
    (hbR : bR.length = (V.tgame n).lenR yq) {NA NB : ℕ} (u₁ u₂ : Fin NA → 𝔽₂)
    (w₁ w₂ : Fin NB → 𝔽₂) (c : Fin (slotsOf L r).length) :
    ldPolys L hLM (pairPcp L V n Tc Cc xq yq (aR ++ toBits (u₁ + u₂)) (bR ++ toBits (w₁ + w₂)))
          r c +
        ldPolys L hLM (pairPcp L V n Tc Cc xq yq (aR ++ toBits (0 : Fin NA → 𝔽₂))
          (bR ++ toBits (0 : Fin NB → 𝔽₂))) r c =
      ldPolys L hLM (pairPcp L V n Tc Cc xq yq (aR ++ toBits u₁) (bR ++ toBits w₁)) r c +
        ldPolys L hLM (pairPcp L V n Tc Cc xq yq (aR ++ toBits u₂) (bR ++ toBits w₂)) r c := by
  simp only [ldPolys, Pcp.slotPoly, ← map_add]
  refine congrArg (fun p => MvPolynomial.rename (Fin.castLE hLM)
    (MvPolynomial.rename ((slotsOf L r).get c).emb p)) ?_
  by_cases hs : ((slotsOf L r).get c).readable = true
  · have e : ∀ (u : Fin NA → 𝔽₂) (w : Fin NB → 𝔽₂),
        (pairPcp L V n Tc Cc xq yq (aR ++ toBits u) (bR ++ toBits w)).slot ((slotsOf L r).get c) =
          (pairPcp L V n Tc Cc xq yq (aR ++ toBits (0 : Fin NA → 𝔽₂))
            (bR ++ toBits (0 : Fin NB → 𝔽₂))).slot ((slotsOf L r).get c) := fun u w =>
      slot_pairPcp_readable V n Tc Cc xq yq
        (by rw [take_append_of_length haR, take_append_of_length haR])
        (by rw [take_append_of_length hbR, take_append_of_length hbR]) _ hs
    rw [e (u₁ + u₂) (w₁ + w₂), e u₁ w₁, e u₂ w₂]
  · exact slot_pairPcp_affine V n Tc Cc xq yq haR hbR u₁ u₂ w₁ w₂ _ (by simpa using hs)

/-- **Every bit of an honest answer is `F₂`-affine in the linear input bits**, the readable ones
fixed. -/
theorem ofBool_getD_pairPcp_affine (r : Role) (S : LIDT.CL.Ty)
    (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (Cc : Circuit) (xq yq : V.Questions n)
    {aR bR : BitStr} (haR : aR.length = (V.tgame n).lenR xq)
    (hbR : bR.length = (V.tgame n).lenR yq) {NA NB : ℕ} (u₁ u₂ : Fin NA → 𝔽₂)
    (w₁ w₂ : Fin NB → 𝔽₂) (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) (i : ℕ) :
    (ofBool ((honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc xq yq
        (aR ++ toBits (u₁ + u₂)) (bR ++ toBits (w₁ + w₂))) r) q).getD i false) : ZMod 2) +
        ofBool ((honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc xq yq
          (aR ++ toBits (0 : Fin NA → 𝔽₂)) (bR ++ toBits (0 : Fin NB → 𝔽₂))) r) q).getD i
          false) =
      ofBool ((honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc xq yq
          (aR ++ toBits u₁) (bR ++ toBits w₁)) r) q).getD i false) +
        ofBool ((honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc xq yq
          (aR ++ toBits u₂) (bR ++ toBits w₂)) r) q).getD i false) :=
  ofBool_getD_honestBits_affine d hM S
    (ldPolys_pairPcp_affine hLM V n r Tc Cc xq yq haR hbR u₁ u₂ w₁ w₂) q i

/-! ## Reading an answer through its readable and linear bits -/

theorem decide_ofBool_eq_one (b : Bool) : decide ((ofBool b : ZMod 2) = 1) = b := by
  cases b <;> rfl

/-- The first `R` bits of an answer of length at least `R`. -/
theorem take_eq_ofFn {a : BitStr} {R : ℕ} (h : R ≤ a.length) :
    a.take R = (List.ofFn (fun m : Fin R => a.getD m false)).take R := by
  rw [List.take_of_length_le (List.length_ofFn (f := fun m : Fin R => a.getD m false)).le]
  apply List.ext_getElem (by rw [List.length_take, List.length_ofFn]; omega)
  intro m h1 h2
  rw [List.getElem_take, List.getElem_ofFn,
    List.getD_eq_getElem _ _ (by rw [List.length_take] at h1; omega)]

/-- An answer of length `R + N` is its first `R` bits followed by the rest. -/
theorem eq_ofFn_append_toBits {a : BitStr} {R N : ℕ} (h : a.length = R + N) :
    a = List.ofFn (fun m : Fin R => a.getD m false) ++
      toBits (fun m : Fin N => (ofBool (a.getD (R + m) false) : 𝔽₂)) := by
  apply List.ext_getElem (by simp [h, toBits])
  intro i h1 h2
  by_cases hi : i < R
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    show a[i] = a.getD i false
    rw [List.getD_eq_getElem _ _ h1]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp only [toBits, List.getElem_ofFn, List.length_ofFn]
    simp only [show R + (i - R) = i by omega, List.getD_eq_getElem _ _ h1]
    cases a[i] <;> rfl

/-! ## The bits at an isolated player -/

variable {X : Type*} [Fintype X] {G : TailoredGame X}

/-- The readable bits of an answer at a question. -/
def rdBits (lR : ℕ) (a : BitStr) : Fin lR → Bool := fun m => a.getD m false

/-- The linear bits of an answer at a question. -/
def lnBits (lR lL : ℕ) (a : BitStr) : Fin lL → Bool := fun m => a.getD (lR + m) false

variable (Cc : V.Questions n → Circuit) (hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m)

/-- **The bits of an isolated player's honest answer are X-bits** of the input strategy's
measurement at its question: for each value of its readable bits, affine in its linear bits. -/
theorem isXBit_diag (SV : PermStrategy (V.tgame n).doubled) (p : Bool × V.Questions n)
    (r : Role) (S : LIDT.CL.Ty) (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (Cc₀ : Circuit)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) (i : ℕ) :
    IsXBit (SV.toSync.P.M p) fun a => (honestBits d hM S (ldPolys L hLM
      (pairPcp L V n Tc Cc₀ p.2 p.2 a.1 a.1) r) q).getD i false := by
  set lR := (V.tgame n).lenR p.2
  set lL := (V.tgame n).lenL p.2
  refine isXBit_of_controlledAffine (SV.toSync.isPVMIn p) (fun a => rdBits lR a.1)
    (fun m => (SV.toSync_bit p m).2 m.2) (fun a => lnBits lR lL a.1)
    (fun m => (SV.toSync_bit p (lR + m)).1)
    (fun k u => ofBool ((honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc₀ p.2 p.2
      (List.ofFn k ++ toBits u) (List.ofFn k ++ toBits u)) r) q).getD i false))
    (fun k u v => by
      have := ofBool_getD_pairPcp_affine d hM hLM V n r S Tc Cc₀ p.2 p.2
        (aR := List.ofFn k) (bR := List.ofFn k) (by simp [lR]) (by simp [lR]) u v u v q i
      exact this) _ fun a ha => ?_
  have hlen := SV.toSync_len p a ha
  have e := eq_ofFn_append_toBits (R := lR) (N := lL) hlen
  exact congrArg (fun l : BitStr => (ofBool ((honestBits d hM S (ldPolys L hLM
    (pairPcp L V n Tc Cc₀ p.2 p.2 l l) r) q).getD i false) : ZMod 2)) e

/-- **The readable bits of an isolated player's honest answer are Z-bits** of the input strategy's
measurement at its question: functions of its readable bits. -/
theorem isZBit_diag (SV : PermStrategy (V.tgame n).doubled) (p : Bool × V.Questions n)
    (r : Role) (S : LIDT.CL.Ty) (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (Cc₀ : Circuit)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) {i : ℕ} (hi : i < lenR t j d L (r, S)) :
    IsZBit (SV.toSync.P.M p) fun a => (honestBits d hM S (ldPolys L hLM
      (pairPcp L V n Tc Cc₀ p.2 p.2 a.1 a.1) r) q).getD i false := by
  set lR := (V.tgame n).lenR p.2
  refine isZBit_of_readable (SV.toSync.isPVMIn p) (fun a => rdBits lR a.1)
    (fun m => (SV.toSync_bit p m).2 m.2)
    (fun k => (honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc₀ p.2 p.2
      (List.ofFn k) (List.ofFn k)) r) q).getD i false) _ fun a ha => ?_
  have hlen := SV.toSync_len p a ha
  have ht := take_eq_ofFn (a := a.1) (R := lR) (by rw [hlen]; exact Nat.le_add_right _ _)
  exact getD_pairPcp_readable d hM hLM V n r S Tc Cc₀ p.2 p.2 ht ht q hi

/-! ## The bits at the oracle -/

/-- The measurement of an oracle at a seed: the input strategy's measurements at both questions
of the seed, jointly. -/
def jointM (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n) :
    Verifier.Answers (V.tgame n).maxLen × Verifier.Answers (V.tgame n).maxLen →
      Matrix (Fin SV.toSync.d) (Fin SV.toSync.d) ℂ :=
  fun ab => SV.toSync.P.M (false, qA V n z) ab.1 * SV.toSync.P.M (true, qB V n z) ab.2

theorem doubled_mu_pos_seed (z : V.Questions n) :
    0 < (V.tgame n).toGame.doubled.μ (false, qA V n z) (true, qB V n z) := by
  rw [Game.doubled_μ]
  simp only [and_self, ite_true]
  show 0 < V.sampler.dist n _ _
  have hcard : (0 : ℝ) < Fintype.card (V.Questions n) := by exact_mod_cast Fintype.card_pos
  refine div_pos ?_ hcard
  have hz : z ∈ Finset.univ.filter fun w => (V.sampler.cl n .alice).eval w = qA V n z ∧
      (V.sampler.cl n .bob).eval w = qB V n z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl, rfl⟩
  exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩

theorem isPVMIn_jointM (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n) :
    IsPVMIn (jointM V n SV z) :=
  (SV.toSync.isPVMIn _).prod_of_commute (SV.toSync.isPVMIn _) fun a b =>
    SV.isPCC_toSync _ _ (doubled_mu_pos_seed V n z) a b

theorem jointM_ne_zero {SV : PermStrategy (V.tgame n).doubled} {z : V.Questions n}
    {ab : Verifier.Answers (V.tgame n).maxLen × Verifier.Answers (V.tgame n).maxLen}
    (h : jointM V n SV z ab ≠ 0) :
    SV.toSync.P.M (false, qA V n z) ab.1 ≠ 0 ∧ SV.toSync.P.M (true, qB V n z) ab.2 ≠ 0 := by
  refine ⟨fun h1 => h ?_, fun h2 => h ?_⟩
  · simp [jointM, h1]
  · simp [jointM, h2]

theorem isZBit_jointM_fst (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n)
    {g : Verifier.Answers (V.tgame n).maxLen → Bool}
    (hg : IsZBit (SV.toSync.P.M (false, qA V n z)) g) :
    IsZBit (jointM V n SV z) fun ab => g ab.1 := by
  have e : bitObs (jointM V n SV z) (fun ab => g ab.1) =
      bitObs (SV.toSync.P.M (false, qA V n z)) g :=
    bitObs_mul_fst _ _ (SV.toSync.isPVMIn _).sum_eq_one g
  unfold IsZBit at *
  rw [e]
  exact hg

theorem isZBit_jointM_snd (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n)
    {g : Verifier.Answers (V.tgame n).maxLen → Bool}
    (hg : IsZBit (SV.toSync.P.M (true, qB V n z)) g) :
    IsZBit (jointM V n SV z) fun ab => g ab.2 := by
  have e : bitObs (jointM V n SV z) (fun ab => g ab.2) =
      bitObs (SV.toSync.P.M (true, qB V n z)) g :=
    bitObs_mul_snd _ _ (SV.toSync.isPVMIn _).sum_eq_one g
  unfold IsZBit at *
  rw [e]
  exact hg

theorem isXBit_jointM_fst (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n)
    {g : Verifier.Answers (V.tgame n).maxLen → Bool}
    (hg : IsXBit (SV.toSync.P.M (false, qA V n z)) g) :
    IsXBit (jointM V n SV z) fun ab => g ab.1 := by
  have e : bitObs (jointM V n SV z) (fun ab => g ab.1) =
      bitObs (SV.toSync.P.M (false, qA V n z)) g :=
    bitObs_mul_fst _ _ (SV.toSync.isPVMIn _).sum_eq_one g
  unfold IsXBit at *
  rw [e]
  exact hg

theorem isXBit_jointM_snd (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n)
    {g : Verifier.Answers (V.tgame n).maxLen → Bool}
    (hg : IsXBit (SV.toSync.P.M (true, qB V n z)) g) :
    IsXBit (jointM V n SV z) fun ab => g ab.2 := by
  have e : bitObs (jointM V n SV z) (fun ab => g ab.2) =
      bitObs (SV.toSync.P.M (true, qB V n z)) g :=
    bitObs_mul_snd _ _ (SV.toSync.isPVMIn _).sum_eq_one g
  unfold IsXBit at *
  rw [e]
  exact hg

set_option maxHeartbeats 800000 in
/-- **The bits of the oracle's honest answer are X-bits** of its joint measurement: for each value
of the readable bits of both input answers, affine in their linear bits. -/
theorem isXBit_pair (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n)
    (S : LIDT.CL.Ty) (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (Cc₀ : Circuit)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) (i : ℕ) :
    IsXBit (jointM V n SV z) fun ab => (honestBits d hM S (ldPolys L hLM
      (pairPcp L V n Tc Cc₀ (qA V n z) (qB V n z) ab.1.1 ab.2.1) .oracle) q).getD i false := by
  set lRA := (V.tgame n).lenR (qA V n z)
  set lLA := (V.tgame n).lenL (qA V n z)
  set lRB := (V.tgame n).lenR (qB V n z)
  set lLB := (V.tgame n).lenL (qB V n z)
  refine isXBit_of_controlledAffine (isPVMIn_jointM V n SV z)
    (fun ab => Fin.append (rdBits lRA ab.1.1) (rdBits lRB ab.2.1)) (fun m => ?_)
    (fun ab => Sum.elim (lnBits lRA lLA ab.1.1) (lnBits lRB lLB ab.2.1)) (fun m => ?_)
    (fun k v => ofBool ((honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc₀ (qA V n z)
      (qB V n z) (List.ofFn (fun m => k (Fin.castAdd lRB m)) ++ toBits (fun m => v (.inl m)))
      (List.ofFn (fun m => k (Fin.natAdd lRA m)) ++ toBits (fun m => v (.inr m)))) .oracle)
        q).getD i false))
    (fun k v w => ?_) _ fun ab hab => ?_
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [Fin.append_left]
      exact isZBit_jointM_fst V n SV z ((SV.toSync_bit _ m).2 m.2)
    · simp only [Fin.append_right]
      exact isZBit_jointM_snd V n SV z ((SV.toSync_bit _ m).2 m.2)
  · rcases m with m | m
    · exact isXBit_jointM_fst V n SV z (SV.toSync_bit _ (lRA + m)).1
    · exact isXBit_jointM_snd V n SV z (SV.toSync_bit _ (lRB + m)).1
  · exact ofBool_getD_pairPcp_affine d hM hLM V n .oracle S Tc Cc₀ (qA V n z) (qB V n z)
      (by simp [lRA]) (by simp [lRB]) (fun m => v (.inl m)) (fun m => w (.inl m))
      (fun m => v (.inr m)) (fun m => w (.inr m)) q i
  · obtain ⟨ha, hb⟩ := jointM_ne_zero V n hab
    have hA := eq_ofFn_append_toBits (R := lRA) (N := lLA) (SV.toSync_len _ _ ha)
    have hB := eq_ofFn_append_toBits (R := lRB) (N := lLB) (SV.toSync_len _ _ hb)
    have e := congrArg₂ (fun l l' : BitStr => (ofBool ((honestBits d hM S (ldPolys L hLM
      (pairPcp L V n Tc Cc₀ (qA V n z) (qB V n z) l l') .oracle) q).getD i false) : ZMod 2)) hA hB
    simpa only [rdBits, lnBits, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
      using e

/-- **The readable bits of the oracle's honest answer are Z-bits** of its joint measurement:
functions of the readable bits of both input answers. -/
theorem isZBit_pair (SV : PermStrategy (V.tgame n).doubled) (z : V.Questions n)
    (S : LIDT.CL.Ty) (Tc : MvPolynomial (Fin L.m) (Fq t ht)) (Cc₀ : Circuit)
    (q : LIDT.CL.Question (Fq t ht) (2 ^ j)) {i : ℕ} (hi : i < lenR t j d L (.oracle, S)) :
    IsZBit (jointM V n SV z) fun ab => (honestBits d hM S (ldPolys L hLM
      (pairPcp L V n Tc Cc₀ (qA V n z) (qB V n z) ab.1.1 ab.2.1) .oracle) q).getD i false := by
  set lRA := (V.tgame n).lenR (qA V n z)
  set lRB := (V.tgame n).lenR (qB V n z)
  refine isZBit_of_readable (isPVMIn_jointM V n SV z)
    (fun ab => Fin.append (rdBits lRA ab.1.1) (rdBits lRB ab.2.1)) (fun m => ?_)
    (fun k => (honestBits d hM S (ldPolys L hLM (pairPcp L V n Tc Cc₀ (qA V n z) (qB V n z)
      (List.ofFn (fun m => k (Fin.castAdd lRB m))) (List.ofFn (fun m => k (Fin.natAdd lRA m))))
      .oracle) q).getD i false) _ fun ab hab => ?_
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [Fin.append_left]
      exact isZBit_jointM_fst V n SV z ((SV.toSync_bit _ m).2 m.2)
    · simp only [Fin.append_right]
      exact isZBit_jointM_snd V n SV z ((SV.toSync_bit _ m).2 m.2)
  · obtain ⟨ha, hb⟩ := jointM_ne_zero V n hab
    have hlA := SV.toSync_len _ _ ha
    have hlB := SV.toSync_len _ _ hb
    have e := getD_pairPcp_readable d hM hLM V n .oracle S Tc Cc₀ _ _
      (take_eq_ofFn (a := ab.1.1) (R := lRA) (by rw [hlA]; exact Nat.le_add_right _ _))
      (take_eq_ofFn (a := ab.2.1) (R := lRB) (by rw [hlB]; exact Nat.le_add_right _ _)) q hi
    simpa only [Fin.append_left, Fin.append_right, rdBits] using e

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.Complete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# ZPC completeness of the answer-reduced game

Slice P4d of `planning/aldous-lyons-track.md`: a perfect Z-aligned permutation strategy of the
input's `n`-th game gives one of the answer-reduced game presented by the typed data `tdata`
(`hasPerfectZPC_ar`), on the typed game of any family of CL functions whose questions carry the
oracularized input question and a question of the seeded low-degree test (`ArSampler`).

The strategy (II:10285, the completeness of thm:combi_ans_red):

1. the input's permutation strategy as a synchronous PCC strategy (`lem:zpc-pcc`), read on the
   seeded game `inSeeded` of the input;
2. its oracularization (`MIPRE.SeededGame.oracleStrategy`): the oracle measures both of its seed's
   questions jointly, an isolated player its own;
3. pulled back to the typed questions along their roles and oracularized parts (`pullStrat`), and
   pushed forward along the honest answers `honestAns` (`arStrat`).

It is PCC because the oracularization is, and perfect because the oracularized predicate accepts
every outcome it produces and `arPred_honest` turns that into acceptance by the typed data. Its bit
observables are signed permutations, diagonal at the readable bits, by `HonestBits`.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.Tailored.Intro Classical

/-! ## Support lemmas -/

theorem exists_of_dist_pos {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y] {qA : S → X}
    {qB : S → Y} {x : X} {y : Y} (h : 0 < SampledGame.dist qA qB x y) :
    ∃ s, qA s = x ∧ qB s = y := by
  rw [SampledGame.dist_eq_card] at h
  have hc : 0 < (Finset.univ.filter fun s => qA s = x ∧ qB s = y).card := by
    by_contra h0
    rw [Nat.le_zero.1 (not_lt.1 h0)] at h
    simp at h
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hc
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

theorem oDist_oquestion_pos {Vs A : Type*} [Fintype Vs] [DecidableEq Vs] [Nonempty Vs]
    (Sd : SeededGame Vs A) (r₁ r₂ : Role) (z : Vs) :
    0 < Sd.oDist (Sd.oquestion r₁ z) (Sd.oquestion r₂ z) := by
  unfold SeededGame.oDist
  refine Finset.sum_pos' (fun _ _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    ⟨(r₁, r₂, z), Finset.mem_univ _, ?_⟩
  rw [if_pos rfl, mul_one]
  exact inv_pos.2 (by exact_mod_cast Fintype.card_pos)

/-! ## The bits of the oracularized measurements -/

section OracleBits

variable {Vs A : Type*} [Fintype Vs] [DecidableEq Vs] [Nonempty Vs] [Fintype A] [DecidableEq A]
  (Sd : SeededGame Vs A) (T : SyncStrategy Sd.toGame.doubled)

theorem bitObs_oracleOp_oracle (z : Vs) (g : OAns A → Bool) :
    bitObs (Sd.oracleOp T (.oracle, z)) g =
      bitObs (fun ab : A × A => T.P.M (false, Sd.LA z) ab.1 * T.P.M (true, Sd.LB z) ab.2)
        (fun ab => g (.pair ab.1 ab.2)) := by
  unfold bitObs pvmObs
  rw [OAns.sum_eq]
  simp

theorem bitObs_oracleOp_alice (x : Vs) (g : OAns A → Bool) :
    bitObs (Sd.oracleOp T (.alice, x)) g = bitObs (T.P.M (false, x)) (fun a => g (.single a)) := by
  unfold bitObs pvmObs
  rw [OAns.sum_eq]
  simp

theorem bitObs_oracleOp_bob (y : Vs) (g : OAns A → Bool) :
    bitObs (Sd.oracleOp T (.bob, y)) g = bitObs (T.P.M (true, y)) (fun b => g (.single b)) := by
  unfold bitObs pvmObs
  rw [OAns.sum_eq]
  simp

end OracleBits

/-! ## The answer-reduced typed game -/

/-- The type graph of the answer-reduced game: complete, loops included. -/
def arGraph : Role × LIDT.CL.Ty → Role × LIDT.CL.Ty → Prop := fun _ _ => True

instance : DecidableRel arGraph := fun _ _ => isTrue trivial

instance : Nonempty LIDT.CL.Ty := ⟨.point⟩

theorem arGraph_symm (u v : Role × LIDT.CL.Ty) (_ : arGraph u v) : arGraph v u := trivial

theorem arGraph_nonempty : (CL.Graph.edges arGraph).Nonempty :=
  ⟨Classical.arbitrary _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} (d : ℕ) (hM : 2 ^ j ∣ Fintype.card (Fq t ht))
  (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM) (L : PcpDims) (hLM : L.m ≤ 2 ^ j)
  {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ) (Cc : V.Questions n → Circuit)
  (hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m)

/-- The typed questions of the answer-reduced game at index `n`. -/
abbrev ArQ : Type :=
  CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t))

/-- **The reference predicate of the answer-reduced game**: the typed data accepts the
answers. -/
def arDt (B : ℕ) (u v : ArQ (t := t) (j := j) V n) (a b : Verifier.Answers B) : Bool :=
  decide ((tdata t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm)).Accepts u v a.1 b.1)

/-- **A sampler of the answer-reduced game**: CL functions on the typed questions whose questions
carry the oracularized input question of the seed's input part, in the type's role, and the
question of the seeded low-degree test of the seed's low-degree part, of the type's low-degree
type. -/
structure ArSampler {ℓ : ℕ}
    (P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ) :
    Prop where
  exactlyOn : ∀ w u, (P w u).ExactlyOn Finset.univ
  role : ∀ w u s, rolePart t j (V.sampler.dim n) ((P w u).eval s) =
    ((inSeeded V n).oquestion u.1 (leftPart s)).2
  ld : ∀ w u s, ldPart t ht j (V.sampler.dim n) ((P w u).eval s) =
    ((regs j).pres sel u.2).eval (ldPart t ht j (V.sampler.dim n) s)

variable {ℓ : ℕ}
  (P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ) (B : ℕ)

/-- The answer-reduced typed game, on the typed questions of `P`, accepting by the typed data. -/
abbrev arGame :
    Game (ArQ (t := t) (j := j) V n) (ArQ (t := t) (j := j) V n) (Verifier.Answers B)
      (Verifier.Answers B) :=
  CL.Detyping.typedGame arGraph arGraph_nonempty P (arDt d hM sel L hLM V n Cc hm B)

/-- On the support of the doubled typed game, the two questions are read off one seed. -/
theorem arGame_support {p q : Bool × ArQ (t := t) (j := j) V n}
    (h : 0 < (arGame d hM sel L hLM V n Cc hm P B).doubled.μ p q) :
    p.1 = false ∧ q.1 = true ∧ ∃ s, p.2.2 = (P false p.2.1).eval s ∧
      q.2.2 = (P true q.2.1).eval s := by
  rw [Game.doubled_μ] at h
  by_cases hpq : p.1 = false ∧ q.1 = true
  · rw [if_pos hpq] at h
    obtain ⟨⟨e, s⟩, h1, h2⟩ := exists_of_dist_pos h
    refine ⟨hpq.1, hpq.2, s, ?_, ?_⟩
    · rw [← h1]
      rfl
    · rw [← h2]
      rfl
  · rw [if_neg hpq] at h
    exact absurd h (lt_irrefl 0)

/-- The oracularized part of a typed question, with its role. -/
def piQ (p : Bool × ArQ (t := t) (j := j) V n) : Role × V.Questions n :=
  (p.2.1.1, rolePart t j (V.sampler.dim n) p.2.2)

theorem piQ_eq {w : Bool} {u : Role × LIDT.CL.Ty} {s : Fin (V.sampler.dim n + D j * t) → 𝔽₂}
    (hP : ArSampler hM sel V n P) :
    piQ V n (w, (u, (P w u).eval s)) = (inSeeded V n).oquestion u.1 (leftPart s) := by
  refine Prod.ext ?_ ?_
  · exact (SeededGame.oquestion_fst _ _ _).symm
  · exact hP.role w u s

/-- **On the support, the oracularized parts of two typed questions have positive weight** in the
oracularized game. -/
theorem oDist_piQ_pos (hP : ArSampler hM sel V n P) {p q : Bool × ArQ (t := t) (j := j) V n}
    (h : 0 < (arGame d hM sel L hLM V n Cc hm P B).doubled.μ p q) :
    0 < (inSeeded V n).oDist (piQ V n p) (piQ V n q) := by
  obtain ⟨hp, hq, s, h1, h2⟩ := arGame_support d hM sel L hLM V n Cc hm P B h
  obtain ⟨w, u, c⟩ := p
  obtain ⟨w', v, c'⟩ := q
  simp only at hp hq h1 h2
  subst hp hq h1 h2
  rw [piQ_eq hM sel V n P hP, piQ_eq hM sel V n P hP]
  exact oDist_oquestion_pos _ _ _ _

/-! ## The strategy -/

/-- The auxiliary game on the typed questions: the weights of the answer-reduced game, and the
oracularized predicate on the oracularized parts. -/
def auxGame : SynchronousGame (Bool × ArQ (t := t) (j := j) V n)
    (OAns (Verifier.Answers (V.tgame n).maxLen)) where
  μ := (arGame d hM sel L hLM V n Cc hm P B).doubled.μ
  μ_nonneg := (arGame d hM sel L hLM V n Cc hm P B).doubled.μ_nonneg
  μ_sum_one := (arGame d hM sel L hLM V n Cc hm P B).doubled.μ_sum_one
  D p q o o' := (inSeeded V n).oaccepts (piQ V n p) (piQ V n q) o o'
  synchronous _ _ _ h := (inSeeded V n).oaccepts_eq_false_of_ne h

/-- **The oracularized strategy, pulled back to the typed questions** along their oracularized
parts. -/
def pullStrat (O : SyncStrategy (inSeeded V n).oracular) :
    SyncStrategy (auxGame d hM sel L hLM V n Cc hm P B) where
  d := O.d
  d_pos := O.d_pos
  P :=
    { M := fun p => O.P.M (piQ V n p)
      selfAdjoint := fun _ => O.P.selfAdjoint _
      projective := fun _ => O.P.projective _
      normalized := fun _ => O.P.normalized _ }

variable (SV : PermStrategy (V.tgame n).doubled)

/-- The input's synchronous strategy, read on the seeded game of the input. -/
def inSync : SyncStrategy (inSeeded V n).toGame.doubled :=
  SV.toSync.copy _

theorem inSync_mu (x y : Bool × V.Questions n) :
    (inSeeded V n).toGame.doubled.μ x y = (V.tgame n).toGame.doubled.μ x y := rfl

theorem isPCC_inSync : (inSync V n SV).IsPCC :=
  SyncStrategy.isPCC_copy SV.isPCC_toSync _ (inSync_mu V n)

theorem value_inSync (h : SV.value = 1) : (inSync V n SV).value = 1 :=
  (SV.toSync.value_copy _ (inSync_mu V n) fun _ _ _ _ => rfl).trans
    (by rw [SV.value_toSync, h])

/-- The oracularization of the input's strategy. -/
def orStrat : SyncStrategy (inSeeded V n).oracular :=
  (inSeeded V n).oracleStrategy (inSync V n SV) (isPCC_inSync V n SV)

theorem isPCC_pullStrat (hP : ArSampler hM sel V n P) :
    (pullStrat d hM sel L hLM V n Cc hm P B (orStrat V n SV)).IsPCC :=
  fun _ _ h o o' => (inSeeded V n).isPCC_oracleStrategy _ (isPCC_inSync V n SV) _ _
    (oDist_piQ_pos d hM sel L hLM V n Cc hm P B hP h) o o'

theorem value_pullStrat (hP : ArSampler hM sel V n P) (hSV : SV.value = 1) :
    (pullStrat d hM sel L hLM V n Cc hm P B (orStrat V n SV)).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  refine tracialValue_eq_one_of_re_eq_zero _ _ _ ?_
  intro p q hμ o o' hrej
  rw [show (pullStrat d hM sel L hLM V n Cc hm P B (orStrat V n SV)).P.M p o *
      (pullStrat d hM sel L hLM V n Cc hm P B (orStrat V n SV)).P.M q o' = 0 from
    (inSeeded V n).oracleOp_mul_eq_zero (inSync V n SV) (isPCC_inSync V n SV)
      (value_inSync V n SV hSV) (oDist_piQ_pos d hM sel L hLM V n Cc hm P B hP hμ) hrej]
  rw [normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

variable {B}

/-- The honest answer, as an answer of the game. -/
def arAns (hB : ∀ u, len t j d L u ≤ B) (p : Bool × ArQ (t := t) (j := j) V n)
    (o : OAns (Verifier.Answers (V.tgame n).maxLen)) : Verifier.Answers B :=
  ⟨honestAns d hM L sel hLM V n Cc hm p.2 o, by rw [length_honestAns]; exact hB _⟩

/-- **The honest strategy of the answer-reduced game.** -/
def arStrat (hB : ∀ u, len t j d L u ≤ B) :
    SyncStrategy (arGame d hM sel L hLM V n Cc hm P B).doubled :=
  (pullStrat d hM sel L hLM V n Cc hm P B (orStrat V n SV)).mergeAnswersByQuestion _
    (arAns d hM sel L hLM V n Cc hm hB)

theorem isPCC_arStrat (hP : ArSampler hM sel V n P) (hB : ∀ u, len t j d L u ≤ B) :
    (arStrat d hM sel L hLM V n Cc hm P SV hB).IsPCC :=
  SyncStrategy.isPCC_mergeAnswersByQuestion _ _ _ (fun _ _ => rfl)
    (isPCC_pullStrat d hM sel L hLM V n Cc hm P B SV hP)

theorem value_arStrat {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp L V n prm Cc Tt) (hd : 17 ≤ d) (hP : ArSampler hM sel V n P)
    (hB : ∀ u, len t j d L u ≤ B) (hSV : SV.value = 1) :
    (arStrat d hM sel L hLM V n Cc hm P SV hB).value = 1 := by
  refine SyncStrategy.perfect_mergeAnswersByQuestion _ _ _ (fun _ _ => rfl) ?_
    (value_pullStrat d hM sel L hLM V n Cc hm P B SV hP hSV)
  intro p q o o' hμ _ _ hacc
  obtain ⟨hp, hq, s, h1, h2⟩ := arGame_support d hM sel L hLM V n Cc hm P B hμ
  rw [Game.doubled_D, if_pos ⟨hp, hq⟩]
  show arDt d hM sel L hLM V n Cc hm B p.2 q.2 (arAns d hM sel L hLM V n Cc hm hB p o)
    (arAns d hM sel L hLM V n Cc hm hB q o') = true
  rw [arDt, decide_eq_true_iff, accepts_iff]
  refine ⟨length_honestAns _ _ _ _ _ _ _ _ _ _ _, length_honestAns _ _ _ _ _ _ _ _ _ _ _, ?_⟩
  obtain ⟨w, u, c⟩ := p
  obtain ⟨w', v, c'⟩ := q
  simp only at hp hq h1 h2
  subst hp hq h1 h2
  have hacc' : (inSeeded V n).oaccepts ((inSeeded V n).oquestion u.1 (leftPart s))
      ((inSeeded V n).oquestion v.1 (leftPart s)) o o' = true := by
    rw [← piQ_eq hM sel V n P hP, ← piQ_eq hM sel V n P hP]
    exact hacc
  exact arPred_honest d hM L sel hLM V n Cc hm H hd s (u, (P false u).eval s)
    (v, (P true v).eval s) (hP.role false u s) (hP.role true v s) (hP.ld false u s)
    (hP.ld true v s) o o' hacc'

/-- **The honest strategy charges only answers of the types' lengths.** -/
theorem arStrat_support (hB : ∀ u, len t j d L u ≤ B) (q : Bool × ArQ (t := t) (j := j) V n)
    (a : Verifier.Answers B) (ha : ¬a.1.length = len t j d L q.2.1) :
    (arStrat d hM sel L hLM V n Cc hm P SV hB).P.M q a = 0 := by
  change ∑ o ∈ Finset.univ.filter (fun o => arAns d hM sel L hLM V n Cc hm hB q o = a), _ = 0
  refine Finset.sum_eq_zero fun o ho => absurd ?_ ha
  rw [← (Finset.mem_filter.1 ho).2]
  exact length_honestAns _ _ _ _ _ _ _ _ _ _ _

/-- The bit observables of the honest strategy, as those of the oracularized measurement along the
honest answers. -/
theorem isXBit_arStrat_iff (hB : ∀ u, len t j d L u ≤ B) (q : Bool × ArQ (t := t) (j := j) V n)
    (f : Verifier.Answers B → Bool) :
    IsXBit ((arStrat d hM sel L hLM V n Cc hm P SV hB).P.M q) f ↔
      IsXBit ((inSeeded V n).oracleOp (inSync V n SV) (piQ V n q))
        (f ∘ arAns d hM sel L hLM V n Cc hm hB q) :=
  isXBit_merge_iff _ _ f

theorem isZBit_arStrat_iff (hB : ∀ u, len t j d L u ≤ B) (q : Bool × ArQ (t := t) (j := j) V n)
    (f : Verifier.Answers B → Bool) :
    IsZBit ((arStrat d hM sel L hLM V n Cc hm P SV hB).P.M q) f ↔
      IsZBit ((inSeeded V n).oracleOp (inSync V n SV) (piQ V n q))
        (f ∘ arAns d hM sel L hLM V n Cc hm hB q) :=
  isZBit_merge_iff _ _ f

/-- **The answer bits of the honest strategy are X-bits.** -/
theorem isXBit_arStrat (hB : ∀ u, len t j d L u ≤ B) (q : Bool × ArQ (t := t) (j := j) V n)
    (i : ℕ) :
    IsXBit ((arStrat d hM sel L hLM V n Cc hm P SV hB).P.M q) fun a => a.1.getD i false := by
  rw [isXBit_arStrat_iff]
  obtain ⟨w, ⟨r, S⟩, c⟩ := q
  cases r
  · unfold IsXBit
    rw [piQ, bitObs_oracleOp_oracle]
    exact isXBit_pair d hM hLM V n SV _ S _ _ _ i
  · unfold IsXBit
    rw [piQ, bitObs_oracleOp_alice]
    exact isXBit_diag d hM hLM V n SV (false, _) .alice S _ _ _ i
  · unfold IsXBit
    rw [piQ, bitObs_oracleOp_bob]
    exact isXBit_diag d hM hLM V n SV (true, _) .bob S _ _ _ i

/-- **The readable answer bits of the honest strategy are Z-bits.** -/
theorem isZBit_arStrat (hB : ∀ u, len t j d L u ≤ B) (q : Bool × ArQ (t := t) (j := j) V n)
    {i : ℕ} (hi : i < lenR t j d L q.2.1) :
    IsZBit ((arStrat d hM sel L hLM V n Cc hm P SV hB).P.M q) fun a => a.1.getD i false := by
  rw [isZBit_arStrat_iff]
  obtain ⟨w, ⟨r, S⟩, c⟩ := q
  cases r
  · unfold IsZBit
    rw [piQ, bitObs_oracleOp_oracle]
    exact isZBit_pair d hM hLM V n SV _ S _ _ _ hi
  · unfold IsZBit
    rw [piQ, bitObs_oracleOp_alice]
    exact isZBit_diag d hM hLM V n SV (false, _) .alice S _ _ _ hi
  · unfold IsZBit
    rw [piQ, bitObs_oracleOp_bob]
    exact isZBit_diag d hM hLM V n SV (true, _) .bob S _ _ _ hi

/-! ## Completeness -/

/-- **ZPC completeness of the answer-reduced game** (the completeness of thm:combi_ans_red,
II:10285): if the input's `n`-th game has a perfect Z-aligned permutation strategy, so does the
answer-reduced game presented by the typed data `tdata` on the typed game of an answer-reduced
sampler — for a degree `d ≥ 17`, an answer bound at least the types' lengths, and circuits under
which the honest PCPs of accepted answers satisfy the checks. -/
theorem hasPerfectZPC_ar {prm : PolyTimeFun ℕ (Unary × Unary)} {Tt : ℕ}
    (H : HonestHyp L V n prm Cc Tt) (hd : 17 ≤ d) (hP : ArSampler hM sel V n P) (hℓ : 0 < ℓ)
    (hB : ∀ u, len t j d L u ≤ B) (hV : V.HasPerfectZPC n) :
    (presented arGraph (CL.Detyping.game arGraph P (arDt d hM sel L hLM V n Cc hm B))
      (tdata t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm))).doubled.HasPerfectZPC := by
  obtain ⟨SV, hSV⟩ := hV
  refine hasPerfectZPC_presented_typed arGraph arGraph_symm arGraph_nonempty P hP.exactlyOn hℓ
    (arDt d hM sel L hLM V n Cc hm B) _ (fun _ a => a.1)
    (fun u a => a.1.length = len t j d L u.1) ⟨[], Nat.zero_le _⟩ (fun u a ha => ha)
    (fun u v a b _ _ _ h => of_decide_eq_true h) (arStrat d hM sel L hLM V n Cc hm P SV hB)
    (isPCC_arStrat d hM sel L hLM V n Cc hm P SV hP hB)
    (value_arStrat d hM sel L hLM V n Cc hm P SV H hd hP hB hSV)
    (fun q a ha => arStrat_support d hM sel L hLM V n Cc hm P SV hB q a ha)
    (fun q i => isXBit_arStrat d hM sel L hLM V n Cc hm P SV hB q i)
    (fun q i hi => (isZBit_arStrat d hM sel L hLM V n Cc hm P SV hB q hi).2)

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArFamily -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The CL functions of the answer-reduced sampler

The answer-reduced sampler (`defn:combi_ans_red`, II:10285) is the direct sum of the oracularized
input sampler and the seeded low-degree test's presentation, downsized over `F₂` along the Shoup
basis (as in the MIP* answer reduction's `MIPRE.AnswerReduction.cl`). Here are its CL functions,
one per type `(r, S) ∈ Role × LIDT.CL.Ty`, the same for both players:

* the oracularized half is `roleFamily` of the input sampler's CL functions (the oracle reads the
  seed itself, an isolated player its own question), for an input of level `ℓ + 1`;
* the low-degree half is the presentation `LIDT.CL.Regs.pres` of the type, downsized and
  numbered (`ldCl`);
* both padded to `max (ℓ + 1) 3` levels, the oracularized half first (`arCl`). Detyping adds two
  levels (`CL.Detyping.sampler`), so the output sampler has `max (ℓ + 1) 3 + 2` levels, the
  `max ((ℓ + 1) + 2) 5` of `TailoredAnswerReduction`, as in the MIP* answer reduction's
  `MIPRE.AnswerReduction.level`.

`arSampler_arCl`: they form an answer-reduced sampler (`ArSampler`), the hypothesis under which
`hasPerfectZPC_ar` and `valStar_ar_sound` hold. The oracularized game of the input
(`inSeeded`) reads the input's CL functions lifted one level (`liftedCl`), which have the same
values.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open MIPRE.CL MIPRE.CL.CLFun MIPRE.SAT

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM) {ℓ : ℕ} (V : TailoredVerifier ℓ) (n : ℕ)

/-- The input sampler's CL functions at index `n`, one level up. -/
def liftedCl : Player → CLFun 𝔽₂ (Fin (V.sampler.dim n)) (ℓ + 1) :=
  fun w => (V.sampler.cl n w).liftTo Finset.univ (ℓ + 1) (Nat.le_succ ℓ)

theorem liftedCl_exactlyOn (w : Player) : (liftedCl V n w).ExactlyOn Finset.univ :=
  (V.sampler.cl_exactlyOn n w).liftTo _ _

variable (t ht) in
/-- **The low-degree half**: the presentation of the seeded low-degree test at a type, downsized
along the Shoup basis and numbered. -/
def ldCl (S : LIDT.CL.Ty) : CLFun 𝔽₂ (Fin (D j * t)) 3 :=
  (((regs j).pres sel S).downsize (shoupPowerBasis t ht)).reindex finProdFinEquiv

theorem ldCl_exactlyOn (S : LIDT.CL.Ty) : (ldCl t ht sel S).ExactlyOn Finset.univ := by
  have h := ((regs j).pres_exactlyOn sel S).downsize (shoupPowerBasis t ht)
  rw [Finset.univ_product_univ] at h
  have h' := h.reindex finProdFinEquiv
  rwa [Finset.map_univ_equiv] at h'

section Family

variable {k : ℕ} (W : TailoredVerifier (k + 1))

/-- **The CL function of the answer-reduced sampler** at a type: the oracularized input question on
the first coordinates, the seeded low-degree test's question on the rest. -/
def arCl (u : Role × LIDT.CL.Ty) :
    CLFun 𝔽₂ (Fin (W.sampler.dim n + D j * t)) (max (k + 1) 3) :=
  prodCL (max (k + 1) 3) (roleFamily (W.sampler.cl n) u.1) (ldCl t ht sel u.2) (le_max_left _ _)
    (le_max_right _ _)

theorem arCl_exactlyOn (u : Role × LIDT.CL.Ty) : (arCl sel n W u).ExactlyOn Finset.univ :=
  ExactlyOn.prodCL _ (exactlyOn_roleFamily (W.sampler.cl_exactlyOn n) u.1)
    (ldCl_exactlyOn sel u.2) _ _

theorem eval_arCl (u : Role × LIDT.CL.Ty) (s : Fin (W.sampler.dim n + D j * t) → 𝔽₂) :
    (arCl sel n W u).eval s = Fin.append ((roleFamily (W.sampler.cl n) u.1).eval (leftPart s))
      ((ldCl t ht sel u.2).eval (rightPart s)) := by
  rw [← truncate_self (arCl sel n W u), arCl, eval_truncate_prodCL _
    (exactlyOn_roleFamily (W.sampler.cl_exactlyOn n) u.1) (ldCl_exactlyOn sel u.2),
    eval_truncate_of_le _ (by omega), eval_truncate_of_le _ (by omega)]

/-- **The oracularized half of a question** is the oracularized question of the seed's input part,
in the type's role. -/
theorem rolePart_arCl (u : Role × LIDT.CL.Ty) (s : Fin (W.sampler.dim n + D j * t) → 𝔽₂) :
    rolePart t j (W.sampler.dim n) ((arCl sel n W u).eval s) =
      ((inSeeded W n).oquestion u.1 (leftPart s)).2 := by
  rw [rolePart, eval_arCl, leftPart_append]
  obtain ⟨r, S⟩ := u
  cases r
  · exact eval_ident _ _
  · rfl
  · rfl

/-- **The low-degree half of a question** is the seeded test's question of the seed's low-degree
part. -/
theorem ldPart_arCl (u : Role × LIDT.CL.Ty) (s : Fin (W.sampler.dim n + D j * t) → 𝔽₂) :
    ldPart t ht j (W.sampler.dim n) ((arCl sel n W u).eval s) =
      ((regs j).pres sel u.2).eval (ldPart t ht j (W.sampler.dim n) s) := by
  rw [ldPart, eval_arCl, rightPart_append]
  have e : rightPart s = reindexEquiv finProdFinEquiv (downsizeEquiv (shoupPowerBasis t ht)
      (ldPart t ht j (W.sampler.dim n) s)) := by
    simp only [ldPart, LinearEquiv.apply_symm_apply]
  rw [e, ldCl, eval_reindex, eval_downsize]
  simp only [LinearEquiv.symm_apply_apply]

/-- **The answer-reduced sampler's CL functions form an answer-reduced sampler.** -/
theorem arSampler_arCl : ArSampler hM sel W n fun _ u => arCl sel n W u where
  exactlyOn _ u := arCl_exactlyOn sel n W u
  role _ u s := rolePart_arCl sel n W u s
  ld _ u s := ldPart_arCl sel n W u s

end Family

end MIPRE.Tailored.AnsRed.Typed

end
end


