-- Prove2me | Definitions.hex_7e.hex_ec.Def_NCTBatch207
-- name    : NCTBatch207
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:47:14.027541+00:00
-- url     : https://prove2.me/theorems/7eec0d62-6f57-5bcf-9b9d-a5a7fcfe0e83
-- title:
--   Consistency of the decoded answers at points
-- statement:
--   The point relations identify the parts of the reduced strategy that stand for evaluations of the extracted proof. Correctness of the stage programs permits these estimates to be applied to the implemented sampler.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/SoundIndiff.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.SoundRelations, MIPRE.Background.AnswerReduction.StageCorrect, MIPRE.Background.Tailored.AnswerReduction.SoundPoly.

import Definitions.hex_29.hex_fd.Def_NCTBatch203
import Definitions.hex_d3.hex_28.Def_NCTBatch196
import Definitions.hex_a6.hex_09.Def_NCTBatch045
import Definitions.hex_aa.hex_54.Def_NCTBatch050

/- MIPRE.Background.Tailored.AnswerReduction.SoundRelations -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Soundness of the answer-reduced game: the point relations

The relations between the measurements of the strategy `T` and the polynomial measurements of
`SoundExtract`, on the common index `(z, w)` of a seed of the input sampler and a vector of the
low-degree test's registers, both uniform. Every relation is a disagreement
(`BipartiteModel.dis`) between a family of Alice's measurements and a family of Bob's.

* **From the typed game** (`sum_dis_edge_le`): at one type pair, a check forcing two readings of
  the answers to agree bounds their disagreement by the failure there, `81` times the typed
  failure after summing. The consistency check (II:10449, check 2) at two point questions, one
  of an isolated role and one of the oracle, forces the role's point values to be the oracle's
  at the role's slots (`pvR_eq_pvO_of_arDt`).
* **From the extraction** (`sum_dis_MA_GB_le`, `sum_dis_GA_MB_le`, `sum_dis_GA_GB_le`): the three
  conclusions of the seeded test's soundness, the uniform point of the test read off the
  registers of a uniform vector (`LIDT.CL.Regs.sum_ptOf_le`), averaged over the seeds.

They chain across the two players (`BipartiteModel.sum_dis_triangle`): an isolated role's
polynomials evaluated at the point against the oracle's at the role's slots, both ways
(`sum_dis_GAr_GBO_le`, `sum_dis_GAO_GBr_le`). This is the paper's comparison of `ℋ^{(A,x)}` with
`ℋ^{(O,z)}_{[Restrict_1]}` (II:10703), before Schwartz–Zippel.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset MIPRE.CL MIPRE.SAT MIPRE.LIDT

/-! ## Readings -/

section Readings

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} {L : PcpDims}

variable (t ht j d) in
/-- The value of the `c`-th codeword of a point answer. -/
def pv {B : ℕ} (c : ℕ) (a : Verifier.Answers B) : Fq t ht := cw t ht j d .point a.1 c 0

variable (t ht j d L) in
/-- The values of a role's codewords in a point answer. -/
def pvR {B : ℕ} (r : Role) (a : Verifier.Answers B) : Fin (slotsOf L r).length → Fq t ht :=
  fun c => pv t ht j d c a

variable (L) in
/-- The oracle's codeword in the slot of a role's codeword. -/
def oc (r : Role) (c : Fin (slotsOf L r).length) : Fin (slotsOf L .oracle).length :=
  ⟨idxO ((slotsOf L r).get c), idxO_lt _⟩

variable (t ht j d L) in
/-- The values of an oracle point answer in a role's slots. -/
def pvO {B : ℕ} (r : Role) (a : Verifier.Answers B) : Fin (slotsOf L r).length → Fq t ht :=
  fun c => pvR t ht j d L .oracle a (oc L r c)

/-- The evaluations at a point of a tuple of polynomials. -/
def evalR {k : ℕ} (u : Fin (2 ^ j) → Fq t ht)
    (g : Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)) : Fin k → Fq t ht :=
  fun c => (g c).eval u

variable (L) in
/-- An oracle's polynomials in a role's slots. -/
def restr (r : Role) (f : PolyR t ht j d L .oracle) : PolyR t ht j d L r := fun c => f (oc L r c)

/-- The reading of a tuple at a role's slots. -/
def selR {X : Type*} (r : Role) (v : Fin (slotsOf L .oracle).length → X) :
    Fin (slotsOf L r).length → X :=
  fun c => v (oc L r c)

theorem evalR_restr (r : Role) (u : Fin (2 ^ j) → Fq t ht) (f : PolyR t ht j d L .oracle) :
    evalR u (restr L r f) = selR r (evalR u f) := rfl

theorem pvO_eq {B : ℕ} (r : Role) (a : Verifier.Answers B) :
    pvO t ht j d L r a = selR r (pvR t ht j d L .oracle a) := rfl

end Readings

/-! ## The relations -/

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}

open Classical in
/-- **What acceptance by the typed data says**: the four checks on the field elements. -/
theorem arPred_of_arDt
    {u v : CL.Detyping.Question (Role × LIDT.CL.Ty) (Fin (V.sampler.dim n + D j * t))}
    {a b : Verifier.Answers B} (h : arDt d hM sel L hLM V n Cc hm B u v a b = true) :
    ArPred t ht j d L (V.sampler.dim n) sel hLM (circOf L V n Cc hm) u v a.1 b.1 :=
  ((accepts_iff t ht j d L _ sel hLM _ u v a.1 b.1).1 (of_decide_eq_true h)).2.2

/-- **The consistency check**, an isolated role's point against the oracle's: the role's point
values are the oracle's in the role's slots. -/
theorem pvR_eq_pvO_of_arDt {r : Role} (hr : r ≠ .oracle) {z : V.Questions n}
    {w : Fin (D j) → Fq t ht} {a b : Verifier.Answers B}
    (h : arDt d hM sel L hLM V n Cc hm B (arQr sel _ r (oq V n r z) (ldq sel .point w))
      (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w)) a b = true) :
    pvR t ht j d L r a = pvO t ht j d L r b := by
  have h2 := (arPred_of_arDt h).2.1 rfl
  funext c
  cases r with
  | oracle => exact absurd rfl hr
  | alice => exact h2 c 0 Nat.one_pos
  | bob => exact h2 c 0 Nat.one_pos

/-- **The consistency check**, the oracle's point against an isolated role's. -/
theorem pvO_eq_pvR_of_arDt {r : Role} (hr : r ≠ .oracle) {z : V.Questions n}
    {w : Fin (D j) → Fq t ht} {a b : Verifier.Answers B}
    (h : arDt d hM sel L hLM V n Cc hm B (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))
      (arQr sel _ r (oq V n r z) (ldq sel .point w)) a b = true) :
    pvO t ht j d L r a = pvR t ht j d L r b := by
  have h2 := (arPred_of_arDt h).2.1 rfl
  funext c
  cases r with
  | oracle => exact absurd rfl hr
  | alice => exact (h2 c 0 Nat.one_pos).symm
  | bob => exact (h2 c 0 Nat.one_pos).symm

variable (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d) (hP : ArSampler hM sel V n P)

include hP in
/-- **One type pair bounds a summed disagreement**: at most `81` times the typed failure, per
seed. -/
theorem sum_dis_edge_le (uv : (Role × LIDT.CL.Ty) × (Role × LIDT.CL.Ty)) {C : Type*} [Fintype C]
    [DecidableEq C] (f g : V.Questions n → (Fin (D j) → Fq t ht) → Verifier.Answers B → C)
    (hD : ∀ z w a b, arDt d hM sel L hLM V n Cc hm B
      (arQr sel _ uv.1.1 (oq V n uv.1.1 z) (ldq sel uv.1.2 w))
      (arQr sel _ uv.2.1 (oq V n uv.2.1 z) (ldq sel uv.2.2 w)) a b = true → f z w a = g z w b) :
    ∑ z, ∑ w, M.dis ((T.PA (arQr sel _ uv.1.1 (oq V n uv.1.1 z) (ldq sel uv.1.2 w))).map (f z w))
        ((T.PB (arQr sel _ uv.2.1 (oq V n uv.2.1 z) (ldq sel uv.2.2 w))).map (g z w))
      ≤ 81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
        (1 - T.value) :=
  le_trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ =>
    M.dis_map_le_condFail (f z w) (g z w) (hD z w)) (sum_edge_le T hP uv)

theorem tuplePOVMA_roleStrat (r : Role) (y : V.Questions n) (u : Fin (2 ^ j) → Fq t ht) :
    Simul.tuplePOVMAIn hM (roleStrat T r y) u =
      (T.PA (arQr sel _ r y (.point u))).map (pvR t ht j d L r) := by
  unfold Simul.tuplePOVMAIn roleStrat BipartiteModel.ProjStrat.adapt
  rw [POVMIn.map_map]
  rfl

theorem tuplePOVMB_roleStrat (r : Role) (y : V.Questions n) (u : Fin (2 ^ j) → Fq t ht) :
    Simul.tuplePOVMBIn hM (roleStrat T r y) u =
      (T.PB (arQr sel _ r y (.point u))).map (pvR t ht j d L r) := by
  unfold Simul.tuplePOVMBIn roleStrat BipartiteModel.ProjStrat.adapt
  rw [POVMIn.map_map]
  rfl

theorem evalTuplePOVMIn_eq {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    {k : ℕ} (G : POVMIn (Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)) R)
    (u : Fin (2 ^ j) → Fq t ht) : Simul.evalTuplePOVMIn G u = G.map (evalR u) := rfl

include hP in
/-- **Averaging over the seeds**: a per-seed bound by the error at the seed's oracularized
question becomes a bound by the error at `9` times the typed failure. -/
theorem sum_le_of_dS (r : Role) (F : V.Questions n → (Fin (D j) → Fq t ht) → ℝ)
    (hF : ∀ z, ∑ w, F z w ≤ Fintype.card (Fin (D j) → Fq t ht) *
      dS t ht j d L r (epsR T r (oq V n r z))) :
    ∑ z, ∑ w, F z w ≤ Fintype.card (V.Questions n) *
      (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L r (9 * (1 - T.value))) := by
  calc ∑ z, ∑ w, F z w
      ≤ ∑ z, (Fintype.card (Fin (D j) → Fq t ht) : ℝ) *
          dS t ht j d L r (epsR T r (oq V n r z)) := Finset.sum_le_sum fun z _ => hF z
    _ = (Fintype.card (Fin (D j) → Fq t ht) : ℝ) *
          ∑ z, dS t ht j d L r (epsR T r (oq V n r z)) := by rw [Finset.mul_sum]
    _ ≤ (Fintype.card (Fin (D j) → Fq t ht) : ℝ) *
          (Fintype.card (V.Questions n) * dS t ht j d L r (9 * (1 - T.value))) :=
        mul_le_mul_of_nonneg_left (sum_deltaSimR_le T hP r) (by positivity)
    _ = _ := by ring

include hP in
/-- **Alice's point against Bob's polynomials**, from the extraction. -/
theorem sum_dis_MA_GB_le (r : Role) :
    ∑ z, ∑ w, M.dis ((T.PA (arQr sel _ r (oq V n r z) (ldq sel .point w))).map
        (pvR t ht j d L r)) ((GB T hL hd r (oq V n r z)).map (evalR ((regs j).ptOf w)))
      ≤ Fintype.card (V.Questions n) *
        (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L r (9 * (1 - T.value))) := by
  refine sum_le_of_dS T hP r _ fun z => ?_
  have h2 := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ (extR_spec T hL hd r (oq V n r z)).1
  refine LIDT.CL.Regs.sum_ptOf_le (regs j) (fun u => M.dis ((T.PA (arQr sel _ r (oq V n r z)
    (.point u))).map (pvR t ht j d L r)) ((GB T hL hd r (oq V n r z)).map (evalR u))) ?_
  simpa only [tuplePOVMA_roleStrat, evalTuplePOVMIn_eq] using h2

include hP in
/-- **Alice's polynomials against Bob's point**, from the extraction. -/
theorem sum_dis_GA_MB_le (r : Role) :
    ∑ z, ∑ w, M.dis ((GA T hL hd r (oq V n r z)).map (evalR ((regs j).ptOf w)))
        ((T.PB (arQr sel _ r (oq V n r z) (ldq sel .point w))).map (pvR t ht j d L r))
      ≤ Fintype.card (V.Questions n) *
        (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L r (9 * (1 - T.value))) := by
  refine sum_le_of_dS T hP r _ fun z => ?_
  have h2 := M.sum_dis_le_of_inconsistency T.ψ_unit _ _ (extR_spec T hL hd r (oq V n r z)).2.1
  refine LIDT.CL.Regs.sum_ptOf_le (regs j) (fun u => M.dis
    ((GA T hL hd r (oq V n r z)).map (evalR u))
    ((T.PB (arQr sel _ r (oq V n r z) (.point u))).map (pvR t ht j d L r))) ?_
  simpa only [tuplePOVMB_roleStrat, evalTuplePOVMIn_eq] using h2

include hP in
/-- **The two polynomial measurements against each other**, from the extraction. -/
theorem sum_dis_GA_GB_le (r : Role) :
    ∑ z, M.dis (GA T hL hd r (oq V n r z)) (GB T hL hd r (oq V n r z))
      ≤ Fintype.card (V.Questions n) * dS t ht j d L r (9 * (1 - T.value)) := by
  refine le_trans (Finset.sum_le_sum fun z _ => ?_) (sum_deltaSimR_le T hP r)
  have h3 := (extR_spec T hL hd r (oq V n r z)).2.2
  rwa [M.inconsistency_uniform_unit T.ψ_unit] at h3

/-! ## The isolated roles against the oracle -/

include hP in
/-- **An isolated role's polynomials against the oracle's in its slots**, evaluated at the point:
through Bob's point at the role, Alice's point at the oracle, and the consistency check. -/
theorem sum_dis_GAr_GBO_le {r : Role} (hr : r ≠ .oracle) :
    ∑ z, ∑ w, M.dis ((GA T hL hd r (oq V n r z)).map (evalR ((regs j).ptOf w)))
        ((GB T hL hd .oracle (oq V n .oracle z)).map
          fun f => evalR ((regs j).ptOf w) (restr L r f))
      ≤ 11 * (Fintype.card (V.Questions n) *
          (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L r (9 * (1 - T.value)))
        + 81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
          (1 - T.value)
        + Fintype.card (V.Questions n) *
          (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L .oracle (9 * (1 - T.value)))) := by
  have hAB := sum_dis_GA_MB_le T hL hd hP r
  have hCB := sum_dis_edge_le T hP ((.oracle, .point), (r, .point))
    (fun _ _ => pvO t ht j d L r) (fun _ _ => pvR t ht j d L r)
    fun _ _ _ _ h => pvO_eq_pvR_of_arDt hr h
  have hCD : ∑ z, ∑ w, M.dis ((T.PA (arQr sel _ .oracle (oq V n .oracle z)
        (ldq sel .point w))).map (pvO t ht j d L r))
        ((GB T hL hd .oracle (oq V n .oracle z)).map
          fun f => evalR ((regs j).ptOf w) (restr L r f))
      ≤ Fintype.card (V.Questions n) *
        (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L .oracle (9 * (1 - T.value))) := by
    refine le_trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_)
      (sum_dis_MA_GB_le T hL hd hP .oracle)
    have e1 : (T.PA (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
        (pvO t ht j d L r) = ((T.PA (arQr sel _ .oracle (oq V n .oracle z)
          (ldq sel .point w))).map (pvR t ht j d L .oracle)).map (selR r) := by
      rw [POVMIn.map_map]; rfl
    have e2 : (GB T hL hd .oracle (oq V n .oracle z)).map
        (fun f => evalR ((regs j).ptOf w) (restr L r f)) =
        ((GB T hL hd .oracle (oq V n .oracle z)).map (evalR ((regs j).ptOf w))).map
          (selR r) := by
      rw [POVMIn.map_map]; rfl
    rw [e1, e2]
    exact M.dis_map_le _ _ _
  have h := M.sum_dis_triangle T.ψ_unit
    (fun x : V.Questions n × (Fin (D j) → Fq t ht) =>
      (GA T hL hd r (oq V n r x.1)).map (evalR ((regs j).ptOf x.2)))
    (fun x => (T.PA (arQr sel _ .oracle (oq V n .oracle x.1)
      (ldq sel .point x.2))).map (pvO t ht j d L r))
    (fun x => (T.PB (arQr sel _ r (oq V n r x.1) (ldq sel .point x.2))).map (pvR t ht j d L r))
    (fun x => (GB T hL hd .oracle (oq V n .oracle x.1)).map
      fun f => evalR ((regs j).ptOf x.2) (restr L r f))
  simp only [Fintype.sum_prod_type] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact add_le_add (add_le_add hAB hCB) hCD

include hP in
/-- **The oracle's polynomials in an isolated role's slots against the role's**, evaluated at the
point: through Bob's point at the oracle, Alice's point at the role, and the consistency check. -/
theorem sum_dis_GAO_GBr_le {r : Role} (hr : r ≠ .oracle) :
    ∑ z, ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
          fun f => evalR ((regs j).ptOf w) (restr L r f))
        ((GB T hL hd r (oq V n r z)).map (evalR ((regs j).ptOf w)))
      ≤ 11 * (Fintype.card (V.Questions n) *
          (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L .oracle (9 * (1 - T.value)))
        + 81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
          (1 - T.value)
        + Fintype.card (V.Questions n) *
          (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L r (9 * (1 - T.value)))) := by
  have hAB : ∑ z, ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
        fun f => evalR ((regs j).ptOf w) (restr L r f))
        ((T.PB (arQr sel _ .oracle (oq V n .oracle z)
          (ldq sel .point w))).map (pvO t ht j d L r))
      ≤ Fintype.card (V.Questions n) *
        (Fintype.card (Fin (D j) → Fq t ht) * dS t ht j d L .oracle (9 * (1 - T.value))) := by
    refine le_trans (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_)
      (sum_dis_GA_MB_le T hL hd hP .oracle)
    have e1 : (T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
        (pvO t ht j d L r) = ((T.PB (arQr sel _ .oracle (oq V n .oracle z)
          (ldq sel .point w))).map (pvR t ht j d L .oracle)).map (selR r) := by
      rw [POVMIn.map_map]; rfl
    have e2 : (GA T hL hd .oracle (oq V n .oracle z)).map
        (fun f => evalR ((regs j).ptOf w) (restr L r f)) =
        ((GA T hL hd .oracle (oq V n .oracle z)).map (evalR ((regs j).ptOf w))).map
          (selR r) := by
      rw [POVMIn.map_map]; rfl
    rw [e1, e2]
    exact M.dis_map_le _ _ _
  have hCB := sum_dis_edge_le T hP ((r, .point), (.oracle, .point))
    (fun _ _ => pvR t ht j d L r) (fun _ _ => pvO t ht j d L r)
    fun _ _ _ _ h => pvR_eq_pvO_of_arDt hr h
  have hCD := sum_dis_MA_GB_le T hL hd hP r
  have h := M.sum_dis_triangle T.ψ_unit
    (fun x : V.Questions n × (Fin (D j) → Fq t ht) =>
      (GA T hL hd .oracle (oq V n .oracle x.1)).map
        fun f => evalR ((regs j).ptOf x.2) (restr L r f))
    (fun x => (T.PA (arQr sel _ r (oq V n r x.1) (ldq sel .point x.2))).map (pvR t ht j d L r))
    (fun x => (T.PB (arQr sel _ .oracle (oq V n .oracle x.1)
      (ldq sel .point x.2))).map (pvO t ht j d L r))
    (fun x => (GB T hL hd r (oq V n r x.1)).map (evalR ((regs j).ptOf x.2)))
  simp only [Fintype.sum_prod_type] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact add_le_add (add_le_add hAB hCB) hCD

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.AnswerReduction.StageCorrect -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The stage programs are correct

Piece AR-3d of `planning/answer-reduction.md`: `copyAnswer` (`MIPRE/Background/AnswerReduction/
StageProg`) computes the Shoup bits of a copy's marginals (`copyAnswer_marginal`), stage maps
(`copyAnswer_linear`) and factor spaces (`copyAnswer_factor`), for a copy whose seed selector is
the high bits of the seed (`hχ`).
-/

noncomputable section

namespace MIPRE.AnswerReduction.StageProg

open Cost Pcp SAT Introspection.SeededLineProgram Introspection.LineProgram
  Introspection.SeedProgram MIPRE.LIDT MIPRE.LIDT.CL MIPRE.CL

/-- The number of a test type. -/
def tyNat : LIDT.CL.Ty → ℕ
  | .point => 0
  | .aline => 1
  | .dline => 2

/-! ## The list lemmas for `k`-bit blocks -/

section Lists

variable {α : Type*}

theorem ofFn_run (g : Bool → α) {N sz : ℕ} (o : ℕ) (h : o + sz ≤ N) (l : List α)
    (hl : l.length = N) :
    List.ofFn (fun r : Fin N => g (decide (o ≤ (r : ℕ) ∧ (r : ℕ) < o + sz))) =
      placeL (g false) o (List.replicate sz (g true)) l := by
  subst hl
  apply List.ext_getElem
  · rw [length_placeL _ _ _ _ (by simp; omega)]
    simp
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    simp only [placeL, List.getElem_append, List.length_append, List.length_map, List.length_take,
      List.length_replicate, List.getElem_map, List.getElem_replicate]
    simp only [List.length_ofFn] at h1
    have ho : min o l.length = o := min_eq_left (by omega)
    simp only [ho]
    by_cases ha : o ≤ i ∧ i < o + sz
    · rw [decide_eq_true ha, dif_pos (by omega), dif_neg (by omega)]
    · rw [decide_eq_false ha]
      by_cases hb : i < o + sz
      · rw [dif_pos hb, dif_pos (by omega)]
      · rw [dif_neg hb]

theorem ofFn_run_not (g : Bool → α) {N sz : ℕ} (o : ℕ) (h : o + sz ≤ N) (l : List α)
    (hl : l.length = N) :
    List.ofFn (fun r : Fin N => g (decide (¬ (o ≤ (r : ℕ) ∧ (r : ℕ) < o + sz)))) =
      placeL (g true) o (List.replicate sz (g false)) l := by
  have := ofFn_run (fun b => g (!b)) o h l hl
  simp only [Bool.not_true, Bool.not_false] at this
  rw [← this]
  simp only [decide_not]

theorem ofFn_eq_seed (g : Bool → α) (c : Fin 6) (l : List α) (hl : l.length = 6) :
    List.ofFn (fun c' : Fin 6 => g (decide (c' = c))) = placeL (g false) c [g true] l := by
  have := ofFn_run g (N := 6) (sz := 1) c (by omega) l hl
  rw [show [g true] = List.replicate 1 (g true) from rfl]
  convert this using 2
  funext c'
  congr 1
  simp only [Fin.ext_iff]
  exact decide_eq_decide.mpr ⟨fun h' => by omega, fun h' => by omega⟩

theorem ofFn_ne_seed (g : Bool → α) (c : Fin 6) (l : List α) (hl : l.length = 6) :
    List.ofFn (fun c' : Fin 6 => g (decide (c' ≠ c))) = placeL (g true) c [g false] l := by
  have := ofFn_eq_seed (fun b => g (!b)) c l hl
  simp only [Bool.not_true, Bool.not_false] at this
  rw [← this]
  simp only [ne_eq, decide_not]

theorem ofFn_const (a : α) {N : ℕ} (l : List α) (hl : l.length = N) :
    List.ofFn (fun _ : Fin N => a) = l.map (fun _ => a) := by
  subst hl
  apply List.ext_getElem <;> simp

end Lists

variable {k : ℕ} (hk : 1 ≤ k)

local notation "E" => shoupBinField k hk

/-! ## Vectors of `F_q` and their blocks -/

theorem vecBits_eq_ofFn {N : ℕ} (v : Fin N → (E).carrier) :
    (E).vecBits v = List.ofFn fun r => (E).toBits (v r) := by
  simp [BinField.vecBits, List.map_ofFn]
  rfl

theorem zb_eq : zb (unary k) = (E).toBits 0 := shoupZeroProg_correct k hk

theorem blk_eq (b : Bool) : blk (unary k) b = List.replicate k b := by
  simp [blk, unary]

theorem vecBits_placeV {N sz : ℕ} (o : ℕ) (h : o + sz ≤ N) (w : Fin sz → (E).carrier)
    (l : List BitStr) (hl : l.length = N) :
    (E).vecBits (placeV o w : Fin N → (E).carrier) = placeL (zb (unary k)) o ((E).vecBits w) l := by
  rw [vecBits_eq_ofFn, vecBits_eq_ofFn, zb_eq hk]
  exact ofFn_placeV (E).toBits o h w l hl

theorem vecBits_sliceV {N : ℕ} (o sz : ℕ) (h : o + sz ≤ N) (v : Fin N → (E).carrier) :
    (E).vecBits (sliceV o sz h v) = sliceL o sz ((E).vecBits v) := by
  rw [vecBits_eq_ofFn, vecBits_eq_ofFn]
  exact ofFn_sliceV (E).toBits o sz h v

theorem vecBits_single (c : Fin 6) (a : (E).carrier) (l : List BitStr) (hl : l.length = 6) :
    (E).vecBits (Pi.single c a : Fin 6 → (E).carrier) =
      placeL (zb (unary k)) c [(E).toBits a] l := by
  rw [vecBits_eq_ofFn, zb_eq hk]
  exact ofFn_single (E).toBits c a l hl

theorem vecBits_zero {N : ℕ} (l : List BitStr) (hl : l.length = N) :
    (E).vecBits (0 : Fin N → (E).carrier) = zeroed (unary k) l := by
  rw [vecBits_eq_ofFn, zeroed, zb_eq hk]
  simp only [Pi.zero_apply]
  exact ofFn_const _ l hl

theorem placeV_zero {F : Type*} [Zero F] {N sz : ℕ} (o : ℕ) :
    (placeV o (0 : Fin sz → F) : Fin N → F) = 0 := by
  funext r; simp [placeV]

/-! ## The seed and the field arithmetic -/

variable (o sz jw : ℕ) (c : Fin 6)

theorem seedOf_vecBits (s6 : Fin 6 → (E).carrier) :
    seedOf (unary o, unary sz, unary jw, unary c) ((E).vecBits s6) = (E).toBits (s6 c) := by
  rw [seedOf, length_unary, vecBits_eq_ofFn, List.drop_eq_getElem_cons (by simp),
    List.headD_cons, List.getElem_ofFn]

variable [NeZero sz] {hsz : sz ∣ Fintype.card (shoupBinField k hk).carrier}
  (S : Sel (shoupBinField k hk).carrier sz hsz) (hjw : jw ≤ k)
  (hχ : ∀ a, (S.χ a : ℕ) = (selector (shoupBinField k hk) jw hjw a : ℕ))

include hjw hχ in
theorem selDirL_vecBits (s : (E).carrier) (w : Fin sz → (E).carrier) :
    selDirL (unary k) (unary o, unary sz, unary jw, unary c) ((E).toBits s) ((E).vecBits w) =
      (E).vecBits (zeroBelow (S.χ s) w) := by
  change maskBeforeProg (unary k, selectorProg (unary k, unary jw, (E).toBits s),
    (E).vecBits w) = _
  rw [selectorProg_correct _ jw hjw, ← hχ, maskBeforeProg_correct k hk]
  rfl

include hjw hχ in
theorem ptMapL_vecBits (τ : LIDT.CL.Ty) (s : (E).carrier) (dir w : Fin sz → (E).carrier) :
    ptMapL (unary k) (unary o, unary sz, unary jw, unary c) (tyNat τ) ((E).toBits s)
      ((E).vecBits dir) ((E).vecBits w) = (E).vecBits (Regs.ptMap S τ s dir w) := by
  cases τ with
  | point => rfl
  | aline =>
    simp only [ptMapL, tyNat, if_true]
    change zeroCoordinateProg (unary k, selectorProg (unary k, unary jw, (E).toBits s),
      (E).vecBits w) = _
    rw [selectorProg_correct _ jw hjw, ← hχ, zeroCoordinateProg_correct k hk]
    congr 1
    funext i
    simp only [Regs.ptMap, LIDT.Adapter.rep_single, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    split_ifs with hi
    · subst hi; simp
    · simp
  | dline =>
    simp only [ptMapL, tyNat, show (2 : ℕ) ≠ 1 by decide, if_false, if_true]
    rw [lineRepresentativeProg_correct k hk, QLD.PauliCL.representative_eq_canonLin]
    rfl

/-! ## The blocks of a vector of `V^pcp` -/

section Blocks

variable (P : PcpParams)

theorem flatBits_eq_bitsOf (v : Coord P → (E).carrier) :
    flatBits P hk v = bitsOf ((E).vecBits (ptOf6 P v), (E).vecBits (dirOf6 P v),
      (E).vecBits (seedsOf P v)) := by
  rw [flatBits, vecBits_coordIndex]
  rfl

theorem blocksOf_flatBits (v : Coord P → (E).carrier) :
    blocksOf (unary k) (unary P.m') (flatBits P hk v) =
      ((E).vecBits (ptOf6 P v), (E).vecBits (dirOf6 P v), (E).vecBits (seedsOf P v)) := by
  have hL : ((E).vecBits (ptOf6 P v) ++ (E).vecBits (dirOf6 P v) ++
      (E).vecBits (seedsOf P v)).length = P.m' + (P.m' + 6) := by
    simp only [List.length_append, BinField.length_vecBits]; ring
  have hw : ∀ b ∈ (E).vecBits (ptOf6 P v) ++ (E).vecBits (dirOf6 P v) ++
      (E).vecBits (seedsOf P v), b.length = k := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb <;> exact (E).width_vecBits _ hb
  have hs := Introspection.BinaryBlock.splitBlocks_flatten k _ hw
  rw [hL] at hs
  simp only [blocksOf, length_unary, flatBits_eq_bitsOf, bitsOf]
  rw [hs, List.append_assoc]
  simp only [List.take_left' (BinField.length_vecBits _ _), List.drop_left'
    (BinField.length_vecBits _ _)]

/-- The indicator bits of a set of coordinates of `V^pcp`, `k` per coordinate, in the
numbering. -/
def flatInd (k : ℕ) (F : Finset (Coord P)) : BitStr :=
  (List.ofFn fun r => List.replicate k (decide ((coordIndex P).symm r ∈ F))).flatten

omit hk in
theorem flatInd_eq_bitsOf (k : ℕ) (F : Finset (Coord P)) :
    flatInd P k F = bitsOf (List.ofFn (fun r => List.replicate k (decide (pt6 P r ∈ F))),
      List.ofFn (fun r => List.replicate k (decide (dir6 P r ∈ F))),
      List.ofFn (fun c => List.replicate k (decide (Coord.coord c ∈ F)))) := by
  rw [flatInd, ofFn_coordIndex P (fun c => List.replicate k (decide (c ∈ F)))]
  rfl

end Blocks

/-! ## The queries of a copy -/

section Copy

variable (P : PcpParams) (h : o + sz ≤ P.m')

local notation "D" => ((unary o, unary sz, unary jw, unary c) : Desc)

theorem dirPart_ptMap (τ : LIDT.CL.Ty) (s : (E).carrier) (w : Fin sz → (E).carrier) :
    Regs.ptMap S τ s (zeroBelow (S.χ s) w) = Regs.ptMap S τ s (dirPart sz S τ s w) := by
  cases τ <;> rfl

theorem zeroed_vecBits {N : ℕ} (v : Fin N → (E).carrier) :
    zeroed (unary k) ((E).vecBits v) = (E).vecBits (0 : Fin N → (E).carrier) :=
  (vecBits_zero hk _ (BinField.length_vecBits _ _)).symm

theorem seedOut_vecBits (τ : LIDT.CL.Ty) (s : (E).carrier) (s6 : Fin 6 → (E).carrier) :
    seedOut (unary k) D (tyNat τ) ((E).toBits s) ((E).vecBits s6) =
      (E).vecBits (seedPart c τ s) := by
  unfold seedOut seedPart
  cases τ
  · simp only [tyNat, if_true]
    exact zeroed_vecBits hk _
  · simp only [tyNat, show (1 : ℕ) ≠ 0 by decide, if_false, reduceCtorEq, length_unary]
    exact (vecBits_single hk c _ _ (BinField.length_vecBits _ _)).symm
  · simp only [tyNat, show (2 : ℕ) ≠ 0 by decide, if_false, reduceCtorEq, length_unary]
    exact (vecBits_single hk c _ _ (BinField.length_vecBits _ _)).symm

include hjw hχ in
theorem dirOut_vecBits (τ : LIDT.CL.Ty) (s : (E).carrier) (d6 : Fin P.m' → (E).carrier) :
    dirOut (unary k) D (tyNat τ) ((E).toBits s) ((E).vecBits d6) =
      (E).vecBits (placeV o (dirPart sz S τ s (sliceV o sz h d6)) : Fin P.m' → (E).carrier) := by
  unfold dirOut dirPart
  cases τ
  · simp only [tyNat, show (0 : ℕ) ≠ 2 by decide, if_false, reduceCtorEq, placeV_zero]
    exact zeroed_vecBits hk _
  · simp only [tyNat, show (1 : ℕ) ≠ 2 by decide, if_false, reduceCtorEq, placeV_zero]
    exact zeroed_vecBits hk _
  · simp only [tyNat, if_true, length_unary]
    rw [← vecBits_sliceV hk o sz h, selDirL_vecBits hk o sz jw c S hjw hχ,
      vecBits_placeV hk o h _ _ (BinField.length_vecBits _ _)]

include hjw hχ in
theorem ptOut_vecBits (τ : LIDT.CL.Ty) (s : (E).carrier) (dir : Fin sz → (E).carrier)
    (p6 : Fin P.m' → (E).carrier) :
    ptOut (unary k) D (tyNat τ) ((E).toBits s) ((E).vecBits dir) ((E).vecBits p6) =
      (E).vecBits (placeV o (Regs.ptMap S τ s dir (sliceV o sz h p6)) :
        Fin P.m' → (E).carrier) := by
  simp only [ptOut, length_unary]
  rw [← vecBits_sliceV hk o sz h, ptMapL_vecBits hk o sz jw c S hjw hχ,
    vecBits_placeV hk o h _ _ (BinField.length_vecBits _ _)]

include hjw hχ in
/-- **The marginals of a copy**, in bits. -/
theorem copyAnswer_marginal (τ : LIDT.CL.Ty) {j : ℕ} (hj : 1 ≤ j) (v : Coord P → (E).carrier)
    (y : BitStr) :
    copyAnswer (unary k) D (tyNat τ) (unary P.m') 1 j (flatBits P hk v) y =
      flatBits P hk ((((regsAt P o sz c h).pres S τ).truncate j).eval v) := by
  rw [flatBits_eq_bitsOf hk P (((_ : MIPRE.CL.CLFun _ _ 3).truncate j).eval v)]
  have hc := comps_marginal P o sz c h S τ hj v
  simp only [comps, Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rw [h1, h2, h3]
  simp only [copyAnswer, if_true, blocksOf_flatBits, margL, seedOf_vecBits]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    split_ifs with h3j
    · simp only [length_unary]
      rw [← vecBits_sliceV hk _ _ h, selDirL_vecBits hk o sz jw c S hjw hχ,
        ptOut_vecBits hk o sz jw c S hjw hχ P h, dirPart_ptMap]
    · exact zeroed_vecBits hk _
  · simp only
    split_ifs with h2j
    · exact dirOut_vecBits hk o sz jw c S hjw hχ P h τ _ _
    · exact zeroed_vecBits hk _
  · exact seedOut_vecBits hk o sz jw c τ _ _

include hjw hχ in
/-- **The stage maps of a copy**, in bits. -/
theorem copyAnswer_linear (τ : LIDT.CL.Ty) {j : ℕ} (hj : 1 ≤ j) (u y : Coord P → (E).carrier) :
    copyAnswer (unary k) D (tyNat τ) (unary P.m') 2 j (flatBits P hk u) (flatBits P hk y) =
      flatBits P hk (((regsAt P o sz c h).pres S τ).mapOfPrefix (j - 1) u y) := by
  rw [flatBits_eq_bitsOf hk P (((_ : MIPRE.CL.CLFun _ _ 3).mapOfPrefix (j - 1) u) y)]
  simp only [copyAnswer, show (2 : ℕ) ≠ 1 by decide, if_false, if_true, blocksOf_flatBits, linL]
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | h4
  · have hc := comps_map_zero P o sz c h S τ u y
    simp only [comps, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [Nat.sub_self, h1, h2, h3, if_true, seedOf_vecBits, zeroed_vecBits hk,
      seedOut_vecBits hk o sz jw c]
  · have hc := comps_map_one P o sz c h S τ u y
    simp only [comps, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [show 2 - 1 = 1 from rfl, h1, h2, h3, show (2 : ℕ) ≠ 1 by decide, if_false,
      if_true, seedOf_vecBits, zeroed_vecBits hk, dirOut_vecBits hk o sz jw c S hjw hχ P h]
  · have hc := comps_map_two P o sz c h S τ u y
    simp only [comps, Prod.mk.injEq] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [show 3 - 1 = 2 from rfl, h1, h2, h3, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, if_false, if_true, seedOf_vecBits, zeroed_vecBits hk]
    simp only [length_unary]
    rw [← vecBits_sliceV hk o sz h, ptOut_vecBits hk o sz jw c S hjw hχ P h]
  · rw [Regs.mapOfPrefix_three_le _ _ _ (by omega)]
    simp only [show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega, if_false,
      zeroed_vecBits hk, LinearMap.zero_apply, ptOf6_zero, dirOf6_zero, seedsOf_zero]

include hjw hχ in
/-- **The factor spaces of a copy**, in indicator bits. -/
theorem copyAnswer_factor (τ : LIDT.CL.Ty) {j : ℕ} (hj : 1 ≤ j) (u : Coord P → (E).carrier)
    (y : BitStr) :
    copyAnswer (unary k) D (tyNat τ) (unary P.m') 3 j (flatBits P hk u) y =
      flatInd P k (((regsAt P o sz c h).pres S τ).factorOfPrefix (j - 1) u) := by
  rw [flatInd_eq_bitsOf]
  simp only [copyAnswer, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, if_false,
    if_true, blocksOf_flatBits, facL, blk_eq, length_unary]
  have hp := BinField.length_vecBits (shoupBinField k hk) (ptOf6 P u)
  have hd := BinField.length_vecBits (shoupBinField k hk) (dirOf6 P u)
  have hs := BinField.length_vecBits (shoupBinField k hk) (seedsOf P u)
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j by omega) with rfl | rfl | rfl | h4
  · simp only [Nat.sub_self, Regs.factorOfPrefix_zero, if_true, mem_coordSet_pt6,
      mem_coordSet_dir6, mem_coordSet_coord, decide_false]
    rw [ofFn_eq_seed (fun b => List.replicate k b) c _ hs]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]
  · simp only [show 2 - 1 = 1 from rfl, Regs.factorOfPrefix_one, show (2 : ℕ) ≠ 1 by decide,
      if_false, if_true, mem_dirSet_pt6, mem_dirSet_dir6, mem_dirSet_coord, decide_false]
    rw [ofFn_run (fun b => List.replicate k b) o h _ hd]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]
  · simp only [show 3 - 1 = 2 from rfl, Regs.factorOfPrefix_two, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, if_false, if_true, mem_finalSet_pt6, mem_finalSet_dir6,
      mem_finalSet_coord, decide_true]
    rw [ofFn_run_not (fun b => List.replicate k b) o h _ hd,
      ofFn_ne_seed (fun b => List.replicate k b) c _ hs]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]
  · rw [Regs.factorOfPrefix_three_le _ _ _ (by omega)]
    simp only [show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega, if_false,
      Finset.notMem_empty, decide_false]
    simp only [List.map_const', BinField.length_vecBits, List.ofFn_const]

end Copy

end MIPRE.AnswerReduction.StageProg

end

end

/- MIPRE.Background.Tailored.AnswerReduction.SoundPoly -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Soundness of the answer-reduced game: the polynomials of the roles agree

From evaluations to polynomials, by Schwartz–Zippel (II:10708): an isolated role's polynomial
measurement and the oracle's, read in the role's slots, disagree at most as often as their
evaluations at a uniform point do, plus `M d / q` (`BipartiteModel.dis_le_sum_dis_map_add`, with
`sum_uniform_evalR_eq_le`), since two distinct tuples of polynomials of individual degree `d` in
`M` variables agree at a uniform point with probability at most `M d / q`. With the triangles of
`SoundRelations`, the two disagreements average to at most `errP` over the seeds
(`sum_dis_GAr_GBO_poly_le`, `sum_dis_GAO_GBr_poly_le`).

No lifting is needed: unlike the MIP* answer reduction, every polynomial of the game lives on the
same `M = 2^j` variables, the isolated role's codewords being the oracle's in the role's slots.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset MIPRE.CL MIPRE.SAT MIPRE.LIDT

/-- **Schwartz–Zippel for tuples**: two distinct tuples of polynomials of individual degree `d` in
`n` variables agree at a uniform point with probability at most `n d / q`. -/
theorem sum_uniform_tuple_eq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d k : ℕ}
    {g g' : Fin k → LowIndDegPoly (F := F) (m := n) (d := d)} (h : g ≠ g') :
    ∑ u : Point F n, uniform (Point F n) u *
        (if (fun c => (g c).eval u) = (fun c => (g' c).eval u) then 1 else 0)
      ≤ (n : ℝ) * d / Fintype.card F := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp h
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) (sum_uniform_eval_eq_le hc)
  refine mul_le_mul_of_nonneg_left ?_ (by simp [uniform])
  by_cases h1 : (fun c => (g c).eval u) = (fun c => (g' c).eval u)
  · rw [if_pos h1, if_pos (congrFun h1 c)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

section Points

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ}

/-- **Schwartz–Zippel on the registers**: at the point the registers of a uniform vector carry,
two distinct tuples of polynomials agree with probability at most `M d / q`. -/
theorem sum_uniform_evalR_eq_le {k : ℕ}
    {g g' : Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)} (h : g ≠ g') :
    ∑ w : Fin (D j) → Fq t ht, uniform (Fin (D j) → Fq t ht) w *
        (if evalR ((regs j).ptOf w) g = evalR ((regs j).ptOf w) g' then 1 else 0)
      ≤ ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht) := by
  have hc := LIDT.CL.Regs.card_mul_card_points (regs j) (F := Fq t ht)
  have hs := LIDT.CL.Regs.sum_ptOf (regs j)
    (fun u => (if evalR u g = evalR u g' then (1 : ℝ) else 0))
  have key := sum_uniform_tuple_eq_le h
  simp only [uniform, ← Finset.mul_sum] at key ⊢
  rw [hs, nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) key
  have hP : (0 : ℝ) < Fintype.card (Fin (2 ^ j) → Fq t ht) := by positivity
  have hW : ((Fintype.card (Fin (D j) → Fq t ht) : ℕ) : ℝ) =
      ((Fintype.card (Fq t ht) ^ (Fintype.card (Fin (D j)) - 2 ^ j) : ℕ) : ℝ) *
        Fintype.card (Fin (2 ^ j) → Fq t ht) := by
    rw [← Nat.cast_mul, hc]
  rw [hW]
  have hq : (0 : ℝ) < ((Fintype.card (Fq t ht) ^ (Fintype.card (Fin (D j)) - 2 ^ j) : ℕ) : ℝ) :=
    by positivity
  field_simp
  rfl

end Points

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

/-- **From evaluations to polynomials**: two measurements of tuples of polynomials disagree at most
as often as their evaluations at the point of a uniform vector, plus `M d / q`. -/
theorem dis_le_avg_evalR_add {t : ℕ} {ht : 1 ≤ t} {j d k : ℕ} (hψ : ‖M.ψ‖ = 1)
    (P' : POVMIn (Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)) 𝒜)
    (Q' : POVMIn (Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)) ℬ) :
    M.dis P' Q' ≤ (∑ w : Fin (D j) → Fq t ht, M.dis (P'.map (evalR ((regs j).ptOf w)))
        (Q'.map (evalR ((regs j).ptOf w)))) / Fintype.card (Fin (D j) → Fq t ht)
      + ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht) := by
  have h := M.dis_le_sum_dis_map_add hψ P' Q' (ν := uniform (Fin (D j) → Fq t ht))
    (fun _ => by simp [uniform]) (by simp [uniform, Finset.card_univ])
    (fun w g => evalR ((regs j).ptOf w) g) (by positivity)
    fun g g' hg => sum_uniform_evalR_eq_le hg
  refine h.trans (le_of_eq ?_)
  simp only [uniform, ← Finset.mul_sum]
  rw [inv_mul_eq_div]

variable (t : ℕ) (ht : 1 ≤ t) (j d : ℕ) (L : PcpDims) in
/-- **The error of the agreement of a role's polynomials with the oracle's**, at typed failure
`θ`: the triangle's, then Schwartz–Zippel's. -/
def errP (r : Role) (θ : ℝ) : ℝ :=
  11 * (dS t ht j d L r (9 * θ) + 81 * θ + dS t ht j d L .oracle (9 * θ))
    + ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht)

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}
  (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d) (hP : ArSampler hM sel V n P)

/-- Averaging the per-seed bound of `dis_le_avg_evalR_add` over the seeds. -/
theorem sum_dis_le_of_evalR {k : ℕ} (hψ : ‖M.ψ‖ = 1)
    (PA' : V.Questions n → POVMIn (Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)) 𝒜)
    (QB' : V.Questions n → POVMIn (Fin k → LowIndDegPoly (F := Fq t ht) (m := 2 ^ j) (d := d)) ℬ)
    {E : ℝ} (hE : ∑ z, ∑ w : Fin (D j) → Fq t ht, M.dis ((PA' z).map (evalR ((regs j).ptOf w)))
        ((QB' z).map (evalR ((regs j).ptOf w)))
      ≤ Fintype.card (V.Questions n) * (Fintype.card (Fin (D j) → Fq t ht) * E)) :
    ∑ z, M.dis (PA' z) (QB' z) ≤ Fintype.card (V.Questions n) *
      (E + ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht)) := by
  have hW : (0 : ℝ) < Fintype.card (Fin (D j) → Fq t ht) := by positivity
  calc ∑ z, M.dis (PA' z) (QB' z)
      ≤ ∑ z, ((∑ w : Fin (D j) → Fq t ht, M.dis ((PA' z).map (evalR ((regs j).ptOf w)))
          ((QB' z).map (evalR ((regs j).ptOf w)))) / Fintype.card (Fin (D j) → Fq t ht)
          + ((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht)) :=
        Finset.sum_le_sum fun z _ => dis_le_avg_evalR_add hψ _ _
    _ = (∑ z, ∑ w : Fin (D j) → Fq t ht, M.dis ((PA' z).map (evalR ((regs j).ptOf w)))
          ((QB' z).map (evalR ((regs j).ptOf w)))) / Fintype.card (Fin (D j) → Fq t ht)
          + Fintype.card (V.Questions n) * (((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht)) := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ Fintype.card (V.Questions n) * (Fintype.card (Fin (D j) → Fq t ht) * E)
          / Fintype.card (Fin (D j) → Fq t ht)
          + Fintype.card (V.Questions n) * (((2 ^ j : ℕ) : ℝ) * d / Fintype.card (Fq t ht)) := by
        gcongr
    _ = _ := by
        field_simp

include hP in
/-- **An isolated role's polynomials agree with the oracle's in its slots**, on average over the
seeds, up to `errP`. -/
theorem sum_dis_GAr_GBO_poly_le {r : Role} (hr : r ≠ .oracle) :
    ∑ z, M.dis (GA T hL hd r (oq V n r z))
        ((GB T hL hd .oracle (oq V n .oracle z)).map (restr L r))
      ≤ Fintype.card (V.Questions n) * errP t ht j d L r (1 - T.value) := by
  have h := sum_dis_GAr_GBO_le T hL hd hP hr
  have e : ∀ z w, ((GB T hL hd .oracle (oq V n .oracle z)).map (restr L r)).map
      (evalR ((regs j).ptOf w)) = (GB T hL hd .oracle (oq V n .oracle z)).map
        fun f => evalR ((regs j).ptOf w) (restr L r f) := fun z w => by
    rw [POVMIn.map_map]
  have h' := sum_dis_le_of_evalR T.ψ_unit (fun z => GA T hL hd r (oq V n r z))
    (fun z => (GB T hL hd .oracle (oq V n .oracle z)).map (restr L r))
    (E := 11 * (dS t ht j d L r (9 * (1 - T.value)) + 81 * (1 - T.value) +
      dS t ht j d L .oracle (9 * (1 - T.value)))) (by
      simp only [e]
      refine h.trans (le_of_eq ?_)
      ring)
  refine h'.trans (le_of_eq ?_)
  rw [errP]

include hP in
/-- **The oracle's polynomials in an isolated role's slots agree with the role's**, on average
over the seeds, up to `errP`. -/
theorem sum_dis_GAO_GBr_poly_le {r : Role} (hr : r ≠ .oracle) :
    ∑ z, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map (restr L r))
        (GB T hL hd r (oq V n r z))
      ≤ Fintype.card (V.Questions n) * errP t ht j d L r (1 - T.value) := by
  have h := sum_dis_GAO_GBr_le T hL hd hP hr
  have e : ∀ z w, ((GA T hL hd .oracle (oq V n .oracle z)).map (restr L r)).map
      (evalR ((regs j).ptOf w)) = (GA T hL hd .oracle (oq V n .oracle z)).map
        fun f => evalR ((regs j).ptOf w) (restr L r f) := fun z w => by
    rw [POVMIn.map_map]
  have h' := sum_dis_le_of_evalR T.ψ_unit
    (fun z => (GA T hL hd .oracle (oq V n .oracle z)).map (restr L r))
    (fun z => GB T hL hd r (oq V n r z))
    (E := 11 * (dS t ht j d L r (9 * (1 - T.value)) + 81 * (1 - T.value) +
      dS t ht j d L .oracle (9 * (1 - T.value)))) (by
      simp only [e]
      refine h.trans (le_of_eq ?_)
      ring)
  refine h'.trans (le_of_eq ?_)
  rw [errP]

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.SoundIndiff -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of the answer-reduced game: indifference

The paper's second perturbation (II:10644): the oracle's polynomials are, with high probability,
*block-local* — each codeword's polynomial involves only the variables of its slot's block
(`Good`), which is what reading them as a PCP (`Pcp.ofPolys`) needs.

The paper derives it from the indifference check (II:10465, check 3) through the low-degree test's
conclusions at *lines*. The seeded test's soundness in the model gives conclusions at points only
(`LIDT.Simul.SoundIn`), and the argument here uses points only, with two points of one
axis-parallel line:

* the question of type `ALine` the registers of a vector `w` carry is the same at every point of
  its line: moving the vector's point along its own direction (`shiftW`) keeps it
  (`ldq_aline_shiftW`);
* at the type pair `(O, ALine), (O, Point)`, the low-degree check and the indifference check make
  the point values, in the codewords whose blocks miss the line's direction, the constant
  coefficients of the line answer's polynomials (`kv_eq_pv_of_arDt`);
* so, through the line answer, Bob's point values at two points `u, u + s eᵢ` of one line agree
  with Alice's polynomials evaluated at `u` (a disagreement triangle), and Alice's polynomials
  evaluated at `u` and at `u + s eᵢ` agree in those codewords (`sum_ite_ne_le_dis_add`);
* a polynomial with a monomial in a variable outside its block changes value along most steps in
  that direction (`MIPRE.LIDT.card_shift_ne_ge`), on a `1/M` fraction of the lines: so the
  weight of the outcomes that are not block-local is at most `2M` times the errors
  (`sum_badGood_le`).

`sum_ite_read_le` and its mirror move an event between the two players' measurements, at the cost
of their disagreement.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Finset MIPRE.CL MIPRE.SAT MIPRE.LIDT

/-! ## Moving events between the players -/

section Generic

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] (M : BipartiteModel 𝒞 𝒜 ℬ)
  {Λ Λ' R : Type*} [Fintype Λ] [Fintype Λ'] [Fintype R] [DecidableEq R]

/-- **Two readings of the first player's outcome against one of the second's**: the weight of the
outcomes the two readings tell apart is at most the sum of the two disagreements. -/
theorem sum_ite_ne_le_dis_add (hψ : ‖M.ψ‖ = 1) (P : POVMIn Λ 𝒜) (Q : POVMIn Λ' ℬ)
    (f₁ f₂ : Λ → R) (g : Λ' → R) :
    ∑ a, (if f₁ a = f₂ a then 0 else M.bornProb (P.op a) 1)
      ≤ M.dis (P.map f₁) (Q.map g) + M.dis (P.map f₂) (Q.map g) := by
  rw [M.dis_map_eq_sum hψ, M.dis_map_eq_sum hψ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  have hβ : ∀ b, 0 ≤ M.bornProb (P.op a) (Q.op b) := fun b =>
    M.bornProb_nonneg (P.op_nonneg a) (Q.op_nonneg b)
  by_cases h : f₁ a = f₂ a
  · rw [if_pos h]
    exact Finset.sum_nonneg fun b _ =>
      add_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hβ b))
        (mul_nonneg (by split_ifs <;> norm_num) (hβ b))
  · rw [if_neg h, M.bornProb_one_right _ Q]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases h₁ : f₁ a = g b
    · have h₂ : ¬f₂ a = g b := fun h₂ => h (h₁.trans h₂.symm)
      rw [if_pos h₁, if_neg h₂]
      linarith [hβ b]
    · rw [if_neg h₁]
      have := mul_nonneg (show (0 : ℝ) ≤ if f₂ a = g b then 0 else 1 by split_ifs <;> norm_num)
        (hβ b)
      linarith

/-- **An event of the first player's reading**, bounded by the disagreement and the same event of
the second player's reading. -/
theorem sum_ite_read_le (hψ : ‖M.ψ‖ = 1) (P : POVMIn Λ 𝒜) (Q : POVMIn Λ' ℬ) (f : Λ → R)
    (g : Λ' → R) (E : R → Prop) [DecidablePred E] :
    ∑ a, (if E (f a) then M.bornProb (P.op a) 1 else 0)
      ≤ M.dis (P.map f) (Q.map g) + ∑ b, (if E (g b) then M.bornProb 1 (Q.op b) else 0) := by
  have hB : ∑ b, (if E (g b) then M.bornProb 1 (Q.op b) else 0)
      = ∑ a, ∑ b, (if E (g b) then 1 else 0) * M.bornProb (P.op a) (Q.op b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [one_mul]; exact M.bornProb_one_left P _
    · simp
  rw [hB, M.dis_map_eq_sum hψ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  have hβ : ∀ b, 0 ≤ M.bornProb (P.op a) (Q.op b) := fun b =>
    M.bornProb_nonneg (P.op_nonneg a) (Q.op_nonneg b)
  by_cases hE : E (f a)
  · rw [if_pos hE, M.bornProb_one_right _ Q]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hfg : f a = g b
    · rw [if_pos hfg, if_pos (hfg ▸ hE)]
      linarith
    · rw [if_neg hfg]
      have := mul_nonneg (show (0 : ℝ) ≤ if E (g b) then 1 else 0 by split_ifs <;> norm_num)
        (hβ b)
      linarith
  · rw [if_neg hE]
    exact Finset.sum_nonneg fun b _ =>
      add_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hβ b))
        (mul_nonneg (by split_ifs <;> norm_num) (hβ b))

/-- **An event of the second player's reading**, bounded by the disagreement and the same event of
the first player's reading. -/
theorem sum_ite_read_le' (hψ : ‖M.ψ‖ = 1) (P : POVMIn Λ 𝒜) (Q : POVMIn Λ' ℬ) (f : Λ → R)
    (g : Λ' → R) (E : R → Prop) [DecidablePred E] :
    ∑ b, (if E (g b) then M.bornProb 1 (Q.op b) else 0)
      ≤ M.dis (P.map f) (Q.map g) + ∑ a, (if E (f a) then M.bornProb (P.op a) 1 else 0) := by
  have hB : ∑ b, (if E (g b) then M.bornProb 1 (Q.op b) else 0)
      = ∑ a, ∑ b, (if E (g b) then 1 else 0) * M.bornProb (P.op a) (Q.op b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · simp only [one_mul]; exact M.bornProb_one_left P _
    · simp
  rw [hB, M.dis_map_eq_sum hψ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hβ : ∀ b, 0 ≤ M.bornProb (P.op a) (Q.op b) := fun b =>
    M.bornProb_nonneg (P.op_nonneg a) (Q.op_nonneg b)
  have hA : (if E (f a) then M.bornProb (P.op a) 1 else 0)
      = ∑ b, (if E (f a) then 1 else 0) * M.bornProb (P.op a) (Q.op b) := by
    split_ifs
    · simp only [one_mul]; exact M.bornProb_one_right _ Q
    · simp
  rw [hA, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hE : E (g b)
  · rw [if_pos hE, one_mul]
    by_cases hfg : f a = g b
    · rw [if_pos (hfg ▸ hE : E (f a)), if_pos hfg]
      linarith [hβ b]
    · rw [if_neg hfg]
      have := mul_nonneg (show (0 : ℝ) ≤ if E (f a) then 1 else 0 by split_ifs <;> norm_num)
        (hβ b)
      linarith
  · rw [if_neg hE, zero_mul]
    exact add_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hβ b))
      (mul_nonneg (by split_ifs <;> norm_num) (hβ b))

/-- Swapping a triple sum of an outcome's weight, kept on a condition. -/
theorem sum_swap_ite {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (C : X → Y → Z → Prop)
    [∀ x y z, Decidable (C x y z)] (β : Z → ℝ) :
    ∑ x, ∑ y, ∑ z, (if C x y z then 0 else β z)
      = ∑ z, β z * ∑ x, ∑ y, (if C x y z then 0 else (1 : ℝ)) := by
  calc ∑ x, ∑ y, ∑ z, (if C x y z then 0 else β z)
      = ∑ x, ∑ z, ∑ y, (if C x y z then 0 else β z) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, (if C x y z then 0 else β z) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_ite, mul_zero, mul_one]

end Generic

/-! ## Moving along the line a vector carries -/

section Shift

variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)

/-- The direction of the axis-parallel line the registers of a low-degree vector carry. -/
def dirIdx (w : Fin (D j) → Fq t ht) : Fin (2 ^ j) := LIDT.CL.chi hM (sel.π (w (regs j).coord))

/-- A low-degree vector with its point moved by `s` along its own direction. -/
def shiftW (s : Fq t ht) (w : Fin (D j) → Fq t ht) : Fin (D j) → Fq t ht :=
  w + s • Pi.single ((regs j).pt (dirIdx sel w)) 1

theorem shiftW_coord (s : Fq t ht) (w : Fin (D j) → Fq t ht) :
    shiftW sel s w (regs j).coord = w (regs j).coord := by
  simp [shiftW, ((regs j).pt_ne_coord _).symm]

theorem dirIdx_shiftW (s : Fq t ht) (w : Fin (D j) → Fq t ht) :
    dirIdx sel (shiftW sel s w) = dirIdx sel w := by
  rw [dirIdx, shiftW_coord]
  rfl

theorem ptOf_shiftW (s : Fq t ht) (w : Fin (D j) → Fq t ht) :
    (regs j).ptOf (shiftW sel s w) = (regs j).ptOf w + s • Pi.single (dirIdx sel w) 1 := by
  funext k
  simp only [LIDT.CL.Regs.ptOf, shiftW, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
    (regs j).pt_injective.eq_iff]

theorem shiftW_shiftW (s s' : Fq t ht) (w : Fin (D j) → Fq t ht) :
    shiftW sel s' (shiftW sel s w) = shiftW sel (s + s') w := by
  rw [shiftW, dirIdx_shiftW, shiftW, add_assoc, ← add_smul]
  rfl

theorem shiftW_zero (w : Fin (D j) → Fq t ht) : shiftW sel 0 w = w := by
  simp [shiftW]

/-- Moving along the line, as an equivalence. -/
def shiftEquiv (s : Fq t ht) : (Fin (D j) → Fq t ht) ≃ (Fin (D j) → Fq t ht) where
  toFun := shiftW sel s
  invFun := shiftW sel (-s)
  left_inv w := by rw [shiftW_shiftW, add_neg_cancel, shiftW_zero]
  right_inv w := by rw [shiftW_shiftW, neg_add_cancel, shiftW_zero]

theorem sum_shiftW {X : Type*} [AddCommMonoid X] (s : Fq t ht)
    (F : (Fin (D j) → Fq t ht) → X) : ∑ w, F (shiftW sel s w) = ∑ w, F w :=
  (shiftEquiv sel s).sum_comp F

/-- **The line question is the same at every point of the line.** -/
theorem ldq_aline_shiftW (s : Fq t ht) (w : Fin (D j) → Fq t ht) :
    ldq sel .aline (shiftW sel s w) = ldq sel .aline w := by
  have h := MIPRE.LIDT.Simul.rep_add_smul' (Pi.single (dirIdx sel w) (1 : Fq t ht))
    ((regs j).ptOf w) s
  simp only [ldq, LIDT.CL.Regs.sampleOf, LIDT.CL.Sample.question, shiftW_coord, ptOf_shiftW]
  simp only [dirIdx] at h ⊢
  rw [h]

end Shift

/-! ## The indifference check, read -/

section Read

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} {L : PcpDims} (hLM : L.m ≤ 2 ^ j)

variable (j L) in
/-- The codewords of the oracle whose slots' blocks miss the direction `i`, the others zeroed. -/
def maskI {X : Type*} [Zero X] (i : Fin (2 ^ j)) (v : Fin (slotsOf L .oracle).length → X) :
    Fin (slotsOf L .oracle).length → X :=
  fun c => if i ∈ blockM j hLM ((slotsOf L .oracle).get c) then 0 else v c

variable (t ht j d L) in
/-- The constant coefficients of the codewords of an answer at an axis-parallel line. -/
def kv {B : ℕ} (a : Verifier.Answers B) : Fin (slotsOf L .oracle).length → Fq t ht :=
  fun c => cw t ht j d .aline a.1 c 0

/-- A polynomial whose coefficients of positive degree vanish is its constant coefficient. -/
theorem linePoly_eval_eq_zero_coef {F : Type*} [Field F] {e : ℕ} (f : LIDT.LinePoly F e)
    (hf : ∀ k : Fin e, f k.succ = 0) (x : F) : f.eval x = f 0 := by
  rw [LIDT.LinePoly.eval, Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => by rw [hf k, zero_mul]]
  simp

variable {hM : 2 ^ j ∣ Fintype.card (Fq t ht)} {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {B : ℕ}

/-- **The low-degree and indifference checks at a line and a point**, the line's answer Alice's:
the point values in the codewords whose blocks miss the line's direction are the constant
coefficients of the line's polynomials. -/
theorem kv_eq_pv_of_arDt {y : V.Questions n} {u₀ x : Fin (2 ^ j) → Fq t ht} {s : Fq t ht}
    {a b : Verifier.Answers B}
    (h : arDt d hM sel L hLM V n Cc hm B (arQr sel _ .oracle y (.aline u₀ s))
      (arQr sel _ .oracle y (.point x)) a b = true) :
    maskI j L hLM (LIDT.CL.chi hM s) (kv t ht j d L a) =
      maskI j L hLM (LIDT.CL.chi hM s) (pvR t ht j d L .oracle b) := by
  have hA := arPred_of_arDt h
  have h1 := hA.1 .oracle rfl rfl
  rw [ldQ_arQr, ldQ_arQr] at h1
  have h3 := hA.2.2.1
  rw [ldQ_arQr] at h3
  simp only [arQr, LIDT.CL.Question.ty, decAns, LIDT.CL.accepts, LIDT.CL.Question.fmtOk,
    LIDT.CL.subtests, Bool.true_and, LIDT.CL.lineVsPoint, decide_eq_true_eq] at h1
  funext c
  simp only [maskI]
  split_ifs with hc
  · rfl
  · show cw t ht j d .aline a.1 c 0 = cw t ht j d .point b.1 c 0
    have := h1.2 c
    rw [linePoly_eval_eq_zero_coef _ (fun k => h3 c hc k k.2)] at this
    exact this

/-- **The low-degree and indifference checks at a point and a line**, the line's answer Bob's. -/
theorem pv_eq_kv_of_arDt {y : V.Questions n} {u₀ x : Fin (2 ^ j) → Fq t ht} {s : Fq t ht}
    {a b : Verifier.Answers B}
    (h : arDt d hM sel L hLM V n Cc hm B (arQr sel _ .oracle y (.point x))
      (arQr sel _ .oracle y (.aline u₀ s)) a b = true) :
    maskI j L hLM (LIDT.CL.chi hM s) (pvR t ht j d L .oracle a) =
      maskI j L hLM (LIDT.CL.chi hM s) (kv t ht j d L b) := by
  have hA := arPred_of_arDt h
  have h1 := hA.1 .oracle rfl rfl
  rw [ldQ_arQr, ldQ_arQr] at h1
  have h4 := hA.2.2.2.1
  rw [ldQ_arQr] at h4
  simp only [arQr, LIDT.CL.Question.ty, decAns, LIDT.CL.accepts, LIDT.CL.Question.fmtOk,
    LIDT.CL.subtests, Bool.true_and, LIDT.CL.lineVsPoint, decide_eq_true_eq] at h1
  funext c
  simp only [maskI]
  split_ifs with hc
  · rfl
  · show cw t ht j d .point a.1 c 0 = cw t ht j d .aline b.1 c 0
    have := h1.2 c
    rw [linePoly_eval_eq_zero_coef _ (fun k => h4 c hc k k.2)] at this
    exact this.symm

end Read

/-! ## Block-local polynomials -/

section Good

variable {t : ℕ} {ht : 1 ≤ t} {j d : ℕ} {L : PcpDims}

variable (j L) in
/-- An outcome of the oracle's polynomial measurement is **block-local** when no codeword's
polynomial has a monomial in a variable outside its slot's block. -/
def Good (hLM : L.m ≤ 2 ^ j) (f : PolyR t ht j d L .oracle) : Prop :=
  ∀ c e, f c e ≠ 0 → ∀ i, i ∉ blockM j hLM ((slotsOf L .oracle).get c) → (e i : ℕ) = 0

open Classical in
/-- **A polynomial tuple that is not block-local changes, in some codeword whose block misses the
line's direction, along many steps on the lines the registers carry.** -/
theorem card_differ_ge {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
    (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM) (hLM : L.m ≤ 2 ^ j) {f : PolyR t ht j d L .oracle}
    (hf : ¬Good j L hLM f) :
    ((Fintype.card (Fq t ht) / 2 ^ j : ℕ) : ℝ) * (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
        ((Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
          ((Fintype.card (Fq t ht) : ℝ) - ((2 ^ j : ℕ) + 1) * d))
      ≤ ∑ w : Fin (D j) → Fq t ht, ∑ s : Fq t ht,
        (if maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf w) f) =
          maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f) then 0
          else (1 : ℝ)) := by
  -- a monomial outside its block
  simp only [Good, not_forall] at hf
  obtain ⟨c, e, he, i, hi, hei⟩ := hf
  set g := f c
  set N : (Fin (2 ^ j) → Fq t ht) → ℝ := fun u =>
    ((univ.filter fun s : Fq t ht => g.eval (u + s • Pi.single i 1) ≠ g.eval u).card : ℝ)
  -- each step that changes `g` on a line in the direction `i` is counted
  have hstep : ∀ w, (if dirIdx sel w = i then N ((regs j).ptOf w) else 0)
      ≤ ∑ s : Fq t ht, (if maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf w) f) =
          maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f) then 0
          else (1 : ℝ)) := by
    intro w
    by_cases hw : dirIdx sel w = i
    · rw [if_pos hw]
      simp only [N, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hs : g.eval ((regs j).ptOf w + s • Pi.single i 1) ≠ g.eval ((regs j).ptOf w)
      · rw [if_pos hs]
        rw [if_neg]
        · norm_num
        · intro hm
          have hc := congrFun hm c
          simp only [maskI, hw, if_neg hi, evalR, ptOf_shiftW] at hc
          exact hs hc.symm
      · rw [if_neg hs]
        split_ifs <;> norm_num
    · rw [if_neg hw]
      exact Finset.sum_nonneg fun s _ => by split_ifs <;> norm_num
  -- the lines in the direction `i`: `q / M` seeds, every direction register, every point
  have hcount : ∑ w : Fin (D j) → Fq t ht, (if dirIdx sel w = i then N ((regs j).ptOf w) else 0)
      = ((Fintype.card (Fq t ht) / 2 ^ j : ℕ) : ℝ) * (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
          ∑ u, N u := by
    have h := LIDT.CL.Regs.sum_sampleOf (regs j) sel .aline
      (fun sm => if LIDT.CL.chi hM sm.s = i then N sm.u else 0)
    rw [card_regs_sub, pow_zero, one_smul] at h
    have hs : ∀ u : Fin (2 ^ j) → Fq t ht, ∑ s : Fq t ht, (if LIDT.CL.chi hM s = i then N u else 0)
        = ((Fintype.card (Fq t ht) / 2 ^ j : ℕ) : ℝ) * N u := by
      intro u
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        LIDT.CL.card_chi_fiber hM i]
    have hdir : (Fintype.card (Fin (2 ^ j) → Fq t ht) : ℝ) =
        (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [show (∑ w : Fin (D j) → Fq t ht, if dirIdx sel w = i then N ((regs j).ptOf w) else 0)
      = _ from h]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [← Finset.mul_sum, hs]
    rw [hdir]
    ring
  -- the steps that change `g`
  have hpairs : ∑ u, N u = ((univ.filter fun p : (Fin (2 ^ j) → Fq t ht) × Fq t ht =>
      g.eval (p.1 + p.2 • Pi.single i 1) ≠ g.eval p.1).card : ℝ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [N, Finset.card_filter, Nat.cast_sum]
  have hshift := MIPRE.LIDT.card_shift_ne_ge g he hei
  rw [← hpairs] at hshift
  calc ((Fintype.card (Fq t ht) / 2 ^ j : ℕ) : ℝ) * (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
          ((Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
            ((Fintype.card (Fq t ht) : ℝ) - ((2 ^ j : ℕ) + 1) * d))
      ≤ ((Fintype.card (Fq t ht) / 2 ^ j : ℕ) : ℝ) * (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
          ∑ u, N u := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = _ := hcount.symm
    _ ≤ _ := Finset.sum_le_sum fun w _ => hstep w

open Classical in
/-- **The steps an outcome that is not block-local changes on**, at least `q^{2M+2} / (2M)` of
them, once the field has `2 (M + 1) d` elements. -/
theorem card_steps_ge {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
    (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM) (hLM : L.m ≤ 2 ^ j)
    (hq : 2 * ((2 ^ j + 1) * d) ≤ Fintype.card (Fq t ht)) {f : PolyR t ht j d L .oracle}
    (hf : ¬Good j L hLM f) :
    (Fintype.card (Fin (D j) → Fq t ht) : ℝ) * Fintype.card (Fq t ht) /
        (2 * ((2 ^ j : ℕ) : ℝ))
      ≤ ∑ w : Fin (D j) → Fq t ht, ∑ s : Fq t ht,
        (if maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf w) f) =
          maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f) then 0
          else (1 : ℝ)) := by
  refine le_trans ?_ (card_differ_ge sel hLM hf)
  have hq0 : (0 : ℝ) < Fintype.card (Fq t ht) := by positivity
  have hM0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hdiv : ((Fintype.card (Fq t ht) / 2 ^ j : ℕ) : ℝ) =
      (Fintype.card (Fq t ht) : ℝ) / ((2 ^ j : ℕ) : ℝ) := Nat.cast_div hM (by positivity)
  have hW : (Fintype.card (Fin (D j) → Fq t ht) : ℝ) =
      (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) * (Fintype.card (Fq t ht) : ℝ) ^ (2 ^ j) *
        Fintype.card (Fq t ht) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, D, pow_succ, two_mul, pow_add]
  have hd' : (((2 ^ j : ℕ) : ℝ) + 1) * d ≤ (Fintype.card (Fq t ht) : ℝ) / 2 := by
    have h0 : ((2 * ((2 ^ j + 1) * d) : ℕ) : ℝ) ≤ (Fintype.card (Fq t ht) : ℝ) := by
      exact_mod_cast hq
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h0
    linarith
  rw [hdiv, hW]
  generalize (Fintype.card (Fq t ht) : ℝ) = q at hq0 hd' ⊢
  generalize ((2 ^ j : ℕ) : ℝ) = Mj at hM0 hd' ⊢
  have hqj : 0 < q ^ (2 ^ j) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have e : q / Mj * q ^ (2 ^ j) * (q ^ (2 ^ j) * (q - (Mj + 1) * d)) * (2 * Mj)
      = 2 * q * q ^ (2 ^ j) * q ^ (2 ^ j) * (q - (Mj + 1) * d) := by
    field_simp
  rw [e]
  have h2 : q ≤ 2 * (q - (Mj + 1) * d) := by linarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ q * q ^ (2 ^ j) * q ^ (2 ^ j))
  nlinarith

end Good

/-! ## The weight of the outcomes that are not block-local -/

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
variable {t : ℕ} {ht : 1 ≤ t} {j : ℕ} {d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  {sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM} {L : PcpDims} {hLM : L.m ≤ 2 ^ j}
  {ℓV : ℕ} {V : TailoredVerifier ℓV} {n : ℕ} {Cc : V.Questions n → Circuit}
  {hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m} {ℓ : ℕ}
  {P : Bool → Role × LIDT.CL.Ty → CLFun (ZMod 2) (Fin (V.sampler.dim n + D j * t)) ℓ} {B : ℕ}
  (T : M.ProjStrat (arGame d hM sel L hLM V n Cc hm P B)) (hL : LIDT.Simul.SoundIn M)
  (hd : 1 ≤ d) (hP : ArSampler hM sel V n P)

open Classical in
/-- **The steps along the lines where Alice's polynomials change**, in the codewords whose blocks
miss the line's direction, weigh at most the extraction's error and twice the failure at the type
pair `(O, ALine), (O, Point)`, `12` and `22` times, at one seed. -/
theorem sum_differ_le (z : V.Questions n) :
    ∑ w : Fin (D j) → Fq t ht, ∑ s : Fq t ht, ∑ f,
        (if maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf w) f) =
          maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f) then 0
          else M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1)
      ≤ Fintype.card (Fq t ht) *
        (12 * ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
            (evalR ((regs j).ptOf w)))
          ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
            (pvR t ht j d L .oracle))
        + 22 * ∑ w, edgeFail T ((.oracle, .aline), (.oracle, .point)) z w) := by
  set G := GA T hL hd .oracle (oq V n .oracle z) with hG
  set E2 : ℝ := ∑ w, M.dis (G.map (evalR ((regs j).ptOf w)))
    ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
      (pvR t ht j d L .oracle)) with hE2
  set F : ℝ := ∑ w, edgeFail T ((.oracle, .aline), (.oracle, .point)) z w with hF
  -- the readings
  let A : (Fin (D j) → Fq t ht) → POVMIn (Fin (slotsOf L .oracle).length → Fq t ht) 𝒜 :=
    fun w => G.map fun f => maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf w) f)
  let Bw : (Fin (D j) → Fq t ht) → POVMIn (Fin (slotsOf L .oracle).length → Fq t ht) ℬ :=
    fun w => (T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
      fun b => maskI j L hLM (dirIdx sel w) (pvR t ht j d L .oracle b)
  let Cw : (Fin (D j) → Fq t ht) → POVMIn (Fin (slotsOf L .oracle).length → Fq t ht) 𝒜 :=
    fun w => (T.PA (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .aline w))).map
      fun a => maskI j L hLM (dirIdx sel w) (kv t ht j d L a)
  have hC : ∀ s w, Cw (shiftW sel s w) = Cw w := fun s w => by
    simp only [Cw, ldq_aline_shiftW, dirIdx_shiftW]
  -- Alice's evaluations against Bob's point values
  have hAB : ∀ w, M.dis (A w) (Bw w) ≤ M.dis (G.map (evalR ((regs j).ptOf w)))
      ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
        (pvR t ht j d L .oracle)) := fun w => by
    have e1 : A w = (G.map (evalR ((regs j).ptOf w))).map (maskI j L hLM (dirIdx sel w)) := by
      simp only [A, POVMIn.map_map]
    have e2 : Bw w = ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
        (pvR t ht j d L .oracle)).map (maskI j L hLM (dirIdx sel w)) := by
      simp only [Bw, POVMIn.map_map]
    rw [e1, e2]
    exact M.dis_map_le _ _ _
  -- the line answer against the point answer
  have hCB : ∀ w, M.dis (Cw w) (Bw w) ≤ edgeFail T ((.oracle, .aline), (.oracle, .point)) z w :=
    fun w => M.dis_map_le_condFail _ _ fun a b h => kv_eq_pv_of_arDt hLM h
  -- the triangle, on the vectors and the steps
  have htri := M.sum_dis_triangle T.ψ_unit
    (fun x : (Fin (D j) → Fq t ht) × Fq t ht => A x.1) (fun x => Cw x.1)
    (fun x => Bw x.1) (fun x => Bw (shiftW sel x.2 x.1))
  simp only [Fintype.sum_prod_type] at htri
  have h1 : ∑ w, ∑ _s : Fq t ht, M.dis (A w) (Bw w) ≤ Fintype.card (Fq t ht) * E2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE2, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hAB w) (by positivity)
  have h2 : ∑ w, ∑ _s : Fq t ht, M.dis (Cw w) (Bw w) ≤ Fintype.card (Fq t ht) * F := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hF, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hCB w) (by positivity)
  have h3 : ∑ w, ∑ s : Fq t ht, M.dis (Cw w) (Bw (shiftW sel s w))
      ≤ Fintype.card (Fq t ht) * F := by
    rw [Finset.sum_comm]
    calc ∑ s : Fq t ht, ∑ w, M.dis (Cw w) (Bw (shiftW sel s w))
        = ∑ s : Fq t ht, ∑ w, M.dis (Cw (shiftW sel s w)) (Bw (shiftW sel s w)) := by
          simp only [hC]
      _ = ∑ s : Fq t ht, ∑ w, M.dis (Cw w) (Bw w) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          exact sum_shiftW sel s fun w => M.dis (Cw w) (Bw w)
      _ ≤ ∑ _s : Fq t ht, F := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun w _ => hCB w
      _ = Fintype.card (Fq t ht) * F := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the second point, against Bob's point there
  have h4 : ∑ w, ∑ s : Fq t ht, M.dis (G.map fun f =>
        maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f))
        (Bw (shiftW sel s w)) ≤ Fintype.card (Fq t ht) * E2 := by
    rw [Finset.sum_comm]
    calc ∑ s : Fq t ht, ∑ w, M.dis (G.map fun f =>
          maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f))
          (Bw (shiftW sel s w))
        = ∑ s : Fq t ht, ∑ w, M.dis (A (shiftW sel s w)) (Bw (shiftW sel s w)) := by
          simp only [A, dirIdx_shiftW]
      _ = ∑ s : Fq t ht, ∑ w, M.dis (A w) (Bw w) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          exact sum_shiftW sel s fun w => M.dis (A w) (Bw w)
      _ ≤ ∑ _s : Fq t ht, E2 := Finset.sum_le_sum fun s _ => by
          rw [hE2]
          exact Finset.sum_le_sum fun w _ => hAB w
      _ = Fintype.card (Fq t ht) * E2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the two points of the line, against Bob's point at the second
  have hpt : ∀ w s, ∑ f, (if maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf w) f) =
        maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f) then 0
        else M.bornProb (G.op f) 1)
      ≤ M.dis (A w) (Bw (shiftW sel s w)) + M.dis (G.map fun f =>
        maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f))
        (Bw (shiftW sel s w)) := fun w s =>
    sum_ite_ne_le_dis_add M T.ψ_unit G _ _ _ _
  calc _ ≤ ∑ w, ∑ s : Fq t ht, (M.dis (A w) (Bw (shiftW sel s w)) + M.dis (G.map fun f =>
          maskI j L hLM (dirIdx sel w) (evalR ((regs j).ptOf (shiftW sel s w)) f))
          (Bw (shiftW sel s w))) :=
        Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun s _ => hpt w s
    _ ≤ 11 * (Fintype.card (Fq t ht) * E2 + Fintype.card (Fq t ht) * F +
          Fintype.card (Fq t ht) * F) + Fintype.card (Fq t ht) * E2 := by
        simp only [Finset.sum_add_distrib]
        have := htri.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3)
          (by norm_num))
        linarith
    _ = _ := by ring

open Classical in
/-- **The oracle outcomes of Alice that are not block-local**, at one seed: at most `2M` times the
errors of `sum_differ_le`, per vector, once the field has `2 (M + 1) d` elements. -/
theorem badGood_le (hq : 2 * ((2 ^ j + 1) * d) ≤ Fintype.card (Fq t ht)) (z : V.Questions n) :
    ∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1)
      ≤ 2 * 2 ^ j / Fintype.card (Fin (D j) → Fq t ht) *
        (12 * ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
            (evalR ((regs j).ptOf w)))
          ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
            (pvR t ht j d L .oracle))
        + 22 * ∑ w, edgeFail T ((.oracle, .aline), (.oracle, .point)) z w) := by
  have hq0 : (0 : ℝ) < Fintype.card (Fq t ht) := by positivity
  have hW0 : (0 : ℝ) < Fintype.card (Fin (D j) → Fq t ht) := by positivity
  have hsum := sum_differ_le T hL hd z (hLM := hLM)
  rw [sum_swap_ite] at hsum
  have hle : (Fintype.card (Fin (D j) → Fq t ht) : ℝ) * Fintype.card (Fq t ht) /
      (2 * ((2 ^ j : ℕ) : ℝ)) * ∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1)
      ≤ Fintype.card (Fq t ht) * (12 * ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
            (evalR ((regs j).ptOf w)))
          ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
            (pvR t ht j d L .oracle))
        + 22 * ∑ w, edgeFail T ((.oracle, .aline), (.oracle, .point)) z w) := by
    refine le_trans ?_ hsum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have hβ := M.bornProb_nonneg ((GA T hL hd .oracle (oq V n .oracle z)).op_nonneg f)
      zero_le_one
    by_cases hg : Good j L hLM f
    · rw [if_pos hg, mul_zero]
      exact mul_nonneg hβ (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun s _ => by
        split_ifs <;> norm_num)
    · rw [if_neg hg, mul_comm]
      exact mul_le_mul_of_nonneg_left (card_steps_ge sel hLM hq hg) hβ
  have hpos : (0 : ℝ) < (Fintype.card (Fin (D j) → Fq t ht) : ℝ) * Fintype.card (Fq t ht) /
      (2 * ((2 ^ j : ℕ) : ℝ)) := by positivity
  rw [← le_div_iff₀' hpos] at hle
  refine hle.trans (le_of_eq ?_)
  push_cast
  field_simp


include hP in
open Classical in
/-- **The oracle outcomes of Alice that are not block-local**, averaged over the seeds: at most
`2M` times `12` times the extraction's error plus `1782` times the typed failure. -/
theorem sum_badGood_le (hq : 2 * ((2 ^ j + 1) * d) ≤ Fintype.card (Fq t ht)) :
    ∑ z, ∑ f, (if Good j L hLM f then 0
        else M.bornProb ((GA T hL hd .oracle (oq V n .oracle z)).op f) 1)
      ≤ Fintype.card (V.Questions n) * (2 * 2 ^ j *
        (12 * dS t ht j d L .oracle (9 * (1 - T.value)) + 1782 * (1 - T.value))) := by
  have hW0 : (0 : ℝ) < Fintype.card (Fin (D j) → Fq t ht) := by positivity
  have hE2 := sum_dis_GA_MB_le T hL hd hP .oracle
  have hF := sum_edge_le T hP ((.oracle, .aline), (.oracle, .point))
  calc _ ≤ ∑ z, 2 * 2 ^ j / Fintype.card (Fin (D j) → Fq t ht) *
          (12 * ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
              (evalR ((regs j).ptOf w)))
            ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
              (pvR t ht j d L .oracle))
          + 22 * ∑ w, edgeFail T ((.oracle, .aline), (.oracle, .point)) z w) :=
        Finset.sum_le_sum fun z _ => badGood_le T hL hd hq z
    _ = 2 * 2 ^ j / Fintype.card (Fin (D j) → Fq t ht) *
          (12 * ∑ z, ∑ w, M.dis ((GA T hL hd .oracle (oq V n .oracle z)).map
              (evalR ((regs j).ptOf w)))
            ((T.PB (arQr sel _ .oracle (oq V n .oracle z) (ldq sel .point w))).map
              (pvR t ht j d L .oracle))
          + 22 * ∑ z, ∑ w, edgeFail T ((.oracle, .aline), (.oracle, .point)) z w) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * 2 ^ j / Fintype.card (Fin (D j) → Fq t ht) *
          (12 * (Fintype.card (V.Questions n) * (Fintype.card (Fin (D j) → Fq t ht) *
            dS t ht j d L .oracle (9 * (1 - T.value))))
          + 22 * (81 * (Fintype.card (V.Questions n) * Fintype.card (Fin (D j) → Fq t ht)) *
            (1 - T.value))) := by
        gcongr
    _ = _ := by
        field_simp
        ring

end MIPRE.Tailored.AnsRed.Typed

end
end


