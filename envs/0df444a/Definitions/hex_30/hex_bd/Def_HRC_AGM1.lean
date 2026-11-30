-- Prove2me | Definitions.hex_30.hex_bd.Def_HRC_AGM1
-- name    : HRC_AGM1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:11:53.169253+00:00
-- url     : https://prove2.me/theorems/30bd8d57-0be1-5eca-bd5e-b69b99808329
-- title:
--   Hypergraph recovery library, part AGM1 (spanning-forest sketch, final forest and output, the k = 2 branch)
-- statement:
--   Part `HRC_AGM1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component AGM (spanning-forest sketch).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The finite-field spanning-forest sketch of Lemma B.1: a pairwise-independent hash over $\mathrm{GF}(2^{d})$, an $\ell_0$-sampler over $\mathbb{Z}/p$ with fingerprint checks, a label-based Borůvka procedure and its correctness, and the high-probability recovery of a spanning forest from flat coin bits.
--
--   **Component FIN (final forest and output).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The final stage of the decoder: the residual forest and component labels, the reconstruction of $\hat H$ from the discovered edges (Lemma 7.1), the capped-flow filter (Lemma 7.2), the canonical output, and the random prime of the final forest sketch.
--
--   **Component K2 (the k = 2 branch).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The $k=2$ branch: the certificate as a union of per-sample forests, explicit parameters, bridge recovery from a separator-good certificate (Lemma D.2 and D.3), and the core decoder for $k=2$ with failure probability at most $1/8$.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.AGM.Defs`: AGM / Defs — computable algorithms of the finite-field spanning-forest sketch (Lemma B.1)
--
--   - `Solutions.AGM.Hash`: AGM / Hash — pairwise-independent hash over `GF(2^{d l})` and the `3/16` isolation bound
--
--   - `Solutions.AGM.Sampler`: AGM / Sampler — the ℓ0-sampler over `ZMod p`: (a) exactness on singletons, (b) fingerprint soundness, (c) isolation with `B` repetitions.
--
--   - `Solutions.AGM.Boruvka`: AGM / Boruvka — deterministic correctness of the label-based Borůvka procedure
--
--   - `Solutions.AGM.BoruvkaMain`: AGM / BoruvkaMain — phases halve the number of parts: Borůvka yields a spanning forest
--
--   - `Solutions.AGM.Forest`: AGM / Forest — Lemma B.1: the finite-field forest sketch recovers a spanning forest w.h.p.
--
--   - `Solutions.AGM.Flat`: AGM / Flat — Lemma B.1 with flat coin bits `Fin (L * (B * seedLen l Bz)) → Fin 2`
--
--   - `Solutions.AGM.Payload`: AGM / Payload — payload rows return the payload of the isolated coordinate
--
--   - `Solutions.AGM.All`
--
--   - `Solutions.FIN.Defs`: FIN / Defs — final residual forest, component labels, assembly of the output (§7, Appendix C)
--
--   - `Solutions.FIN.Basic`: FIN / Basic — shared lemmas: `toFS`/`canon`, true labels, codegrees of recovered lists
--
--   - `Solutions.FIN.Assemble`: FIN / Assemble — Lemma 7.1 (Ĥ from D and star trees), Lemma 7.2 (capped-flow filter), canonical output (PLAN S7)
--
--   - `Solutions.FIN.Regs`: FIN / Regs — linearity of the AGM pair-vector registers; reachability labels from a forest
--
--   - `Solutions.FIN.Forest`: FIN / Forest — the final residual forest (§7, Appendix C)
--
--   - `Solutions.FIN.Prime`: FIN / Prime — the prime `p₀` from coins (Appendix C) and the concrete final-forest bound
--
--   - `Solutions.K2.CDefs`: K2: certificate decoder (algorithms)
--
--   - `Solutions.K2.Params`: K2: explicit parameters (computable)
--
--   - `Solutions.K2.AGMSpec`: Discharging FIN's `AGMSpec` from AGM's Lemma B.1 (`forest_bad_le_flat`), standard parameters
--
--   - `Solutions.K2.DecDefs`: K2: the `k = 2` core decoder (algorithm)
--
--   It builds on the parts `HRC_ALG1`, `HRC_AS1`, `HRC_FLOW1`, `HRC_GF1`, `HRC_PR1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix B, Lemma B.1; Section 7 (Lemmas 7.1, 7.2) and Appendix C; Appendix D (Theorem D.1, Lemmas D.2, D.3)

import Mathlib
import Definitions.hex_68.hex_f5.Def_HypRecov_IsCorrect
import Definitions.hex_f9.hex_10.Def_HypRecov_IsValidStream
import Definitions.hex_d6.hex_09.Def_HypRecov_encOut
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_3b.hex_11.Def_HypRecov_lam
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection
import Definitions.hex_4e.hex_e4.Def_HRC_ALG1
import Definitions.hex_43.hex_af.Def_HRC_AS1
import Definitions.hex_9c.hex_67.Def_HRC_FLOW1
import Definitions.hex_fd.hex_5f.Def_HRC_GF1
import Definitions.hex_3f.hex_6a.Def_HRC_PR1

section
namespace HypRecov.AGM
open HypRecov.GF
abbrev Tri (p : ℕ) := ZMod p × ZMod p × ZMod p
def hashVal (l : ℕ) (A B : List Bool) (i : ℕ) : ℕ := gfToNat (gfAdd (gfMul l A (gfOfNat l i)) B)
def keep (l : ℕ) (A B : List Bool) (i j : ℕ) : Bool := decide (hashVal l A B i < 2 ^ (d l - j))
def seedA (l : ℕ) (s : List Bool) : List Bool := s.take (d l)
def seedB (l : ℕ) (s : List Bool) : List Bool := (s.drop (d l)).take (d l)
def seedZ (l : ℕ) (s : List Bool) : ℕ := PR.natOfBits (s.drop (d l + d l))
def seedLen (l Bz : ℕ) : ℕ := d l + d l + Bz
def coef (p l : ℕ) (s : List Bool) (i j : ℕ) : Tri p :=
  if keep l (seedA l s) (seedB l s) i j then (1, (i : ZMod p), ((seedZ l s : ℕ) : ZMod p) ^ i) else 0
def decLevel (p N : ℕ) (z : ZMod p) (r : Tri p) : Option (ℕ × ZMod p) :=
  if r.1 = 0 then none else
    if (r.2.1 * r.1⁻¹).val < N ∧ r.2.2 = r.1 * z ^ (r.2.1 * r.1⁻¹).val then
      some ((r.2.1 * r.1⁻¹).val, r.1) else none
def sampDecode (p N l : ℕ) (s : List Bool) (rows : List (Tri p)) : Option (ℕ × ZMod p) :=
  rows.findSome? (decLevel p N ((seedZ l s : ℕ) : ZMod p))
def repDecode (p N l B : ℕ) (seeds : List (List Bool)) (rows : ℕ → List (Tri p)) :
    Option (ℕ × ZMod p) :=
  (List.range B).findSome? (fun ρ => sampDecode p N l (seeds.getD ρ []) (rows ρ))
def meas (p l N : ℕ) (s : List Bool) (x : ℕ → ZMod p) (j : ℕ) : Tri p :=
  ∑ i ∈ Finset.range N, x i • coef p l s i j
def measRows (p l N : ℕ) (s : List Bool) (x : ℕ → ZMod p) : List (Tri p) :=
  (List.range (d l + 1)).map (meas p l N s x)
def pairIdx (n u v : ℕ) : ℕ := u * n + v
def inc {p : ℕ} (n : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (a : ℕ) (i : ℕ) : ZMod p :=
  if i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U then
    (if a = i / n then W (i / n) (i % n) else if a = i % n then -W (i / n) (i % n) else 0)
  else 0
abbrev Regs (p : ℕ) := List (List (List (Tri p)))
def seedAt (seeds : List (List (List Bool))) (φ ρ : ℕ) : List Bool := (seeds.getD φ []).getD ρ []
def vertexRegs (p n l L B : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p)
    (seeds : List (List (List Bool))) (a : ℕ) : Regs p :=
  (List.range L).map fun φ => (List.range B).map fun ρ =>
    measRows p l (n * n) (seedAt seeds φ ρ) (inc n U W a)
def regAt {p : ℕ} (r : Regs p) (φ ρ j : ℕ) : Tri p := ((r.getD φ []).getD ρ []).getD j 0
def compRows (p l : ℕ) (U : List ℕ) (regs : List (Regs p)) (C : List ℕ) (φ ρ : ℕ) : List (Tri p) :=
  (List.range (d l + 1)).map fun j =>
    (((U.zip regs).filter (fun q => C.contains q.1)).map (fun q => regAt q.2 φ ρ j)).sum
def compQuery (p n l B : ℕ) (U : List ℕ) (seeds : List (List (List Bool))) (regs : List (Regs p))
    (φ : ℕ) (C : List ℕ) : Option (ℕ × ℕ) :=
  (repDecode p (n * n) l B (seeds.getD φ []) (compRows p l U regs C φ)).map
    (fun r => (r.1 / n, r.1 % n))
def labOf (st : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  match st.find? (fun q => q.1 == u) with
  | some q => q.2
  | none => u
def relabel (st : List (ℕ × ℕ)) (a b : ℕ) : List (ℕ × ℕ) :=
  st.map fun q => (q.1, if q.2 = b then a else q.2)
def addEdge (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  if labOf s.1 e.1 = labOf s.1 e.2 then s else (relabel s.1 (labOf s.1 e.1) (labOf s.1 e.2), s.2 ++ [e])
def parts (st : List (ℕ × ℕ)) : List (List ℕ) :=
  (st.map (·.2)).dedup.map fun c => (st.filter (fun q => q.2 = c)).map (·.1)
def phase (q : List ℕ → Option (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    List (ℕ × ℕ) × List (ℕ × ℕ) :=
  ((parts s.1).filterMap q).foldl addEdge s
def initSt (U : List ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) := (U.map fun u => (u, u), [])
def boruvka (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) :
    List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (List.range L).foldl (fun s φ => phase (q φ) s) (initSt U)
def forestDecode (p n l L B : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List (Regs p)) : List (ℕ × ℕ) :=
  (boruvka U L (compQuery p n l B U seeds regs)).2
def cutSeeds (L B S : ℕ) (bits : List Bool) : List (List (List Bool)) :=
  (List.range L).map fun φ => (List.range B).map fun ρ => (bits.drop ((φ * B + ρ) * S)).take S
def payloadRow {A : Type*} [AddCommMonoid A] (l N : ℕ) (s : List Bool) (y : ℕ → A) (j : ℕ) : A :=
  ∑ i ∈ Finset.range N, if keep l (seedA l s) (seedB l s) i j then y i else 0
def sampDecodeP {A : Type*} (p N l : ℕ) (s : List Bool) (rows : List (Tri p × A)) :
    Option (ℕ × ZMod p × A) :=
  rows.findSome? fun r => (decLevel p N ((seedZ l s : ℕ) : ZMod p) r.1).map fun q => (q.1, q.2, r.2)
end HypRecov.AGM

end
section
open PunctSketch
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR
theorem ind_ge (X : ℕ) : (2 * (X : ℝ) - (X : ℝ) ^ 2) ≤ (if X = 1 then 1 else 0) := by
  rcases Nat.lt_or_ge X 2 with h | h
  · interval_cases X <;> norm_num
  · have : X ≠ 1 := by omega
    rw [if_neg this]
    have : (2 : ℝ) ≤ X := by exact_mod_cast h
    nlinarith
theorem coinProb_eq_sum {Ω : Type*} [Fintype Ω] (A : Ω → Prop) [DecidablePred A] :
    coinProb A = (∑ ω, (if A ω then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
  rw [coinProb_eq, Finset.sum_boole]
theorem isolate_prob {Ω : Type*} [Fintype Ω] [Nonempty Ω] (kp : Ω → ℕ → Prop)
    [∀ ω i, Decidable (kp ω i)] (S : Finset ℕ) (q : ℝ)
    (h1 : ∀ i ∈ S, coinProb (fun ω => kp ω i) = q)
    (h2 : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → coinProb (fun ω => kp ω i ∧ kp ω i') = q ^ 2) :
    (S.card : ℝ) * q - ((S.card : ℝ) * q) ^ 2 ≤
      coinProb (fun ω => (S.filter (kp ω)).card = 1) := by
  classical
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [coinProb_eq_sum]
  rw [le_div_iff₀ hc]
  set X : Ω → ℕ := fun ω => (S.filter (kp ω)).card with hX
  have hE1 : ∑ ω, (X ω : ℝ) = S.card * q * Fintype.card Ω := by
    have : ∀ ω, (X ω : ℝ) = ∑ i ∈ S, (if kp ω i then (1 : ℝ) else 0) := by
      intro ω; simp [hX, Finset.sum_boole]
    simp_rw [this]
    rw [Finset.sum_comm]
    have : ∀ i ∈ S, ∑ ω, (if kp ω i then (1 : ℝ) else 0) = q * Fintype.card Ω := by
      intro i hi
      have := h1 i hi
      rw [coinProb_eq_sum, div_eq_iff hc.ne'] at this
      exact this
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  have hE2 : ∑ ω, ((X ω : ℝ) ^ 2 - X ω) = (S.card * S.card - S.card : ℝ) * q ^ 2 * Fintype.card Ω := by
    have : ∀ ω, ((X ω : ℝ) ^ 2 - X ω) =
        ∑ pr ∈ S.offDiag, (if kp ω pr.1 ∧ kp ω pr.2 then (1 : ℝ) else 0) := by
      intro ω
      rw [Finset.sum_boole]
      have hoff : (S.offDiag.filter (fun pr => kp ω pr.1 ∧ kp ω pr.2)) = (S.filter (kp ω)).offDiag := by
        ext pr; simp [Finset.mem_offDiag]; tauto
      rw [hoff, Finset.offDiag_card]
      have : (S.filter (kp ω)).card ≤ (S.filter (kp ω)).card * (S.filter (kp ω)).card :=
        Nat.le_mul_self _
      simp only [hX]
      push_cast [this]; ring
    simp_rw [this]
    rw [Finset.sum_comm]
    have : ∀ pr ∈ S.offDiag, ∑ ω, (if kp ω pr.1 ∧ kp ω pr.2 then (1 : ℝ) else 0)
        = q ^ 2 * Fintype.card Ω := by
      intro pr hpr
      rw [Finset.mem_offDiag] at hpr
      have := h2 pr.1 hpr.1 pr.2 hpr.2.1 hpr.2.2
      rw [coinProb_eq_sum, div_eq_iff hc.ne'] at this
      exact this
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
    have : S.card ≤ S.card * S.card := Nat.le_mul_self _
    push_cast [this]; ring
  have hpt : ∀ ω, 2 * (X ω : ℝ) - (X ω : ℝ) ^ 2 ≤ (if X ω = 1 then 1 else 0) := fun ω => ind_ge _
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hpt ω)
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
  have hlhs : ∑ ω, (2 * (X ω : ℝ) - (X ω : ℝ) ^ 2) =
      ∑ ω, (X ω : ℝ) - ∑ ω, ((X ω : ℝ) ^ 2 - X ω) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ω _; ring
  rw [hlhs, hE1, hE2] at hsum
  have hS : (0 : ℝ) ≤ S.card := by positivity
  calc ((S.card : ℝ) * q - ((S.card : ℝ) * q) ^ 2) * Fintype.card Ω
      ≤ S.card * q * Fintype.card Ω - (S.card * S.card - S.card : ℝ) * q ^ 2 * Fintype.card Ω := by
        have : 0 ≤ (S.card : ℝ) * q ^ 2 * Fintype.card Ω := by positivity
        nlinarith
    _ ≤ _ := hsum
noncomputable def rep (l : ℕ) (y : F l) : List Bool := Classical.choose (toF_surjective l y)
theorem rep_length (l : ℕ) (y : F l) : (rep l y).length = d l :=
  (Classical.choose_spec (toF_surjective l y)).1
theorem toF_rep (l : ℕ) (y : F l) : toF l (rep l y) = y :=
  (Classical.choose_spec (toF_surjective l y)).2
theorem rep_toF {l : ℕ} {a : List Bool} (ha : a.length = d l) : rep l (toF l a) = a :=
  toF_injective (rep_length l _) ha (toF_rep l _)
noncomputable def fval (l : ℕ) (y : F l) : ℕ := gfToNat (rep l y)
theorem fval_toF {l : ℕ} {a : List Bool} (ha : a.length = d l) : fval l (toF l a) = gfToNat a := by
  rw [fval, rep_toF ha]
theorem fval_lt (l : ℕ) (y : F l) : fval l y < 2 ^ d l := by
  have := gfToNat_lt (rep l y); rwa [rep_length] at this
theorem fval_injective (l : ℕ) : Function.Injective (fval l) := by
  intro y y' h
  have h' : gfOfNat l (fval l y) = gfOfNat l (fval l y') := by rw [h]
  rw [fval, fval, gfOfNat_gfToNat (rep_length l y), gfOfNat_gfToNat (rep_length l y')] at h'
  rw [← toF_rep l y, ← toF_rep l y', h']
theorem card_fval_lt (l T : ℕ) (hT : T ≤ 2 ^ d l) :
    (Finset.univ.filter (fun y : F l => fval l y < T)).card = T := by
  classical
  have himg : Finset.univ.image (fval l) = Finset.range (2 ^ d l) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_image] at hx; obtain ⟨y, _, rfl⟩ := hx
      simpa using fval_lt l y
    · rw [Finset.card_image_of_injective _ (fval_injective l), Finset.card_univ, card_F]; simp
  have : (Finset.univ.filter (fun y : F l => fval l y < T)).card
      = ((Finset.univ.image (fval l)).filter (· < T)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fval_injective l)]
  rw [this, himg]
  have : (Finset.range (2 ^ d l)).filter (· < T) = Finset.range T := by
    ext x; simp; omega
  rw [this, Finset.card_range]
theorem bitsOf_length {m : ℕ} (α : Fin m → Fin 2) : (bitsOf α).length = m := by simp [bitsOf]
theorem bitsOf_injective {m : ℕ} : Function.Injective (bitsOf (B := m)) := by
  intro α β h
  have := List.ofFn_injective h
  funext i
  have hi := congrFun this i
  have h1 := (α i).2; have h2 := (β i).2
  apply Fin.ext
  by_cases ha : (α i).val = 1 <;> by_cases hb : (β i).val = 1 <;> simp [ha, hb] at hi <;> omega
noncomputable def coinF (l : ℕ) : (Fin (d l) → Fin 2) ≃ F l :=
  Equiv.ofBijective (fun α => toF l (bitsOf α)) (by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun α β h => bitsOf_injective (toF_injective (bitsOf_length α) (bitsOf_length β) h), ?_⟩
    rw [card_F]; simp)
theorem coinF_apply (l : ℕ) (α : Fin (d l) → Fin 2) : coinF l α = toF l (bitsOf α) := rfl
noncomputable def iota (l i : ℕ) : F l := toF l (gfOfNat l i)
theorem iota_injective {l i i' : ℕ} (hi : i < 2 ^ d l) (hi' : i' < 2 ^ d l) (h : iota l i = iota l i') :
    i = i' :=
  gfOfNat_injective hi hi' (toF_injective (length_gfOfNat l i) (length_gfOfNat l i') h)
theorem hashVal_eq {l : ℕ} {A B : List Bool} (hA : A.length = d l) (hB : B.length = d l) (i : ℕ) :
    hashVal l A B i = fval l (toF l A * iota l i + toF l B) := by
  have h1 := length_gfMul hA (gfOfNat l i)
  have h2 := length_gfAdd h1 hB
  rw [hashVal, ← fval_toF h2, toF_gfAdd h1 hB, toF_gfMul hA (length_gfOfNat l i), iota]
section Affine
variable {K : Type*} [Field K] [Fintype K]
def affEquiv1 (x : K) : K × K ≃ K × K where
  toFun ab := (ab.1, ab.1 * x + ab.2)
  invFun uv := (uv.1, uv.2 - uv.1 * x)
  left_inv ab := by simp
  right_inv uv := by simp
def affEquiv2 (x x' : K) (h : x ≠ x') : K × K ≃ K × K where
  toFun ab := (ab.1 * x + ab.2, ab.1 * x' + ab.2)
  invFun uv := ((uv.1 - uv.2) / (x - x'), uv.1 - (uv.1 - uv.2) / (x - x') * x)
  left_inv ab := by
    have : x - x' ≠ 0 := sub_ne_zero.mpr h
    ext <;> simp <;> field_simp <;> ring
  right_inv uv := by
    have : x - x' ≠ 0 := sub_ne_zero.mpr h
    ext <;> simp <;> field_simp <;> ring
theorem coinProb_aff1 (x : K) (P : K → Prop) :
    coinProb (fun ab : K × K => P (ab.1 * x + ab.2)) = coinProb P := by
  have := coinProb_comp_equiv (affEquiv1 x) (fun uv => P uv.2)
  rw [← coinProb_snd (Ω₁ := K) P]
  exact this
theorem coinProb_aff2 (x x' : K) (h : x ≠ x') (P Q : K → Prop) :
    coinProb (fun ab : K × K => P (ab.1 * x + ab.2) ∧ Q (ab.1 * x' + ab.2)) = coinProb P * coinProb Q := by
  have := coinProb_comp_equiv (affEquiv2 x x' h) (fun uv => P uv.1 ∧ Q uv.2)
  rw [← coinProb_prod_and P Q]
  exact this
end Affine
theorem coinProb_fval_lt (l T : ℕ) (hT : T ≤ 2 ^ d l) :
    coinProb (fun y : F l => fval l y < T) = (T : ℝ) / 2 ^ d l := by
  classical
  rw [coinProb_eq, card_fval_lt l T hT, card_F]; simp
abbrev HCoin (l : ℕ) := (Fin (d l) → Fin 2) × (Fin (d l) → Fin 2)
noncomputable def hcF (l : ℕ) : HCoin l ≃ F l × F l := Equiv.prodCongr (coinF l) (coinF l)
theorem hashVal_coin (l : ℕ) (c : HCoin l) (i : ℕ) :
    hashVal l (bitsOf c.1) (bitsOf c.2) i = fval l ((hcF l c).1 * iota l i + (hcF l c).2) := by
  rw [hashVal_eq (bitsOf_length _) (bitsOf_length _)]; rfl
theorem coinProb_hash_lt (l T i : ℕ) (hT : T ≤ 2 ^ d l) :
    coinProb (fun c : HCoin l => hashVal l (bitsOf c.1) (bitsOf c.2) i < T) = (T : ℝ) / 2 ^ d l := by
  simp_rw [hashVal_coin]
  rw [coinProb_comp_equiv (hcF l) (fun ab => fval l (ab.1 * iota l i + ab.2) < T),
    coinProb_aff1 (iota l i) (fun y => fval l y < T), coinProb_fval_lt l T hT]
theorem coinProb_hash_lt2 (l T i i' : ℕ) (hT : T ≤ 2 ^ d l) (hi : i < 2 ^ d l) (hi' : i' < 2 ^ d l)
    (hne : i ≠ i') :
    coinProb (fun c : HCoin l => hashVal l (bitsOf c.1) (bitsOf c.2) i < T ∧
      hashVal l (bitsOf c.1) (bitsOf c.2) i' < T) = ((T : ℝ) / 2 ^ d l) ^ 2 := by
  simp_rw [hashVal_coin]
  rw [coinProb_comp_equiv (hcF l) (fun ab => fval l (ab.1 * iota l i + ab.2) < T ∧
      fval l (ab.1 * iota l i' + ab.2) < T),
    coinProb_aff2 (iota l i) (iota l i') (fun h => hne (iota_injective hi hi' h))
      (fun y => fval l y < T) (fun y => fval l y < T),
    coinProb_fval_lt l T hT, sq]
def Isolates (l : ℕ) (A B : List Bool) (S : Finset ℕ) (j : ℕ) : Prop :=
  (S.filter (fun i => keep l A B i j = true)).card = 1
theorem coinProb_keep (l i j : ℕ) (hj : j ≤ d l) :
    coinProb (fun c : HCoin l => keep l (bitsOf c.1) (bitsOf c.2) i j = true) = (1 / 2 : ℝ) ^ j := by
  simp only [keep, decide_eq_true_eq]
  rw [coinProb_hash_lt l _ i (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))]
  rw [div_eq_iff (by positivity)]
  push_cast
  rw [one_div_pow, ← pow_sub_mul_pow 2 hj]
  field_simp
end HypRecov.AGM
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR
theorem exists_level_isolates (l : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hSl : ∀ i ∈ S, i < 2 ^ d l)
    (h4 : 4 * S.card ≤ 2 ^ d l) :
    ∃ j ≤ d l, (3 / 16 : ℝ) ≤
      coinProb (fun c : HCoin l => Isolates l (bitsOf c.1) (bitsOf c.2) S j) := by
  classical
  set s := S.card with hs
  have hs1 : 1 ≤ s := Finset.card_pos.mpr hS
  set j := Nat.log 2 s + 2 with hj
  have hlo : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 (by omega)
  have hhi : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  have h2j : 2 ^ j = 4 * 2 ^ Nat.log 2 s := by rw [hj, pow_add]; ring
  have hjd : j ≤ d l := by
    have : 2 ^ j ≤ 2 ^ d l := by rw [h2j]; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  refine ⟨j, hjd, ?_⟩
  have key := isolate_prob (fun (c : HCoin l) i => keep l (bitsOf c.1) (bitsOf c.2) i j = true) S
    ((1 / 2 : ℝ) ^ j) (fun i _ => coinProb_keep l i j hjd) (by
      intro i hi i' hi' hne
      simp only [keep, decide_eq_true_eq]
      rw [coinProb_hash_lt2 l _ i i' (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
        (hSl i hi) (hSl i' hi') hne]
      congr 1
      rw [div_eq_iff (by positivity), one_div_pow, ← pow_sub_mul_pow 2 hjd]
      push_cast; field_simp)
  refine le_trans ?_ key
  set lam : ℝ := (s : ℝ) * (1 / 2) ^ j
  have hP : (0 : ℝ) < 2 ^ Nat.log 2 s := by positivity
  have hlameq : lam = (s : ℝ) / (4 * 2 ^ Nat.log 2 s) := by
    simp only [lam, one_div_pow]
    rw [show ((2 : ℝ) ^ j) = 4 * 2 ^ Nat.log 2 s by exact_mod_cast h2j]; ring
  have hlo' : (2 : ℝ) ^ Nat.log 2 s ≤ s := by exact_mod_cast hlo
  have hhi' : (s : ℝ) < 2 * 2 ^ Nat.log 2 s := by
    have : s < 2 * 2 ^ Nat.log 2 s := by rw [pow_succ] at hhi; omega
    exact_mod_cast this
  have h1 : (1 / 4 : ℝ) ≤ lam := by rw [hlameq, le_div_iff₀ (by positivity)]; linarith
  have h2 : lam ≤ 1 / 2 := by rw [hlameq, div_le_iff₀ (by positivity)]; linarith
  show (3 / 16 : ℝ) ≤ lam - lam ^ 2
  nlinarith
theorem coinProb_no_isolate_le (l : ℕ) (S : Finset ℕ) (hS : S.Nonempty) (hSl : ∀ i ∈ S, i < 2 ^ d l)
    (h4 : 4 * S.card ≤ 2 ^ d l) :
    coinProb (fun c : HCoin l => ∀ j ≤ d l, ¬ Isolates l (bitsOf c.1) (bitsOf c.2) S j) ≤ 13 / 16 := by
  obtain ⟨j, hj, hp⟩ := exists_level_isolates l S hS hSl h4
  calc _ ≤ coinProb (fun c : HCoin l => ¬ Isolates l (bitsOf c.1) (bitsOf c.2) S j) :=
        coinProb_mono (fun c h => h j hj)
    _ = 1 - coinProb (fun c : HCoin l => Isolates l (bitsOf c.1) (bitsOf c.2) S j) := coinProb_not _
    _ ≤ 13 / 16 := by linarith
end HypRecov.AGM

end
section
open PunctSketch Polynomial
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR
abbrev SCoin (l Bz : ℕ) := HCoin l × (Fin Bz → Fin 2)
def seedBits {l Bz : ℕ} (c : SCoin l Bz) : List Bool := bitsOf c.1.1 ++ bitsOf c.1.2 ++ bitsOf c.2
theorem seedA_seedBits {l Bz : ℕ} (c : SCoin l Bz) : seedA l (seedBits c) = bitsOf c.1.1 := by
  simp [seedA, seedBits, bitsOf_length]
theorem seedB_seedBits {l Bz : ℕ} (c : SCoin l Bz) : seedB l (seedBits c) = bitsOf c.1.2 := by
  simp [seedB, seedBits, bitsOf_length]
theorem seedZ_seedBits {l Bz : ℕ} (c : SCoin l Bz) : seedZ l (seedBits c) = natOfBits (bitsOf c.2) := by
  unfold seedZ seedBits
  rw [List.drop_left' (by simp [bitsOf_length])]
theorem seedBits_length {l Bz : ℕ} (c : SCoin l Bz) : (seedBits c).length = seedLen l Bz := by
  simp [seedBits, seedLen, bitsOf_length]; omega
variable {p : ℕ}
def supp (N : ℕ) (x : ℕ → ZMod p) : Finset ℕ := (Finset.range N).filter (fun i => x i ≠ 0)
def kept (l : ℕ) (A B : List Bool) (N : ℕ) (x : ℕ → ZMod p) (j : ℕ) : Finset ℕ :=
  (supp N x).filter (fun i => keep l A B i j = true)
theorem isolates_iff (l : ℕ) (A B : List Bool) (N : ℕ) (x : ℕ → ZMod p) (j : ℕ) :
    Isolates l A B (supp N x) j ↔ (kept l A B N x j).card = 1 := Iff.rfl
theorem sum_range_ite_eq_kept (l : ℕ) (A B : List Bool) (N : ℕ) (x : ℕ → ZMod p) (j : ℕ)
    (f : ℕ → ZMod p) (hf : ∀ i, x i = 0 → f i = 0) :
    ∑ i ∈ Finset.range N, (if keep l A B i j = true then f i else 0) = ∑ i ∈ kept l A B N x j, f i := by
  classical
  rw [kept, supp, Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro i _
  by_cases hk : keep l A B i j = true <;> by_cases hx : x i = 0 <;> simp [hk, hx, hf i]
theorem meas_eq (l N : ℕ) (s : List Bool) (x : ℕ → ZMod p) (j : ℕ) :
    meas p l N s x j =
      (∑ i ∈ kept l (seedA l s) (seedB l s) N x j, x i,
       ∑ i ∈ kept l (seedA l s) (seedB l s) N x j, x i * (i : ZMod p),
       ∑ i ∈ kept l (seedA l s) (seedB l s) N x j, x i * ((seedZ l s : ℕ) : ZMod p) ^ i) := by
  have e1 : (meas p l N s x j).1 = ∑ i ∈ Finset.range N,
      (if keep l (seedA l s) (seedB l s) i j = true then x i else 0) := by
    rw [meas, Prod.fst_sum]; apply Finset.sum_congr rfl; intro i _
    unfold coef; split_ifs <;> simp
  have e2 : (meas p l N s x j).2.1 = ∑ i ∈ Finset.range N,
      (if keep l (seedA l s) (seedB l s) i j = true then x i * (i : ZMod p) else 0) := by
    rw [meas, Prod.snd_sum, Prod.fst_sum]; apply Finset.sum_congr rfl; intro i _
    unfold coef; split_ifs <;> simp
  have e3 : (meas p l N s x j).2.2 = ∑ i ∈ Finset.range N,
      (if keep l (seedA l s) (seedB l s) i j = true then
        x i * ((seedZ l s : ℕ) : ZMod p) ^ i else 0) := by
    rw [meas, Prod.snd_sum, Prod.snd_sum]; apply Finset.sum_congr rfl; intro i _
    unfold coef; split_ifs <;> simp
  ext
  · rw [e1, sum_range_ite_eq_kept _ _ _ _ _ _ _ (fun i h => h)]
  · rw [e2, sum_range_ite_eq_kept _ _ _ _ _ _ (fun i => x i * (i : ZMod p))
      (fun i (h : x i = 0) => by simp only [h, zero_mul])]
  · rw [e3, sum_range_ite_eq_kept _ _ _ _ _ _ (fun i => x i * ((seedZ l s : ℕ) : ZMod p) ^ i)
      (fun i (h : x i = 0) => by simp only [h, zero_mul])]
variable [hp : Fact p.Prime]
theorem decLevel_meas_singleton (l N : ℕ) (hN : N ≤ p) (s : List Bool) (x : ℕ → ZMod p) (j i0 : ℕ)
    (h : kept l (seedA l s) (seedB l s) N x j = {i0}) :
    decLevel p N ((seedZ l s : ℕ) : ZMod p) (meas p l N s x j) = some (i0, x i0) := by
  have hi0 : i0 ∈ kept l (seedA l s) (seedB l s) N x j := by rw [h]; simp
  simp only [kept, supp, Finset.mem_filter, Finset.mem_range] at hi0
  have hx : x i0 ≠ 0 := hi0.1.2
  have hlt : i0 < N := hi0.1.1
  rw [meas_eq, h]
  simp only [Finset.sum_singleton]
  have hv : (x i0 * (i0 : ZMod p) * (x i0)⁻¹) = (i0 : ZMod p) := by field_simp
  have hval : ((i0 : ZMod p)).val = i0 := ZMod.val_cast_of_lt (by omega)
  unfold decLevel
  simp only [hx, if_false, hv, hval, hlt, true_and, if_true]
theorem decLevel_isolates (l N : ℕ) (hN : N ≤ p) (s : List Bool) (x : ℕ → ZMod p) (j : ℕ)
    (h : Isolates l (seedA l s) (seedB l s) (supp N x) j) :
    ∃ i0, kept l (seedA l s) (seedB l s) N x j = {i0} ∧
      decLevel p N ((seedZ l s : ℕ) : ZMod p) (meas p l N s x j) = some (i0, x i0) := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h
  exact ⟨i0, hi0, decLevel_meas_singleton l N hN s x j i0 hi0⟩
def Wrong (l N : ℕ) (x : ℕ → ZMod p) (s : List Bool) (j : ℕ) : Prop :=
  ∃ i a, decLevel p N ((seedZ l s : ℕ) : ZMod p) (meas p l N s x j) = some (i, a) ∧
    ¬ (kept l (seedA l s) (seedB l s) N x j = {i} ∧ a = x i)
noncomputable def fpPoly (l N : ℕ) (A B : List Bool) (x : ℕ → ZMod p) (j : ℕ) : (ZMod p)[X] :=
  ∑ k ∈ kept l A B N x j, C (x k) * X ^ k -
    C (∑ i ∈ kept l A B N x j, x i) *
      X ^ ((∑ i ∈ kept l A B N x j, x i * (i : ZMod p)) * (∑ i ∈ kept l A B N x j, x i)⁻¹).val
def candIdx (l N : ℕ) (A B : List Bool) (x : ℕ → ZMod p) (j : ℕ) : ℕ :=
  ((∑ i ∈ kept l A B N x j, x i * (i : ZMod p)) * (∑ i ∈ kept l A B N x j, x i)⁻¹).val
theorem wrong_imp (l N : ℕ) (hN : N ≤ p) (x : ℕ → ZMod p) (s : List Bool) (j : ℕ)
    (h : Wrong l N x s j) :
    2 ≤ (kept l (seedA l s) (seedB l s) N x j).card ∧ candIdx l N (seedA l s) (seedB l s) x j < N ∧
      (fpPoly l N (seedA l s) (seedB l s) x j).eval ((seedZ l s : ℕ) : ZMod p) = 0 := by
  obtain ⟨i, a, hd, hn⟩ := h
  set K := kept l (seedA l s) (seedB l s) N x j with hK
  rcases Nat.lt_or_ge K.card 2 with hc | hc
  · exfalso
    rcases Nat.lt_or_ge K.card 1 with hc0 | hc1
    · have : K = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [meas_eq, ← hK, this] at hd
      simp [decLevel] at hd
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp (by omega : K.card = 1)
      rw [decLevel_meas_singleton l N hN s x j i0 hi0] at hd
      simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact hn ⟨hi0, rfl⟩
  · refine ⟨hc, ?_, ?_⟩
    · rw [meas_eq, ← hK] at hd
      unfold decLevel at hd
      split_ifs at hd with h1 h2
      exact h2.1
    · rw [meas_eq, ← hK] at hd
      unfold decLevel at hd
      split_ifs at hd with h1 h2
      dsimp only at h2
      simp only [fpPoly, ← hK, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [sub_eq_zero]; exact h2.2
theorem fpPoly_ne_zero (l N : ℕ) (A B : List Bool) (x : ℕ → ZMod p) (j : ℕ)
    (hc : 2 ≤ (kept l A B N x j).card) : fpPoly l N A B x j ≠ 0 := by
  classical
  obtain ⟨k, hk, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (kept l A B N x j).card)
    (candIdx l N A B x j)
  intro h0
  have := congrArg (fun P => P.coeff k) h0
  simp only [fpPoly, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_ite_eq (kept l A B N x j) k (fun i => x i), if_pos hk] at this
  have hx : x k ≠ 0 := by
    simp only [kept, supp, Finset.mem_filter] at hk; exact hk.1.2
  rw [if_neg (by simpa [candIdx] using hne)] at this
  exact hx (by simpa using this)
theorem fpPoly_natDegree_le (l N : ℕ) (A B : List Bool) (x : ℕ → ZMod p) (j : ℕ)
    (hc : candIdx l N A B x j < N) : (fpPoly l N A B x j).natDegree ≤ N := by
  unfold fpPoly
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    simp only [kept, supp, Finset.mem_filter, Finset.mem_range] at hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by simp only [candIdx] at hc; omega)
theorem card_roots_le (P : (ZMod p)[X]) (hP : P ≠ 0) (N : ℕ) (hd : P.natDegree ≤ N) :
    (Finset.univ.filter (fun z : ZMod p => P.eval z = 0)).card ≤ N := by
  classical
  have : Finset.univ.filter (fun z : ZMod p => P.eval z = 0) ⊆ P.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter] at hz
    simp [Multiset.mem_toFinset, mem_roots hP, hz.2]
  exact (Finset.card_le_card this).trans ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hd))
theorem coinProb_z_eq_le (Bz : ℕ) (hz : p ≤ 2 ^ Bz) (r : ZMod p) :
    coinProb (fun ζ : Fin Bz → Fin 2 => ((natOfBits (bitsOf ζ) : ℕ) : ZMod p) = r) ≤ 2 / p := by
  classical
  have hp0 : 0 < p := hp.out.pos
  rw [show (fun ζ : Fin Bz → Fin 2 => ((natOfBits (bitsOf ζ) : ℕ) : ZMod p) = r)
      = (fun ζ => (fun v : ℕ => ((v : ℕ) : ZMod p) = r) (natOfBits (bitsOf ζ))) from rfl,
    coinProb_bits Bz (fun v : ℕ => ((v : ℕ) : ZMod p) = r)]
  set N := 2 ^ Bz
  have hc : ((Finset.range N).filter (fun v : ℕ => ((v : ℕ) : ZMod p) = r)).card ≤ N / p + 1 := by
    calc _ ≤ ((Finset.range N).filter (fun v => v % p = r.val)).card := by
          apply Finset.card_le_card
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
          refine ⟨hv.1, ?_⟩
          rw [← hv.2, ZMod.val_natCast]
      _ ≤ _ := card_range_mod_eq_le N p r.val hp0
  have hNc : ((N : ℕ) : ℝ) = (2 : ℝ) ^ Bz := by simp [N]
  rw [← hNc]
  have hN : (0 : ℝ) < N := by positivity
  have hmr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
  have h1 : (1 : ℝ) ≤ (N : ℝ) / p := by
    rw [le_div_iff₀ hmr]; simp only [one_mul]; exact_mod_cast hz
  rw [div_le_div_iff₀ hN hmr]
  have hc' : (((Finset.range N).filter (fun v : ℕ => ((v : ℕ) : ZMod p) = r)).card : ℝ)
      ≤ 2 * ((N : ℝ) / p) := by
    calc _ ≤ ((N / p + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by push_cast; linarith
  calc _ ≤ 2 * ((N : ℝ) / p) * p := mul_le_mul_of_nonneg_right hc' hmr.le
    _ = 2 * N := by field_simp
theorem coinProb_wrong_le (l N Bz : ℕ) (hN : N ≤ p) (hz : p ≤ 2 ^ Bz) (x : ℕ → ZMod p) (j : ℕ) :
    coinProb (fun c : SCoin l Bz => Wrong l N x (seedBits c) j) ≤ 2 * N / p := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hδ : (0 : ℝ) ≤ 2 * N / p := by positivity
  refine coinProb_prod_fiber_fst (fun (h : HCoin l) (ζ : Fin Bz → Fin 2) =>
      Wrong l N x (seedBits (h, ζ)) j) _ hδ ?_
  intro hc
  set A := bitsOf hc.1; set B := bitsOf hc.2
  by_cases hgood : 2 ≤ (kept l A B N x j).card ∧ candIdx l N A B x j < N
  · set P := fpPoly l N A B x j
    have hP := fpPoly_ne_zero l N A B x j hgood.1
    have hd := fpPoly_natDegree_le l N A B x j hgood.2
    set T := Finset.univ.filter (fun z : ZMod p => P.eval z = 0)
    calc coinProb (fun ζ : Fin Bz → Fin 2 => Wrong l N x (seedBits (hc, ζ)) j)
        ≤ coinProb (fun ζ : Fin Bz → Fin 2 => ∃ r ∈ T, ((natOfBits (bitsOf ζ) : ℕ) : ZMod p) = r) := by
          apply coinProb_mono
          intro ζ hw
          have := wrong_imp l N hN x _ j hw
          rw [seedA_seedBits, seedB_seedBits, seedZ_seedBits] at this
          exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2.2⟩, rfl⟩
      _ ≤ T.card * (2 / p) :=
          coinProb_exists_finset_le_card_mul T _ _ (fun r _ => coinProb_z_eq_le Bz hz r)
      _ ≤ N * (2 / p) := by
          gcongr; exact_mod_cast card_roots_le P hP N hd
      _ = 2 * N / p := by ring
  · rw [coinProb_eq_zero_of_forall]
    · exact hδ
    intro ζ hw
    have := wrong_imp l N hN x _ j hw
    rw [seedA_seedBits, seedB_seedBits] at this
    exact hgood ⟨this.1, this.2.1⟩
def GoodR (N : ℕ) (x : ℕ → ZMod p) (r : Option (ℕ × ZMod p)) : Prop :=
  (∀ i a, r = some (i, a) → i < N ∧ x i ≠ 0 ∧ a = x i) ∧ ((supp N x).Nonempty → r.isSome = true)
theorem sampDecode_sound (l N : ℕ) (s : List Bool) (x : ℕ → ZMod p)
    (hW : ∀ j < d l + 1, ¬ Wrong l N x s j) (i : ℕ) (a : ZMod p)
    (h : sampDecode p N l s (measRows p l N s x) = some (i, a)) : i < N ∧ x i ≠ 0 ∧ a = x i := by
  obtain ⟨r, hr, hd⟩ := List.exists_of_findSome?_eq_some h
  simp only [measRows, List.mem_map, List.mem_range] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  have hk : kept l (seedA l s) (seedB l s) N x j = {i} ∧ a = x i := by
    by_contra hc; exact hW j hj ⟨i, a, hd, hc⟩
  have hi : i ∈ kept l (seedA l s) (seedB l s) N x j := by rw [hk.1]; simp
  simp only [kept, supp, Finset.mem_filter, Finset.mem_range] at hi
  exact ⟨hi.1.1, hi.1.2, hk.2⟩
theorem sampDecode_complete (l N : ℕ) (hN : N ≤ p) (s : List Bool) (x : ℕ → ZMod p) (j : ℕ)
    (hj : j < d l + 1) (h : Isolates l (seedA l s) (seedB l s) (supp N x) j) :
    (sampDecode p N l s (measRows p l N s x)).isSome = true := by
  obtain ⟨i0, _, hd⟩ := decLevel_isolates l N hN s x j h
  rw [sampDecode, List.findSome?_isSome_iff]
  exact ⟨meas p l N s x j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by rw [hd]; rfl⟩
theorem repDecode_good (l N B : ℕ) (hN : N ≤ p) (seeds : List (List Bool)) (x : ℕ → ZMod p)
    (hW : ∀ ρ < B, ∀ j < d l + 1, ¬ Wrong l N x (seeds.getD ρ []) j)
    (hI : (supp N x).Nonempty → ∃ ρ < B, ∃ j < d l + 1,
      Isolates l (seedA l (seeds.getD ρ [])) (seedB l (seeds.getD ρ [])) (supp N x) j) :
    GoodR N x (repDecode p N l B seeds (fun ρ => measRows p l N (seeds.getD ρ []) x)) := by
  constructor
  · intro i a h
    obtain ⟨ρ, hρ, hd⟩ := List.exists_of_findSome?_eq_some h
    rw [List.mem_range] at hρ
    exact sampDecode_sound l N _ x (hW ρ hρ) i a hd
  · intro hne
    obtain ⟨ρ, hρ, j, hj, hiso⟩ := hI hne
    rw [repDecode, List.findSome?_isSome_iff]
    exact ⟨ρ, List.mem_range.mpr hρ, sampDecode_complete l N hN _ x j hj hiso⟩
theorem getD_ofFn {α : Type*} {B : ℕ} (f : Fin B → α) (dflt : α) (ρ : ℕ) (h : ρ < B) :
    (List.ofFn f).getD ρ dflt = f ⟨ρ, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
def repSeeds {l Bz B : ℕ} (ω : Fin B → SCoin l Bz) : List (List Bool) := List.ofFn fun ρ => seedBits (ω ρ)
theorem coinProb_rep_bad (l N Bz B : ℕ) (hN : N ≤ p) (h4 : 4 * N ≤ 2 ^ d l) (hz : p ≤ 2 ^ Bz)
    (x : ℕ → ZMod p) :
    coinProb (fun ω : Fin B → SCoin l Bz => ¬ GoodR N x (repDecode p N l B (repSeeds ω)
        (fun ρ => measRows p l N ((repSeeds ω).getD ρ []) x))) ≤
      (13 / 16 : ℝ) ^ B + B * ((d l + 1) * (2 * N / p)) := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  set S := supp N x
  have hSl : ∀ i ∈ S, i < 2 ^ d l := by
    intro i hi; simp only [S, supp, Finset.mem_filter, Finset.mem_range] at hi; omega
  have hS4 : 4 * S.card ≤ 2 ^ d l := by
    have : S.card ≤ N := (Finset.card_filter_le _ _).trans (by simp)
    omega
  have hsub : ∀ ω : Fin B → SCoin l Bz, ¬ GoodR N x (repDecode p N l B (repSeeds ω)
        (fun ρ => measRows p l N ((repSeeds ω).getD ρ []) x)) →
      (∃ ρ : Fin B, ∃ j ∈ Finset.range (d l + 1), Wrong l N x (seedBits (ω ρ)) j) ∨
      (S.Nonempty ∧ ∀ ρ ∈ (Finset.univ : Finset (Fin B)),
        (fun c : SCoin l Bz => ∀ j ≤ d l, ¬ Isolates l (bitsOf c.1.1) (bitsOf c.1.2) S j) (ω ρ)) := by
    intro ω hbad
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    apply hbad
    apply repDecode_good l N B hN _ x
    · intro ρ hρ j hj
      rw [repSeeds, getD_ofFn _ _ _ hρ]
      exact hc1 ⟨ρ, hρ⟩ j (Finset.mem_range.mpr hj)
    · intro hne
      obtain ⟨ρ, _, j, hj, hiso⟩ := hc2 hne
      refine ⟨ρ.1, ρ.2, j, by omega, ?_⟩
      rw [repSeeds, getD_ofFn _ _ _ ρ.2, seedA_seedBits, seedB_seedBits]
      exact hiso
  refine (coinProb_mono hsub).trans ((coinProb_or_le _ _).trans ?_)
  rw [add_comm ((13 / 16 : ℝ) ^ B)]
  apply add_le_add
  · refine (coinProb_exists_le (fun (ρ : Fin B) (ω : Fin B → SCoin l Bz) =>
      ∃ j ∈ Finset.range (d l + 1), Wrong l N x (seedBits (ω ρ)) j)).trans ?_
    calc ∑ ρ : Fin B, coinProb (fun ω : Fin B → SCoin l Bz =>
          ∃ j ∈ Finset.range (d l + 1), Wrong l N x (seedBits (ω ρ)) j)
        ≤ ∑ _ρ : Fin B, ((d l + 1) * (2 * N / p) : ℝ) := by
          apply Finset.sum_le_sum; intro ρ _
          rw [coinProb_pi_coord ρ (fun c => ∃ j ∈ Finset.range (d l + 1), Wrong l N x (seedBits c) j)]
          refine (coinProb_exists_finset_le_card_mul _ _ _
            (fun j _ => coinProb_wrong_le l N Bz hN hz x j)).trans ?_
          simp
      _ = _ := by simp
  · by_cases hne : S.Nonempty
    · refine (coinProb_mono (fun ω h => h.2)).trans ?_
      rw [coinProb_pi_forall_mem (Ω₀ := SCoin l Bz) Finset.univ
        (fun c => ∀ j ≤ d l, ¬Isolates l (bitsOf c.1.1) (bitsOf c.1.2) S j),
        Finset.card_univ, Fintype.card_fin]
      apply pow_le_pow_left₀ (coinProb_nonneg _)
      rw [coinProb_fst (fun h : HCoin l => ∀ j ≤ d l, ¬ Isolates l (bitsOf h.1) (bitsOf h.2) S j)]
      exact coinProb_no_isolate_le l S hne hSl hS4
    · rw [coinProb_eq_zero_of_forall (fun ω h => hne h.1)]; positivity
end HypRecov.AGM

end
section
namespace HypRecov.AGM
open Relation
def FR (F : List (ℕ × ℕ)) : ℕ → ℕ → Prop := EqvGen (fun x y => (x, y) ∈ F)
def ForestList (F : List (ℕ × ℕ)) : Prop := ∀ k (h : k < F.length), ¬ FR (F.take k) F[k].1 F[k].2
def IsSpanningForest (G : ℕ → ℕ → Prop) (U : List ℕ) (F : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ F, G e.1 e.2) ∧ (∀ u ∈ U, ∀ v ∈ U, (FR F u v ↔ EqvGen G u v)) ∧ ForestList F
def GoodQ (G : ℕ → ℕ → Prop) (C : List ℕ) (r : Option (ℕ × ℕ)) : Prop :=
  (∀ e, r = some e → G e.1 e.2 ∧ (e.1 ∈ C ↔ e.2 ∉ C)) ∧
    ((∃ a b, G a b ∧ a ∈ C ∧ b ∉ C) → r.isSome = true)
theorem find_relabel (st : List (ℕ × ℕ)) (a b u : ℕ) :
    (relabel st a b).find? (fun q => q.1 == u) =
      (st.find? (fun q => q.1 == u)).map (fun q => (q.1, if q.2 = b then a else q.2)) := by
  unfold relabel; rw [List.find?_map]; rfl
theorem fst_relabel (st : List (ℕ × ℕ)) (a b : ℕ) : (relabel st a b).map Prod.fst = st.map Prod.fst := by
  simp [relabel]
theorem length_relabel (st : List (ℕ × ℕ)) (a b : ℕ) : (relabel st a b).length = st.length := by
  simp [relabel]
theorem find_isSome_of_mem {st : List (ℕ × ℕ)} {u : ℕ} (hu : u ∈ st.map Prod.fst) :
    (st.find? (fun q => q.1 == u)).isSome = true := by
  rw [List.find?_isSome]
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  exact ⟨q, hq, by simp⟩
theorem labOf_relabel (st : List (ℕ × ℕ)) (a b u : ℕ) (hu : u ∈ st.map Prod.fst) :
    labOf (relabel st a b) u = if labOf st u = b then a else labOf st u := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (find_isSome_of_mem hu)
  have h2 := find_relabel st a b u
  rw [hq] at h2
  simp only [labOf, h2, hq, Option.map_some]
theorem labOf_eq_of_mem {st : List (ℕ × ℕ)} (hnd : (st.map Prod.fst).Nodup) {q : ℕ × ℕ}
    (hq : q ∈ st) : labOf st q.1 = q.2 := by
  have hs := find_isSome_of_mem (List.mem_map_of_mem (f := Prod.fst) hq)
  obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hs
  have h1 := List.mem_of_find?_eq_some hq'
  have h2 := List.find?_some hq'
  simp only [beq_iff_eq] at h2
  have : q' = q := List.inj_on_of_nodup_map hnd h1 hq h2
  subst this
  simp [labOf, hq']
theorem labOf_mem_snd {st : List (ℕ × ℕ)} {u : ℕ} (hu : u ∈ st.map Prod.fst) :
    labOf st u ∈ st.map Prod.snd := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (find_isSome_of_mem hu)
  have h1 := List.mem_of_find?_eq_some hq
  simp only [labOf, hq]
  exact List.mem_map_of_mem h1
theorem mem_part {st : List (ℕ × ℕ)} (hnd : (st.map Prod.fst).Nodup) (c w : ℕ) :
    w ∈ (st.filter (fun q => q.2 = c)).map Prod.fst ↔ w ∈ st.map Prod.fst ∧ labOf st w = c := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    rw [List.mem_filter] at hq
    exact ⟨List.mem_map_of_mem hq.1, by rw [labOf_eq_of_mem hnd hq.1]; simpa using hq.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
    rw [labOf_eq_of_mem hnd hq] at h2
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hq, by simpa using h2⟩)
theorem part_mem_parts {st : List (ℕ × ℕ)} {v : ℕ} (hv : v ∈ st.map Prod.fst) :
    (st.filter (fun q => q.2 = labOf st v)).map Prod.fst ∈ parts st := by
  unfold parts
  exact List.mem_map.mpr ⟨labOf st v, List.mem_dedup.mpr (labOf_mem_snd hv), rfl⟩
theorem labOf_initSt (U : List ℕ) (u : ℕ) : labOf (initSt U).1 u = u := by
  unfold labOf initSt
  split
  · rename_i q hq
    have h1 := List.mem_of_find?_eq_some hq
    have h2 := List.find?_some hq
    simp only [beq_iff_eq] at h2
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp h1
    simpa using h2
  · rfl
theorem FR_mono {F F' : List (ℕ × ℕ)} (h : ∀ e ∈ F, e ∈ F') {u v : ℕ} (hr : FR F u v) : FR F' u v :=
  EqvGen.mono (r := fun x y => (x, y) ∈ F) (p := fun x y => (x, y) ∈ F')
    (fun x y (hxy : (x, y) ∈ F) => h _ hxy) u v hr
theorem FR_nil {u v : ℕ} (h : FR [] u v) : u = v := by
  induction h with
  | rel x y hxy => simp at hxy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
theorem FR_to_G {G : ℕ → ℕ → Prop} {F : List (ℕ × ℕ)} (h : ∀ e ∈ F, G e.1 e.2) {u v : ℕ}
    (hr : FR F u v) : EqvGen G u v :=
  EqvGen.mono (r := fun x y => (x, y) ∈ F) (p := G) (fun x y (hxy : (x, y) ∈ F) => h (x, y) hxy) u v hr
theorem GR_mem {G : ℕ → ℕ → Prop} {U : List ℕ} (hG : ∀ u v, G u v → u ∈ U ∧ v ∈ U) {u v : ℕ}
    (h : EqvGen G u v) : u = v ∨ (u ∈ U ∧ v ∈ U) := by
  induction h with
  | rel x y hxy => exact Or.inr (hG x y hxy)
  | refl => exact Or.inl rfl
  | symm x y _ ih => rcases ih with h | h; exact Or.inl h.symm; exact Or.inr ⟨h.2, h.1⟩
  | trans x y z _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr h2
    · subst h2; exact Or.inr h1
    · exact Or.inr ⟨h1.1, h2.2⟩
theorem exists_cross {G : ℕ → ℕ → Prop} (hsym : ∀ a b, G a b → G b a) (P : ℕ → Prop) {u v : ℕ}
    (h : EqvGen G u v) (hv : P v) (hu : ¬ P u) : ∃ a b, G a b ∧ P a ∧ ¬ P b := by
  by_contra hc
  push Not at hc
  have hcl : ∀ x y, EqvGen G x y → (P x ↔ P y) := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact ⟨hc a b hab, hc b a (hsym a b hab)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hu ((hcl u v h).mpr hv)
structure Inv (U : List ℕ) (G : ℕ → ℕ → Prop) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop where
  fst : s.1.map Prod.fst = U
  edges : ∀ e ∈ s.2, G e.1 e.2
  fr_lab : ∀ u v, FR s.2 u v → labOf s.1 u = labOf s.1 v
  lab_fr : ∀ u ∈ U, ∀ v ∈ U, labOf s.1 u = labOf s.1 v → FR s.2 u v
  forest : ForestList s.2
variable {U : List ℕ} {G : ℕ → ℕ → Prop}
theorem inv_init : Inv U G (initSt U) := by
  refine ⟨by simp [initSt, Function.comp_def], by simp [initSt], ?_, ?_, ?_⟩
  · intro u v h; rw [FR_nil h]
  · intro u _ v _ h
    rw [labOf_initSt, labOf_initSt] at h; subst h; exact EqvGen.refl _
  · intro k h; simp [initSt] at h
theorem addEdge_inv (hG : ∀ u v, G u v → u ∈ U ∧ v ∈ U) {s : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hs : Inv U G s) {e : ℕ × ℕ} (he : G e.1 e.2) : Inv U G (addEdge s e) := by
  unfold addEdge
  split_ifs with hab
  · exact hs
  set a := labOf s.1 e.1
  set b := labOf s.1 e.2
  have hmem : ∀ u ∈ U, u ∈ s.1.map Prod.fst := by intro u hu; rw [hs.fst]; exact hu
  have hlab : ∀ u ∈ U, labOf (relabel s.1 a b) u = if labOf s.1 u = b then a else labOf s.1 u :=
    fun u hu => labOf_relabel _ _ _ _ (hmem u hu)
  have he1 := (hG _ _ he).1
  have he2 := (hG _ _ he).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only; rw [fst_relabel, hs.fst]
  · intro e' he'
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with h | rfl
    · exact hs.edges e' h
    · exact he
  · intro u v h
    simp only at h ⊢
    induction h with
    | rel x y hxy =>
      simp only [List.mem_append, List.mem_singleton] at hxy
      rcases hxy with h | h
      · have hx := (hG _ _ (hs.edges _ h)).1
        have hy := (hG _ _ (hs.edges _ h)).2
        rw [hlab x hx, hlab y hy, hs.fr_lab x y (EqvGen.rel _ _ h)]
      · have h1 : x = e.1 := by rw [← h]
        have h2 : y = e.2 := by rw [← h]
        subst h1 h2
        rw [hlab _ he1, hlab _ he2, if_neg hab, if_pos rfl]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro u hu v hv h
    simp only at h ⊢
    have hmono : ∀ x y, FR s.2 x y → FR (s.2 ++ [e]) x y :=
      fun x y => FR_mono (fun e' h' => List.mem_append_left _ h')
    have hedge : FR (s.2 ++ [e]) e.1 e.2 := EqvGen.rel _ _ (by simp)
    rw [hlab u hu, hlab v hv] at h
    by_cases hub : labOf s.1 u = b <;> by_cases hvb : labOf s.1 v = b <;>
      simp only [hub, hvb, if_true, if_false] at h
    · exact hmono _ _ (hs.lab_fr u hu v hv (hub.trans hvb.symm))
    ·
      have h1 := hmono _ _ (hs.lab_fr u hu e.2 he2 hub)
      have h2 := hmono _ _ (hs.lab_fr v hv e.1 he1 h.symm)
      exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ (EqvGen.symm _ _ hedge) (EqvGen.symm _ _ h2))
    · have h1 := hmono _ _ (hs.lab_fr u hu e.1 he1 h)
      have h2 := hmono _ _ (hs.lab_fr v hv e.2 he2 hvb)
      exact EqvGen.trans _ _ _ h1 (EqvGen.trans _ _ _ hedge (EqvGen.symm _ _ h2))
    · exact hmono _ _ (hs.lab_fr u hu v hv h)
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    simp only
    rcases Nat.lt_or_ge k s.2.length with hk' | hk'
    · rw [List.take_append_of_le_length hk'.le, List.getElem_append_left hk']
      exact hs.forest k hk'
    · have : k = s.2.length := by omega
      subst this
      rw [List.take_left' rfl, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      intro hfr
      exact hab (hs.fr_lab _ _ hfr)
theorem addEdges_inv (hG : ∀ u v, G u v → u ∈ U ∧ v ∈ U) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, G e.1 e.2) {s : List (ℕ × ℕ) × List (ℕ × ℕ)} (hs : Inv U G s) :
    Inv U G (es.foldl addEdge s) := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih =>
    exact ih (fun e' h => hes e' (List.mem_cons_of_mem _ h))
      (addEdge_inv hG hs (hes e (List.mem_cons_self)))
theorem addEdge_lab_mono {s : List (ℕ × ℕ) × List (ℕ × ℕ)} (hs : s.1.map Prod.fst = U) (e : ℕ × ℕ)
    {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (h : labOf s.1 u = labOf s.1 v) :
    labOf (addEdge s e).1 u = labOf (addEdge s e).1 v := by
  unfold addEdge
  split_ifs
  · exact h
  · simp only
    rw [labOf_relabel _ _ _ _ (hs ▸ hu), labOf_relabel _ _ _ _ (hs ▸ hv), h]
theorem addEdge_fst (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (addEdge s e).1.map Prod.fst = s.1.map Prod.fst := by
  unfold addEdge; split_ifs
  · rfl
  · exact fst_relabel _ _ _
theorem addEdges_fst (es : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    (es.foldl addEdge s).1.map Prod.fst = s.1.map Prod.fst := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, ih, addEdge_fst]
theorem addEdges_lab_mono (es : List (ℕ × ℕ)) {s : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hs : s.1.map Prod.fst = U) {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U)
    (h : labOf s.1 u = labOf s.1 v) : labOf (es.foldl addEdge s).1 u = labOf (es.foldl addEdge s).1 v := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    exact ih ((addEdge_fst s e).trans hs) (addEdge_lab_mono hs e hu hv h)
theorem addEdges_joins (es : List (ℕ × ℕ)) {s : List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hs : s.1.map Prod.fst = U) (hes : ∀ e ∈ es, e.1 ∈ U ∧ e.2 ∈ U) {e : ℕ × ℕ} (he : e ∈ es) :
    labOf (es.foldl addEdge s).1 e.1 = labOf (es.foldl addEdge s).1 e.2 := by
  induction es generalizing s with
  | nil => simp at he
  | cons e' es ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp he with rfl | h
    · apply addEdges_lab_mono es ((addEdge_fst s _).trans hs) (hes _ List.mem_cons_self).1
        (hes _ List.mem_cons_self).2
      unfold addEdge
      split_ifs with hab
      · exact hab
      · simp only
        have h1 := (hes _ List.mem_cons_self).1
        have h2 := (hes _ List.mem_cons_self).2
        rw [labOf_relabel _ _ _ _ (hs ▸ h1), labOf_relabel _ _ _ _ (hs ▸ h2), if_neg hab, if_pos rfl]
    · exact ih ((addEdge_fst s e').trans hs) (fun e'' h' => hes e'' (List.mem_cons_of_mem _ h')) h
theorem addEdge_length_le (s : List (ℕ × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (addEdge s e).2.length ≤ s.2.length + 1 := by
  unfold addEdge; split_ifs <;> simp
theorem addEdges_length_le (es : List (ℕ × ℕ)) (s : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    (es.foldl addEdge s).2.length ≤ s.2.length + es.length := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons]
    have := ih (addEdge s e); have := addEdge_length_le s e
    simp only [List.length_cons]; omega
end HypRecov.AGM

end
section
namespace HypRecov.AGM
open Relation
variable {U : List ℕ} {G : ℕ → ℕ → Prop}
def partFS (U : List ℕ) (st : List (ℕ × ℕ)) (v : ℕ) : Finset ℕ :=
  U.toFinset.filter (fun w => labOf st w = labOf st v)
def SizeInv (U : List ℕ) (G : ℕ → ℕ → Prop) (φ : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  ∀ v ∈ U, (∀ u, EqvGen G u v → labOf st u = labOf st v) ∨ 2 ^ φ ≤ (partFS U st v).card
theorem phase_step (hU : U.Nodup) (hG : ∀ u v, G u v → u ∈ U ∧ v ∈ U) (hsym : ∀ a b, G a b → G b a)
    {s : List (ℕ × ℕ) × List (ℕ × ℕ)} (hs : Inv U G s) (q : List ℕ → Option (ℕ × ℕ))
    (hq : ∀ C ∈ parts s.1, GoodQ G C (q C)) (φ : ℕ) (hsz : SizeInv U G φ s.1) :
    Inv U G (phase q s) ∧ SizeInv U G (φ + 1) (phase q s).1 := by
  classical
  set es := (parts s.1).filterMap q with hes_def
  have hes : ∀ e ∈ es, G e.1 e.2 := by
    intro e he
    obtain ⟨C, hC, hqC⟩ := List.mem_filterMap.mp he
    exact ((hq C hC).1 e hqC).1
  have hesU : ∀ e ∈ es, e.1 ∈ U ∧ e.2 ∈ U := fun e he => hG _ _ (hes e he)
  have hph : phase q s = es.foldl addEdge s := rfl
  rw [hph]
  refine ⟨addEdges_inv hG es hes hs, ?_⟩
  have hfst := hs.fst
  have hnd : (s.1.map Prod.fst).Nodup := hfst ▸ hU
  have hmono : ∀ u ∈ U, ∀ v ∈ U, labOf s.1 u = labOf s.1 v →
      labOf (es.foldl addEdge s).1 u = labOf (es.foldl addEdge s).1 v :=
    fun u hu v hv h => addEdges_lab_mono es hfst hu hv h
  have hleft : ∀ v ∈ U, (∀ u, EqvGen G u v → labOf s.1 u = labOf s.1 v) →
      ∀ u, EqvGen G u v → labOf (es.foldl addEdge s).1 u = labOf (es.foldl addEdge s).1 v := by
    intro v hv hc u hu
    rcases GR_mem hG hu with rfl | ⟨huU, _⟩
    · rfl
    · exact hmono u huU v hv (hc u hu)
  intro v hv
  by_cases hc : ∀ u, EqvGen G u v → labOf s.1 u = labOf s.1 v
  · exact Or.inl (hleft v hv hc)
  right
  have hvbig : 2 ^ φ ≤ (partFS U s.1 v).card := by
    rcases hsz v hv with h | h
    · exact absurd h hc
    · exact h
  push Not at hc
  obtain ⟨u, hu, hne⟩ := hc
  obtain ⟨a, b, hab, ha, hb⟩ :=
    exists_cross hsym (fun w => labOf s.1 w = labOf s.1 v) hu rfl hne
  set C := (s.1.filter (fun q => q.2 = labOf s.1 v)).map Prod.fst with hC_def
  have hC : C ∈ parts s.1 := part_mem_parts (hfst ▸ hv)
  have hmemC : ∀ w, w ∈ C ↔ w ∈ U ∧ labOf s.1 w = labOf s.1 v := by
    intro w; rw [hC_def, mem_part hnd, hfst]
  have hsome := (hq C hC).2 ⟨a, b, hab, (hmemC a).2 ⟨(hG a b hab).1, ha⟩,
    fun h => hb ((hmemC b).1 h).2⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hGe, hx⟩ := (hq C hC).1 e he
  have heEs : e ∈ es := List.mem_filterMap.mpr ⟨C, hC, he⟩
  have hj := addEdges_joins es hfst hesU heEs
  obtain ⟨x, y, hxC, hyC, hGxy, hjxy⟩ : ∃ x y, x ∈ C ∧ y ∉ C ∧ G x y ∧
      labOf (es.foldl addEdge s).1 x = labOf (es.foldl addEdge s).1 y := by
    by_cases h1 : e.1 ∈ C
    · exact ⟨e.1, e.2, h1, hx.mp h1, hGe, hj⟩
    · have h2 : e.2 ∈ C := by by_contra h2; exact h1 (hx.mpr h2)
      exact ⟨e.2, e.1, h2, h1, hsym _ _ hGe, hj.symm⟩
  have hxU := ((hmemC x).1 hxC)
  have hyU := (hG x y hGxy).2
  have hyl : labOf s.1 y ≠ labOf s.1 v := fun h => hyC ((hmemC y).2 ⟨hyU, h⟩)
  have hybig : 2 ^ φ ≤ (partFS U s.1 y).card := by
    rcases hsz y hyU with h | h
    · exfalso
      have hxv : EqvGen G x v := FR_to_G hs.edges (hs.lab_fr x hxU.1 v hv hxU.2)
      have hvy : EqvGen G v y := EqvGen.trans _ _ _ (EqvGen.symm _ _ hxv) (EqvGen.rel _ _ hGxy)
      exact hyl (h v hvy).symm
    · exact h
  have hdisj : Disjoint (partFS U s.1 v) (partFS U s.1 y) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [partFS, Finset.mem_filter] at hw1 hw2
    exact hyl (hw2.2.symm.trans hw1.2)
  have hsub : partFS U s.1 v ∪ partFS U s.1 y ⊆ partFS U (es.foldl addEdge s).1 v := by
    intro w hw
    simp only [partFS, Finset.mem_union, Finset.mem_filter, List.mem_toFinset] at hw ⊢
    rcases hw with ⟨hwU, hw⟩ | ⟨hwU, hw⟩
    · exact ⟨hwU, hmono w hwU v hv hw⟩
    · refine ⟨hwU, ?_⟩
      rw [hmono w hwU y hyU hw, ← hjxy]
      exact hmono x hxU.1 v hv hxU.2
  calc 2 ^ (φ + 1) = 2 ^ φ + 2 ^ φ := by ring
    _ ≤ (partFS U s.1 v).card + (partFS U s.1 y).card := add_le_add hvbig hybig
    _ = (partFS U s.1 v ∪ partFS U s.1 y).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub
theorem boruvka_zero (U : List ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) : boruvka U 0 q = initSt U := rfl
theorem boruvka_succ (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) :
    boruvka U (L + 1) q = phase (q L) (boruvka U L q) := by
  simp [boruvka, List.range_succ, List.foldl_append]
theorem boruvka_inv (hU : U.Nodup) (hG : ∀ u v, G u v → u ∈ U ∧ v ∈ U)
    (hsym : ∀ a b, G a b → G b a) (q : ℕ → List ℕ → Option (ℕ × ℕ)) (L : ℕ)
    (hq : ∀ φ < L, ∀ C ∈ parts (boruvka U φ q).1, GoodQ G C (q φ C)) :
    Inv U G (boruvka U L q) ∧ SizeInv U G L (boruvka U L q).1 := by
  induction L with
  | zero =>
    refine ⟨inv_init, ?_⟩
    intro v hv; right
    rw [boruvka_zero, pow_zero, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨v, by simp [partFS, hv]⟩
  | succ L ih =>
    obtain ⟨h1, h2⟩ := ih (fun φ hφ => hq φ (by omega))
    rw [boruvka_succ]
    exact phase_step hU hG hsym h1 (q L) (hq L (by omega)) L h2
theorem boruvka_spanning (hU : U.Nodup) (hG : ∀ u v, G u v → u ∈ U ∧ v ∈ U)
    (hsym : ∀ a b, G a b → G b a) (q : ℕ → List ℕ → Option (ℕ × ℕ)) (L : ℕ)
    (hL : U.length < 2 ^ L)
    (hq : ∀ φ < L, ∀ C ∈ parts (boruvka U φ q).1, GoodQ G C (q φ C)) :
    IsSpanningForest G U (boruvka U L q).2 := by
  obtain ⟨hinv, hsz⟩ := boruvka_inv hU hG hsym q L hq
  have hcomp : ∀ v ∈ U, ∀ u, EqvGen G u v → labOf (boruvka U L q).1 u = labOf (boruvka U L q).1 v := by
    intro v hv
    rcases hsz v hv with h | h
    · exact h
    · exfalso
      have : (partFS U (boruvka U L q).1 v).card ≤ U.length :=
        (Finset.card_filter_le _ _).trans (List.toFinset_card_le U)
      omega
  refine ⟨hinv.edges, fun u hu v hv => ⟨FR_to_G hinv.edges, fun h => ?_⟩, hinv.forest⟩
  exact hinv.lab_fr u hu v hv (hcomp v hv u h)
theorem parts_length_le (st : List (ℕ × ℕ)) : (parts st).length ≤ st.length := by
  unfold parts
  rw [List.length_map]
  exact (List.dedup_sublist _).length_le.trans (by simp)
theorem boruvka_fst (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) :
    (boruvka U L q).1.map Prod.fst = U := by
  induction L with
  | zero => simp [boruvka_zero, initSt, Function.comp_def]
  | succ L ih => rw [boruvka_succ, phase, addEdges_fst, ih]
theorem boruvka_length_le (U : List ℕ) (L : ℕ) (q : ℕ → List ℕ → Option (ℕ × ℕ)) :
    (boruvka U L q).2.length ≤ L * U.length := by
  induction L with
  | zero => simp [boruvka_zero, initSt]
  | succ L ih =>
    rw [boruvka_succ, phase]
    refine (addEdges_length_le _ _).trans ?_
    have h1 := List.length_filterMap_le (q L) (parts (boruvka U L q).1)
    have h2 := parts_length_le (boruvka U L q).1
    have h3 : (boruvka U L q).1.length = U.length := by
      have := congrArg List.length (boruvka_fst U L q)
      rwa [List.length_map] at this
    rw [Nat.succ_mul]; omega
end HypRecov.AGM

end
section
open PunctSketch
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR Relation
variable {p : ℕ}
def sAdj (U : List ℕ) (W : ℕ → ℕ → ZMod p) (u v : ℕ) : Prop :=
  u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ W (min u v) (max u v) ≠ 0
theorem sAdj_symm (U : List ℕ) (W : ℕ → ℕ → ZMod p) (u v : ℕ) (h : sAdj U W u v) : sAdj U W v u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h2, h1, Ne.symm h3, by rwa [min_comm, max_comm]⟩
def xC (n : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (C : List ℕ) (i : ℕ) : ZMod p :=
  ((U.filter (fun u => C.contains u)).map (fun v => inc n U W v i)).sum
theorem sum_ite_eq_nodup {M : Type*} [AddCommMonoid M] (l : List ℕ) (hl : l.Nodup) (a : ℕ) (c : M) :
    (l.map (fun v => if v = a then c else 0)).sum = if a ∈ l then c else 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
    by_cases hv : v = a
    · subst hv; simp [hl.1]
    · by_cases ha : a ∈ l <;> simp [hv, ha, Ne.symm hv]
theorem xC_eq (n : ℕ) (U : List ℕ) (hU : U.Nodup) (W : ℕ → ℕ → ZMod p) (C : List ℕ) (i : ℕ) :
    xC n U W C i = if i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U then
      (if i / n ∈ C then W (i / n) (i % n) else 0) - (if i % n ∈ C then W (i / n) (i % n) else 0)
      else 0 := by
  unfold xC inc
  set l := U.filter (fun u => C.contains u)
  have hl : l.Nodup := hU.filter _
  have hmem : ∀ a ∈ U, (a ∈ l ↔ a ∈ C) := by
    intro a ha; simp [l, ha]
  by_cases hc : i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U
  · rw [if_pos hc]
    simp only [hc, and_self, if_true]
    have hab : i / n ≠ i % n := hc.1.ne
    have : ∀ v, (if v = i / n then W (i / n) (i % n) else if v = i % n then -W (i / n) (i % n) else 0)
        = (if v = i / n then W (i / n) (i % n) else 0) + (if v = i % n then -W (i / n) (i % n) else 0) := by
      intro v; by_cases h1 : v = i / n
      · subst h1; simp [hab]
      · simp [h1]
    simp_rw [this]
    rw [List.sum_map_add, sum_ite_eq_nodup l hl, sum_ite_eq_nodup l hl]
    have h1 := hmem _ hc.2.1
    have h2 := hmem _ hc.2.2
    by_cases a1 : i / n ∈ C <;> by_cases a2 : i % n ∈ C <;> simp [h1, h2, a1, a2, sub_eq_add_neg]
  · rw [if_neg hc]; simp [hc]
theorem xC_ne_zero_iff (n : ℕ) (U : List ℕ) (hU : U.Nodup) (W : ℕ → ℕ → ZMod p) (C : List ℕ) (i : ℕ) :
    xC n U W C i ≠ 0 ↔ (i / n < i % n ∧ i / n ∈ U ∧ i % n ∈ U) ∧ W (i / n) (i % n) ≠ 0 ∧
      (i / n ∈ C ↔ i % n ∉ C) := by
  rw [xC_eq n U hU]
  split_ifs with hc h1 h2 h2
  · simp [hc, h1, h2]
  · simp [hc, h1, h2]
  · simp [hc, h1, h2]
  · simp [hc, h1, h2]
  · simp [hc]
theorem goodQ_of_goodR [Fact p.Prime] (n : ℕ) (U : List ℕ) (hU : U.Nodup) (hUn : ∀ u ∈ U, u < n)
    (W : ℕ → ℕ → ZMod p) (C : List ℕ) (r : Option (ℕ × ZMod p))
    (hr : GoodR (n * n) (xC n U W C) r) :
    GoodQ (sAdj U W) C (r.map (fun r => (r.1 / n, r.1 % n))) := by
  constructor
  · intro e he
    obtain ⟨⟨i, a⟩, hra, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨_, hx, _⟩ := hr.1 i a hra
    rw [xC_ne_zero_iff n U hU] at hx
    obtain ⟨⟨hlt, hu, hv⟩, hW, hC⟩ := hx
    refine ⟨⟨hu, hv, hlt.ne, ?_⟩, hC⟩
    rwa [min_eq_left hlt.le, max_eq_right hlt.le]
  · rintro ⟨a, b, ⟨ha, hb, hab, hW⟩, haC, hbC⟩
    rw [Option.isSome_map]
    apply hr.2
    have hn : 0 < n := by have := hUn a ha; omega
    have key : ∀ lo hi, lo < hi → lo ∈ U → hi ∈ U → W lo hi ≠ 0 → (lo ∈ C ↔ hi ∉ C) →
        (supp (n * n) (xC n U W C)).Nonempty := by
      intro lo hi hlh hloU hhiU hW' hC'
      have hhi := hUn hi hhiU
      have hlo := hUn lo hloU
      have hdiv : (lo * n + hi) / n = lo := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hhi, zero_add]
      have hmod : (lo * n + hi) % n = hi := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhi]
      refine ⟨lo * n + hi, ?_⟩
      simp only [supp, Finset.mem_filter, Finset.mem_range]
      refine ⟨by nlinarith, ?_⟩
      rw [xC_ne_zero_iff n U hU, hdiv, hmod]
      exact ⟨⟨hlh, hloU, hhiU⟩, hW', hC'⟩
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at hW
      exact key a b h ha hb hW (by tauto)
    · rw [min_eq_right h.le, max_eq_left h.le] at hW
      exact key b a h hb ha hW (by tauto)
theorem getD_map_range' {α : Type*} (n i : ℕ) (f : ℕ → α) (dflt : α) (h : i < n) :
    ((List.range n).map f).getD i dflt = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
theorem regAt_vertexRegs (p n l L B : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p)
    (seeds : List (List (List Bool))) (a φ ρ j : ℕ) (hφ : φ < L) (hρ : ρ < B) (hj : j < d l + 1) :
    regAt (vertexRegs p n l L B U W seeds a) φ ρ j = meas p l (n * n) (seedAt seeds φ ρ) (inc n U W a) j := by
  unfold regAt vertexRegs measRows
  rw [getD_map_range' _ _ _ _ hφ, getD_map_range' _ _ _ _ hρ, getD_map_range' _ _ _ _ hj]
theorem meas_add (l N : ℕ) (s : List Bool) (x y : ℕ → ZMod p) (j : ℕ) :
    meas p l N s (fun i => x i + y i) j = meas p l N s x j + meas p l N s y j := by
  unfold meas; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; rw [add_smul]
theorem meas_zero (l N : ℕ) (s : List Bool) (j : ℕ) : meas p l N s (fun _ => 0) j = 0 := by
  unfold meas; simp
theorem meas_list_sum (l N : ℕ) (s : List Bool) (V : List ℕ) (f : ℕ → ℕ → ZMod p) (j : ℕ) :
    (V.map (fun v => meas p l N s (f v) j)).sum = meas p l N s (fun i => (V.map (fun v => f v i)).sum) j := by
  induction V with
  | nil => simp [meas_zero]
  | cons v V ih => simp only [List.map_cons, List.sum_cons]; rw [ih, ← meas_add]
theorem zip_map_filter {α β γ : Type*} (V : List ℕ) (f : ℕ → α) (P : ℕ → Bool) (g : α → β)
    (_ : γ = γ) :
    ((V.zip (V.map f)).filter (fun q => P q.1)).map (fun q => g q.2) = (V.filter P).map (fun v => g (f v)) := by
  induction V with
  | nil => simp
  | cons v V ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    split_ifs <;> simp [ih]
theorem compRows_eq (p n l L B : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p)
    (seeds : List (List (List Bool))) (C : List ℕ) (φ ρ : ℕ) (hφ : φ < L) (hρ : ρ < B) :
    compRows p l U (U.map (vertexRegs p n l L B U W seeds)) C φ ρ =
      measRows p l (n * n) (seedAt seeds φ ρ) (xC n U W C) := by
  unfold compRows measRows
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [zip_map_filter U _ (fun u => C.contains u) (fun r => regAt r φ ρ j) (rfl : ℕ = ℕ)]
  rw [List.map_congr_left (fun u _ => regAt_vertexRegs p n l L B U W seeds u φ ρ j hφ hρ hj)]
  rw [meas_list_sum]
  rfl
def forestSeeds {l Bz L B : ℕ} (ω : Fin L → Fin B → SCoin l Bz) : List (List (List Bool)) :=
  List.ofFn fun φ => repSeeds (ω φ)
def phaseQuery (p n l B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (c : Fin B → SCoin l Bz)
    (C : List ℕ) : Option (ℕ × ℕ) :=
  (repDecode p (n * n) l B (repSeeds c)
    (fun ρ => measRows p l (n * n) ((repSeeds c).getD ρ []) (xC n U W C))).map
      (fun r => (r.1 / n, r.1 % n))
theorem findSome_congr {α β : Type*} (l : List α) (f g : α → Option β) (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
theorem compQuery_eq (p n l L B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p)
    (ω : Fin L → Fin B → SCoin l Bz) (φ : ℕ) (hφ : φ < L) (C : List ℕ) :
    compQuery p n l B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω))) φ C =
      phaseQuery p n l B Bz U W (ω ⟨φ, hφ⟩) C := by
  unfold compQuery phaseQuery
  have hs : (forestSeeds ω).getD φ [] = repSeeds (ω ⟨φ, hφ⟩) := getD_ofFn _ _ _ hφ
  rw [hs]
  congr 1
  unfold repDecode
  apply findSome_congr
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [compRows_eq p n l L B U W _ C φ ρ hφ hρ, seedAt, hs]
def qOf (p n l L B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (ω : Fin L → Fin B → SCoin l Bz)
    (φ : ℕ) : List ℕ → Option (ℕ × ℕ) :=
  if h : φ < L then phaseQuery p n l B Bz U W (ω ⟨φ, h⟩) else fun _ => none
theorem boruvka_congr (U : List ℕ) (φ : ℕ) (q q' : ℕ → List ℕ → Option (ℕ × ℕ))
    (h : ∀ ψ < φ, q ψ = q' ψ) : boruvka U φ q = boruvka U φ q' := by
  induction φ with
  | zero => rfl
  | succ φ ih =>
    rw [boruvka_succ, boruvka_succ, ih (fun ψ hψ => h ψ (by omega)), h φ (by omega)]
theorem forestDecode_eq (p n l L B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p)
    (ω : Fin L → Fin B → SCoin l Bz) :
    forestDecode p n l L B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω))) =
      (boruvka U L (qOf p n l L B Bz U W ω)).2 := by
  unfold forestDecode
  rw [boruvka_congr U L _ _ (fun ψ hψ => ?_)]
  funext C
  rw [compQuery_eq p n l L B Bz U W ω ψ hψ C, qOf, dif_pos hψ]
theorem parts_sub (st : List (ℕ × ℕ)) (C : List ℕ) (hC : C ∈ parts st) :
    ∀ v ∈ C, v ∈ st.map Prod.fst := by
  unfold parts at hC
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hC
  intro v hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  exact List.mem_map_of_mem (List.mem_filter.mp hq).1
def PhaseBad [Fact p.Prime] (n l B Bz : ℕ) (U : List ℕ) (W : ℕ → ℕ → ZMod p) (Ps : List (List ℕ))
    (c : Fin B → SCoin l Bz) : Prop :=
  ∃ C ∈ Ps.take U.length, ¬ GoodR (n * n) (xC n U W C) (repDecode p (n * n) l B (repSeeds c)
    (fun ρ => measRows p l (n * n) ((repSeeds c).getD ρ []) (xC n U W C)))
theorem forest_bad_le [hp : Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (hUn : ∀ u ∈ U, u < n) (W : ℕ → ℕ → ZMod p) (hN : n * n ≤ p) (h4 : 4 * (n * n) ≤ 2 ^ d l)
    (hz : p ≤ 2 ^ Bz) (hL : U.length < 2 ^ L) :
    coinProb (fun ω : Fin L → Fin B → SCoin l Bz =>
      ¬ IsSpanningForest (sAdj U W) U
        (forestDecode p n l L B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω))))) ≤
      L * (U.length * ((13 / 16 : ℝ) ^ B + B * ((d l + 1) * (2 * (n * n : ℕ) / p)))) := by
  classical
  set δ : ℝ := (13 / 16 : ℝ) ^ B + B * ((d l + 1) * (2 * (n * n : ℕ) / p)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hG : ∀ u v, sAdj U W u v → u ∈ U ∧ v ∈ U := fun u v h => ⟨h.1, h.2.1⟩
  have hsub : ∀ ω : Fin L → Fin B → SCoin l Bz,
      ¬ IsSpanningForest (sAdj U W) U
        (forestDecode p n l L B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω)))) →
      ∃ φ : Fin L, PhaseBad n l B Bz U W (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1) (ω φ) := by
    intro ω hbad
    rw [forestDecode_eq] at hbad
    by_contra hc
    push Not at hc
    apply hbad
    apply boruvka_spanning hU hG (sAdj_symm U W) _ L hL
    intro φ hφ C hC
    have hlen : (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1).length ≤ U.length := by
      refine (parts_length_le _).trans (le_of_eq ?_)
      have := congrArg List.length (boruvka_fst U φ (qOf p n l L B Bz U W ω))
      rwa [List.length_map] at this
    have hC' : C ∈ (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1).take U.length := by
      rwa [List.take_of_length_le hlen]
    have := hc ⟨φ, hφ⟩
    unfold PhaseBad at this
    push Not at this
    replace this := this C hC'
    rw [qOf, dif_pos hφ]
    exact goodQ_of_goodR n U hU hUn W C _ this
  refine (coinProb_mono (fun ω h => hsub ω h)).trans ?_
  refine (coinProb_exists_le (fun (φ : Fin L) (ω : Fin L → Fin B → SCoin l Bz) =>
    PhaseBad n l B Bz U W (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1) (ω φ))).trans ?_
  have hphase : ∀ φ : Fin L, coinProb (fun ω : Fin L → Fin B → SCoin l Bz =>
      PhaseBad n l B Bz U W (parts (boruvka U φ (qOf p n l L B Bz U W ω)).1) (ω φ)) ≤ U.length * δ := by
    intro φ
    apply coinProb_pi_fiber φ (fun ω => parts (boruvka U φ (qOf p n l L B Bz U W ω)).1)
      (E := PhaseBad n l B Bz U W)
    · intro ω c
      show parts (boruvka U φ (qOf p n l L B Bz U W (Function.update ω φ c))).1 =
        parts (boruvka U φ (qOf p n l L B Bz U W ω)).1
      rw [boruvka_congr U φ (qOf p n l L B Bz U W (Function.update ω φ c)) (qOf p n l L B Bz U W ω)
        (fun ψ hψ => ?_)]
      unfold qOf
      rw [dif_pos (by omega : ψ < L), dif_pos (by omega : ψ < L)]
      rw [Function.update_of_ne (by intro h; rw [Fin.ext_iff] at h; simp at h; omega)]
    · positivity
    · intro Ps
      refine (coinProb_exists_list_le (Ps.take U.length) (fun C (c : Fin B → SCoin l Bz) =>
        ¬ GoodR (n * n) (xC n U W C) (repDecode p (n * n) l B (repSeeds c)
          (fun ρ => measRows p l (n * n) ((repSeeds c).getD ρ []) (xC n U W C))))).trans ?_
      have hb : ∀ C, coinProb (fun c : Fin B → SCoin l Bz => ¬ GoodR (n * n) (xC n U W C)
          (repDecode p (n * n) l B (repSeeds c)
            (fun ρ => measRows p l (n * n) ((repSeeds c).getD ρ []) (xC n U W C)))) ≤ δ :=
        fun C => coinProb_rep_bad l (n * n) Bz B hN h4 hz (xC n U W C)
      calc ((Ps.take U.length).map _).sum ≤ ((Ps.take U.length).map (fun _ => δ)).sum :=
            List.sum_le_sum (fun C _ => hb C)
        _ = (Ps.take U.length).length * δ := by simp
        _ ≤ U.length * δ := by
            gcongr
            exact_mod_cast List.length_take_le _ _
  calc ∑ φ : Fin L, _ ≤ ∑ _φ : Fin L, (U.length * δ : ℝ) := Finset.sum_le_sum (fun φ _ => hphase φ)
    _ = L * (U.length * δ) := by simp
end HypRecov.AGM

end
section
open PunctSketch
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR
def seedEquiv (l Bz : ℕ) : (Fin (seedLen l Bz) → Fin 2) ≃ SCoin l Bz :=
  (splitAppendEquiv (Fin 2) (d l + d l) Bz).trans
    (Equiv.prodCongr (splitAppendEquiv (Fin 2) (d l) (d l)) (Equiv.refl _))
theorem bitsOf_splitAppend (a b : ℕ) (ω : Fin (a + b) → Fin 2) :
    bitsOf ω = bitsOf (splitAppend a b ω).1 ++ bitsOf (splitAppend a b ω).2 := by
  unfold bitsOf
  rw [List.ofFn_add]
  rfl
theorem seedBits_seedEquiv (l Bz : ℕ) (σ : Fin (seedLen l Bz) → Fin 2) :
    seedBits (seedEquiv l Bz σ) = bitsOf σ := by
  unfold seedBits seedEquiv seedLen at *
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    splitAppendEquiv_apply]
  rw [bitsOf_splitAppend (d l + d l) Bz σ, bitsOf_splitAppend (d l) (d l)]
def flatEquiv (l Bz L B : ℕ) :
    (Fin (L * (B * seedLen l Bz)) → Fin 2) ≃ (Fin L → Fin B → SCoin l Bz) :=
  (coinBlockEquiv (Fin 2) L (B * seedLen l Bz)).trans
    (Equiv.piCongrRight fun _ => (coinBlockEquiv (Fin 2) B (seedLen l Bz)).trans
      (Equiv.piCongrRight fun _ => seedEquiv l Bz))
theorem flatEquiv_apply (l Bz L B : ℕ) (ω : Fin (L * (B * seedLen l Bz)) → Fin 2) (φ : Fin L) (ρ : Fin B) :
    flatEquiv l Bz L B ω φ ρ =
      seedEquiv l Bz (coinBlock B (seedLen l Bz) (coinBlock L (B * seedLen l Bz) ω φ) ρ) := rfl
theorem bitsOf_getElem {m : ℕ} (ω : Fin m → Fin 2) (k : ℕ) (hk : k < (bitsOf ω).length) :
    (bitsOf ω)[k] = decide ((ω ⟨k, by simpa [bitsOf_length] using hk⟩).val = 1) := by
  simp [bitsOf]
theorem cut_bitsOf (l Bz L B : ℕ) (ω : Fin (L * (B * seedLen l Bz)) → Fin 2) (φ ρ : ℕ) (hφ : φ < L)
    (hρ : ρ < B) :
    ((bitsOf ω).drop ((φ * B + ρ) * seedLen l Bz)).take (seedLen l Bz) =
      bitsOf (coinBlock B (seedLen l Bz) (coinBlock L (B * seedLen l Bz) ω ⟨φ, hφ⟩) ⟨ρ, hρ⟩) := by
  have hlt : (φ * B + ρ) * seedLen l Bz + seedLen l Bz ≤ L * (B * seedLen l Bz) := by
    have h1 : φ * B + ρ + 1 ≤ L * B := by
      calc φ * B + ρ + 1 ≤ φ * B + B := by omega
        _ = (φ + 1) * B := by ring
        _ ≤ L * B := Nat.mul_le_mul_right _ (by omega)
    calc (φ * B + ρ) * seedLen l Bz + seedLen l Bz = (φ * B + ρ + 1) * seedLen l Bz := by ring
      _ ≤ (L * B) * seedLen l Bz := Nat.mul_le_mul_right _ h1
      _ = L * (B * seedLen l Bz) := by ring
  apply List.ext_getElem
  · simp [bitsOf_length]; omega
  · intro k h1 h2
    rw [List.getElem_take, List.getElem_drop, bitsOf_getElem, bitsOf_getElem]
    simp only [coinBlock]
    have e : (φ * B + ρ) * seedLen l Bz + k = φ * (B * seedLen l Bz) + (ρ * seedLen l Bz + k) := by ring
    simp only [e]
    rfl
theorem cutSeeds_bitsOf (l Bz L B : ℕ) (ω : Fin (L * (B * seedLen l Bz)) → Fin 2) :
    cutSeeds L B (seedLen l Bz) (bitsOf ω) = forestSeeds (flatEquiv l Bz L B ω) := by
  unfold cutSeeds forestSeeds repSeeds
  apply List.ext_getElem (by simp)
  intro φ h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro ρ h3 h4
  simp only [List.length_map, List.length_range] at h3
  simp only [List.length_range, List.length_map] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [cut_bitsOf l Bz L B ω φ ρ h1 h3, flatEquiv_apply, seedBits_seedEquiv]
theorem forest_bad_le_flat {p : ℕ} [Fact p.Prime] (n l L B Bz : ℕ) (U : List ℕ) (hU : U.Nodup)
    (hUn : ∀ u ∈ U, u < n) (W : ℕ → ℕ → ZMod p) (hN : n * n ≤ p) (h4 : 4 * (n * n) ≤ 2 ^ d l)
    (hz : p ≤ 2 ^ Bz) (hL : U.length < 2 ^ L) :
    coinProb (fun ω : Fin (L * (B * seedLen l Bz)) → Fin 2 =>
      ¬ IsSpanningForest (sAdj U W) U
        (forestDecode p n l L B U (cutSeeds L B (seedLen l Bz) (bitsOf ω))
          (U.map (vertexRegs p n l L B U W (cutSeeds L B (seedLen l Bz) (bitsOf ω)))))) ≤
      L * (U.length * ((13 / 16 : ℝ) ^ B + B * ((d l + 1) * (2 * (n * n : ℕ) / p)))) := by
  simp_rw [cutSeeds_bitsOf]
  rw [coinProb_comp_equiv (flatEquiv l Bz L B) (fun ω => ¬ IsSpanningForest (sAdj U W) U
        (forestDecode p n l L B U (forestSeeds ω) (U.map (vertexRegs p n l L B U W (forestSeeds ω)))))]
  exact forest_bad_le n l L B Bz U hU hUn W hN h4 hz hL
def agmL (n : ℕ) : ℕ := Nat.log 2 n + 1
def agmLevel (n : ℕ) : ℕ := gfLevel (Nat.log 2 (4 * (n * n)) + 1)
def agmBz (p : ℕ) : ℕ := Nat.log 2 p + 1
theorem lt_two_pow_agmL (n : ℕ) : n < 2 ^ agmL n := Nat.lt_pow_succ_log_self (by norm_num) n
theorem four_nn_le_agmLevel (n : ℕ) : 4 * (n * n) ≤ 2 ^ d (agmLevel n) := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (4 * (n * n))
  have h2 : Nat.log 2 (4 * (n * n)) + 1 ≤ d (agmLevel n) := le_d_gfLevel _
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
theorem le_two_pow_agmBz (p : ℕ) : p ≤ 2 ^ agmBz p := (Nat.lt_pow_succ_log_self (by norm_num) p).le
theorem length_le_of_nodup_lt {U : List ℕ} (hU : U.Nodup) {n : ℕ} (hUn : ∀ u ∈ U, u < n) :
    U.length ≤ n := by
  classical
  rw [← List.toFinset_card_of_nodup hU]
  calc U.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card (fun u hu => Finset.mem_range.mpr (hUn u (List.mem_toFinset.mp hu)))
    _ = n := Finset.card_range n
theorem forest_bad_le_std {p : ℕ} [Fact p.Prime] (n B : ℕ) (U : List ℕ) (hU : U.Nodup)
    (hUn : ∀ u ∈ U, u < n) (W : ℕ → ℕ → ZMod p) (hN : n * n ≤ p) :
    coinProb (fun ω : Fin (agmL n * (B * seedLen (agmLevel n) (agmBz p))) → Fin 2 =>
      ¬ IsSpanningForest (sAdj U W) U
        (forestDecode p n (agmLevel n) (agmL n) B U
          (cutSeeds (agmL n) B (seedLen (agmLevel n) (agmBz p)) (bitsOf ω))
          (U.map (vertexRegs p n (agmLevel n) (agmL n) B U W
            (cutSeeds (agmL n) B (seedLen (agmLevel n) (agmBz p)) (bitsOf ω)))))) ≤
      agmL n * (U.length * ((13 / 16 : ℝ) ^ B +
        B * ((d (agmLevel n) + 1) * (2 * (n * n : ℕ) / p)))) :=
  forest_bad_le_flat n (agmLevel n) (agmL n) B (agmBz p) U hU hUn W hN (four_nn_le_agmLevel n)
    (le_two_pow_agmBz p) ((length_le_of_nodup_lt hU hUn).trans_lt (lt_two_pow_agmL n))
end HypRecov.AGM

end
section
open PunctSketch
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR
variable {p : ℕ}
theorem payloadRow_isolated {A : Type*} [AddCommMonoid A] (l N : ℕ) (s : List Bool)
    (x : ℕ → ZMod p) (y : ℕ → A) (hy : ∀ i, x i = 0 → y i = 0) (j i0 : ℕ)
    (h : kept l (seedA l s) (seedB l s) N x j = {i0}) : payloadRow l N s y j = y i0 := by
  have hi0 : i0 ∈ kept l (seedA l s) (seedB l s) N x j := by rw [h]; simp
  simp only [kept, supp, Finset.mem_filter, Finset.mem_range] at hi0
  unfold payloadRow
  rw [Finset.sum_eq_single i0]
  · rw [if_pos hi0.2]
  · intro i hi hne
    split_ifs with hk
    · by_cases hx : x i = 0
      · exact hy i hx
      · exfalso
        have : i ∈ kept l (seedA l s) (seedB l s) N x j := by
          simp only [kept, supp, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨Finset.mem_range.mp hi, hx⟩, hk⟩
        rw [h, Finset.mem_singleton] at this
        exact hne this
    · rfl
  · intro h'; exact absurd (Finset.mem_range.mpr hi0.1.1) h'
theorem payloadRow_add {A : Type*} [AddCommMonoid A] (l N : ℕ) (s : List Bool) (y y' : ℕ → A) (j : ℕ) :
    payloadRow l N s (fun i => y i + y' i) j = payloadRow l N s y j + payloadRow l N s y' j := by
  unfold payloadRow; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
theorem payloadRow_list_sum {A : Type*} [AddCommMonoid A] (l N : ℕ) (s : List Bool) (V : List ℕ)
    (y : ℕ → ℕ → A) (j : ℕ) :
    (V.map (fun v => payloadRow l N s (y v) j)).sum = payloadRow l N s (fun i => (V.map (fun v => y v i)).sum) j := by
  induction V with
  | nil => simp [payloadRow]
  | cons v V ih => simp only [List.map_cons, List.sum_cons]; rw [ih, ← payloadRow_add]
theorem findSome_map_option {α β γ : Type*} (l : List α) (f : α → Option β) (g : β → γ) :
    l.findSome? (fun a => (f a).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons]
    cases f a <;> simp [ih]
theorem findSome_congr' {α β : Type*} (l : List α) (f g : α → Option β) (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.findSome?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
def measRowsP {A : Type*} [AddCommMonoid A] (p l N : ℕ) (s : List Bool) (x : ℕ → ZMod p) (y : ℕ → A) :
    List (Tri p × A) :=
  (List.range (d l + 1)).map fun j => (meas p l N s x j, payloadRow l N s y j)
theorem sampDecodeP_eq [Fact p.Prime] {A : Type*} [AddCommMonoid A] (l N : ℕ) (s : List Bool)
    (x : ℕ → ZMod p) (y : ℕ → A) (hy : ∀ i, x i = 0 → y i = 0)
    (hW : ∀ j < d l + 1, ¬ Wrong l N x s j) :
    sampDecodeP p N l s (measRowsP p l N s x y) =
      (sampDecode p N l s (measRows p l N s x)).map (fun q => (q.1, q.2, y q.1)) := by
  unfold sampDecodeP sampDecode measRowsP measRows
  rw [List.findSome?_map, List.findSome?_map, ← findSome_map_option]
  apply findSome_congr'
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp]
  rcases hd : decLevel p N ((seedZ l s : ℕ) : ZMod p) (meas p l N s x j) with _ | ⟨i, a⟩
  · rfl
  · have hk : kept l (seedA l s) (seedB l s) N x j = {i} ∧ a = x i := by
      by_contra hc; exact hW j hj ⟨i, a, hd, hc⟩
    simp only [Option.map_some, payloadRow_isolated l N s x y hy j i hk.1]
end HypRecov.AGM
namespace HypRecov.AGM
open HypRecov.GF HypRecov.PR
theorem coinProb_some_wrong_le {p : ℕ} [Fact p.Prime] (l N Bz : ℕ) (hN : N ≤ p) (hz : p ≤ 2 ^ Bz)
    (x : ℕ → ZMod p) :
    coinProb (fun c : SCoin l Bz => ∃ j ∈ Finset.range (d l + 1), Wrong l N x (seedBits c) j) ≤
      (d l + 1) * (2 * N / p) := by
  refine (coinProb_exists_finset_le_card_mul _ (fun j (c : SCoin l Bz) => Wrong l N x (seedBits c) j) _
    (fun j _ => coinProb_wrong_le l N Bz hN hz x j)).trans ?_
  simp
end HypRecov.AGM

end
section
end
section
namespace HypRecov.FIN
open HypRecov.AGM HypRecov.ALG
def subRegs {p : ℕ} (a b : Regs p) : Regs p :=
  List.zipWith (List.zipWith (List.zipWith (· - ·))) a b
def addRegs {p : ℕ} (a b : Regs p) : Regs p :=
  List.zipWith (List.zipWith (List.zipWith (· + ·))) a b
def allRegs (p n l L B : ℕ) (W : ℕ → ℕ → ZMod p) (seeds : List (List (List Bool))) : List (Regs p) :=
  (List.range n).map (vertexRegs p n l L B (List.range n) W seeds)
def cntD (D : List (List ℕ)) (u v : ℕ) : ℕ :=
  D.countP (fun e => e.contains u && e.contains v)
def fAdjB (F : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  F.any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))
def reachF (F : List (ℕ × ℕ)) (n s : ℕ) : List ℕ :=
  FLOW.reach (fun x y => if fAdjB F x y then 1 else 0) n s n
def labelsOf (n : ℕ) (F : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map fun v => ((List.range n).find? (fun u => (reachF F n v).contains u)).getD v
def finComp (n l L B p : ℕ) (seeds : List (List (List Bool))) (regs : List (Regs p))
    (D : List (List ℕ)) : Option (List ℕ) :=
  if regs.length = n then
    some (labelsOf n (forestDecode p n l L B (List.range n) seeds
      (List.zipWith subRegs regs (allRegs p n l L B (fun u v => (cntD D u v : ZMod p)) seeds))))
  else none
def stars (n : ℕ) (labels : List ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).filterMap fun v =>
    if h : labels.getD v.val 0 < n then
      (if labels.getD v.val 0 = v.val then none else some {⟨labels.getD v.val 0, h⟩, v})
    else none
def hatH (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) : List (Finset (Fin n) × ℕ) :=
  D.map (fun e => (toFS n e, 1)) ++ (stars n labels).map (fun t => (t, k))
def crispB (n k : ℕ) (H : List (Finset (Fin n) × ℕ)) (e : List ℕ) : Bool :=
  (List.finRange n).any fun u => decide (u.val ∈ e) &&
    (List.finRange n).any fun v => decide (v.val ∈ e) && decide (u ≠ v) &&
      decide ((FLOW.capFlow H u v k).1 < k)
def sortL (L : List (List ℕ)) : List (List ℕ) := L.mergeSort (fun a b => decide (a ≤ b))
def outOf (n k : ℕ) (Ls : List (List ℕ)) (Cls : List (List (Fin n))) : List Bool :=
  encOut (Ls.map (toFS n)) ((Ls.map (toFS n)).map (fun e => (e, 1)) ++ Cls.map (fun C => (C.toFinset, k)))
def finalOut (n k : ℕ) (D : List (List ℕ)) (labels : List ℕ) : List Bool :=
  outOf n k (sortL (D.filter (crispB n k (hatH n k D labels)))) (FLOW.bigClassesK (hatH n k D labels) k)
open Classical in
noncomputable def trueLab {n : ℕ} (J : Finset (Finset (Fin n))) (v : Fin n) : Fin n :=
  (Finset.univ.filter (fun u => (twoSection J).Reachable u v)).min'
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩⟩
noncomputable def trueLabs (n : ℕ) (J : Finset (Finset (Fin n))) : List ℕ :=
  (List.finRange n).map fun v => (trueLab J v).val
def pairW (p r q n : ℕ) (y : Finset (Fin n) → ℤ) (u v : ℕ) : ZMod p :=
  if h : u < n ∧ v < n then
    (∑ A ∈ (Finset.univ.powersetCard q).filter (fun A => (⟨u, h.1⟩ : Fin n) ∈ A ∧ (⟨v, h.2⟩ : Fin n) ∈ A),
      ((y A : ℤ) : ZMod p)) * (((r - 2).choose (q - 2) : ℕ) : ZMod p)⁻¹
  else 0
def finRegsY (p r q n l L B : ℕ) (seeds : List (List (List Bool))) (y : Finset (Fin n) → ℤ) :
    List (Regs p) :=
  allRegs p n l L B (pairW p r q n y) seeds
def codW {n : ℕ} (p : ℕ) (E : Finset (Finset (Fin n))) (u v : ℕ) : ZMod p :=
  if h : u < n ∧ v < n then
    (((E.filter (fun e => (⟨u, h.1⟩ : Fin n) ∈ e ∧ (⟨v, h.2⟩ : Fin n) ∈ e)).card : ℕ) : ZMod p)
  else 0
def finX0 (n Fmax : ℕ) : ℕ := n * n * (Fmax + 1) * (n + Fmax + 1)
def finE (P0 n Fmax : ℕ) : ℕ := 2 * Nat.log 2 (P0 + finX0 n Fmax) + 42
def finP (P0 n Fmax : ℕ) : ℕ := 2 ^ finE P0 n Fmax
def finS : ℕ := 7
end HypRecov.FIN

end
section
namespace HypRecov.FIN
open HypRecov.ALG
section basic
variable {n : ℕ}
theorem mem_toFS' {L : List ℕ} {w : Fin n} : w ∈ toFS n L ↔ w.val ∈ L := by
  simp [toFS]
theorem mem_canon' (s : Finset (Fin n)) (w : Fin n) : w.val ∈ canon s ↔ w ∈ s := by
  simp [canon, List.mem_filter, List.mem_range, w.isLt]
theorem toFS_canon' (s : Finset (Fin n)) : toFS n (canon s) = s := by
  ext w; rw [mem_toFS', mem_canon']
theorem canon_inj {s t : Finset (Fin n)} (h : canon s = canon t) : s = t := by
  rw [← toFS_canon' s, ← toFS_canon' t, h]
variable (J : Finset (Finset (Fin n)))
theorem trueLab_reach (v : Fin n) : (twoSection J).Reachable (trueLab J v) v := by
  unfold trueLab
  have h := Finset.min'_mem (Finset.univ.filter (fun u => (twoSection J).Reachable u v))
    ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩⟩
  exact (Finset.mem_filter.1 h).2
theorem trueLab_le (v w : Fin n) (h : (twoSection J).Reachable w v) : trueLab J v ≤ w := by
  unfold trueLab
  exact Finset.min'_le _ w (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
theorem trueLab_eq_of_reach (u v : Fin n) (h : (twoSection J).Reachable u v) :
    trueLab J u = trueLab J v := by
  apply le_antisymm
  · exact trueLab_le J u _ ((trueLab_reach J v).trans h.symm)
  · exact trueLab_le J v _ ((trueLab_reach J u).trans h)
theorem trueLab_eq_iff (u v : Fin n) :
    trueLab J u = trueLab J v ↔ (twoSection J).Reachable u v := by
  constructor
  · intro h
    have h1 := trueLab_reach J u
    have h2 := trueLab_reach J v
    rw [h] at h1
    exact h1.symm.trans h2
  · exact trueLab_eq_of_reach J u v
theorem length_trueLabs : (trueLabs n J).length = n := by simp [trueLabs]
theorem trueLabs_getD (v : Fin n) : (trueLabs n J).getD v.val 0 = (trueLab J v).val := by
  simp [trueLabs, List.getD_eq_getElem?_getD, v.isLt]
end basic
section codeg
variable {n : ℕ} (E : Finset (Finset (Fin n))) (D : List (List ℕ))
def GoodD : Prop := (∀ e ∈ D, toFS n e ∈ E ∧ e = canon (toFS n e)) ∧ D.Nodup
theorem toFam_subset (hD : GoodD E D) : toFam n D ⊆ E := by
  intro e he
  simp only [toFam, List.mem_toFinset, List.mem_map] at he
  obtain ⟨l, hl, rfl⟩ := he
  exact (hD.1 l hl).1
theorem map_toFS_nodup (hD : GoodD E D) : (D.map (toFS n)).Nodup := by
  refine hD.2.map_on ?_
  intro x hx y hy hxy
  rw [(hD.1 x hx).2, (hD.1 y hy).2, hxy]
theorem codeg_le_length (u v : Fin n) : codeg (toFam n D) u v ≤ D.length := by
  unfold codeg toFam
  exact (Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans (by simp))
theorem cntD_eq (hD : GoodD E D) (u v : Fin n) : cntD D u.val v.val = codeg (toFam n D) u v := by
  classical
  unfold cntD codeg toFam
  have h1 : (D.map (toFS n)).toFinset.filter (fun e => u ∈ e ∧ v ∈ e) =
      ((D.map (toFS n)).filter (fun e => decide (u ∈ e ∧ v ∈ e))).toFinset := by
    ext e; simp
  rw [h1, List.toFinset_card_of_nodup ((map_toFS_nodup E D hD).filter _),
    List.countP_eq_length_filter, List.filter_map, List.length_map]
  congr 2
  funext e
  simp [Function.comp, mem_toFS']
theorem codeg_sdiff {F : Finset (Finset (Fin n))} (hF : F ⊆ E) (u v : Fin n) :
    codeg E u v = codeg (E \ F) u v + codeg F u v := by
  unfold codeg
  conv_lhs => rw [← Finset.sdiff_union_of_subset hF]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.sdiff_disjoint
theorem codeg_symm (J : Finset (Finset (Fin n))) (u v : Fin n) : codeg J u v = codeg J v u := by
  unfold codeg; congr 1; ext e; simp [and_comm]
theorem codeg_ne_zero_iff (J : Finset (Finset (Fin n))) (u v : Fin n) (huv : u ≠ v) :
    codeg J u v ≠ 0 ↔ (twoSection J).Adj u v := by
  unfold codeg
  rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  simp only [Finset.Nonempty, Finset.mem_filter]
  constructor
  · rintro ⟨e, he, hu, hv⟩; exact ⟨huv, e, he, hu, hv⟩
  · rintro ⟨-, e, he, hu, hv⟩; exact ⟨e, he, hu, hv⟩
end codeg
end HypRecov.FIN

end
section
namespace HypRecov.FIN
open HypRecov.ALG
noncomputable def canonOut {n : ℕ} (E : Finset (Finset (Fin n))) (k : ℕ) : List Bool :=
  outOf n k (((crisp E k).image canon).sort (· ≤ ·)) (FLOW.canonClasses E k)
section cuts
variable {n : ℕ}
abbrev Cross (t S : Finset (Fin n)) : Prop := (t ∩ S).Nonempty ∧ (t \ S).Nonempty
theorem cutW_append'' (L₁ L₂ : List (Finset (Fin n) × ℕ)) (S : Finset (Fin n)) :
    cutW (L₁ ++ L₂) S = cutW L₁ S + cutW L₂ S := by
  simp [cutW, List.filter_append]
theorem cutW_map_const (l : List (Finset (Fin n))) (w : ℕ) (S : Finset (Fin n)) :
    cutW (l.map (fun t => (t, w))) S = w * l.countP (fun t => decide (Cross t S)) := by
  unfold cutW Cross
  rw [List.filter_map, List.map_map, List.countP_eq_length_filter]
  have : (Prod.snd ∘ fun t : Finset (Fin n) => (t, w)) = fun _ => w := rfl
  rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  rfl
theorem card_bdry_of_nodup (l : List (Finset (Fin n))) (hl : l.Nodup) (E' : Finset (Finset (Fin n)))
    (hE' : l.toFinset = E') (S : Finset (Fin n)) :
    (bdry E' S).card = l.countP (fun t => decide (Cross t S)) := by
  subst hE'
  unfold bdry
  have h1 : l.toFinset.filter (fun e => (e ∩ S).Nonempty ∧ (e \ S).Nonempty) =
      (l.filter (fun t => decide (Cross t S))).toFinset := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, Cross, decide_eq_true_iff]
  rw [h1, List.toFinset_card_of_nodup (hl.filter _), List.countP_eq_length_filter]
theorem bdry_eq_empty_iff (l : List (Finset (Fin n))) (S : Finset (Fin n)) :
    bdry l.toFinset S = ∅ ↔ l.countP (fun t => decide (Cross t S)) = 0 := by
  unfold bdry
  rw [List.countP_eq_zero, Finset.filter_eq_empty_iff]
  simp only [List.mem_toFinset, Cross, decide_eq_true_iff]
theorem bdry_nonempty_of_reach' (A B : Finset (Finset (Fin n)))
    (h : ∀ u v : Fin n, (twoSection A).Reachable u v → (twoSection B).Reachable u v)
    (S : Finset (Fin n)) (hA : (bdry A S).Nonempty) : (bdry B S).Nonempty := by
  obtain ⟨t, ht⟩ := hA
  obtain ⟨htA, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.1 ht
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb
  have hadj : (twoSection A).Adj a b := ⟨by rintro rfl; exact hb.2 ha.2, t, htA, ha.1, hb.1⟩
  obtain ⟨p⟩ := h a b hadj.reachable
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set (Fin n)) ha.2 hb.2
  obtain ⟨-, e, he, hx, hy⟩ := d.adj
  exact ⟨e, Finset.mem_filter.2 ⟨he, ⟨d.fst, Finset.mem_inter.2 ⟨hx, hd1⟩⟩,
    ⟨d.snd, Finset.mem_sdiff.2 ⟨hy, hd2⟩⟩⟩⟩
theorem cut_split' (E F : Finset (Finset (Fin n))) (hF : F ⊆ E) (S : Finset (Fin n)) :
    cut E S = (bdry F S).card + (bdry (E \ F) S).card := by
  unfold cut bdry
  conv_lhs => rw [← Finset.union_sdiff_of_subset hF]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
theorem le_cut_of_uncrisp' (E F : Finset (Finset (Fin n))) (k : ℕ)
    (hF1 : crisp E k ⊆ F) (S : Finset (Fin n)) (h : (bdry (E \ F) S).Nonempty) : k ≤ cut E S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := h
  obtain ⟨heEF, hcr⟩ := Finset.mem_filter.1 he
  have hmem : e ∈ crisp E k := by
    unfold crisp
    rw [Finset.mem_biUnion]
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩,
      Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 heEF).1, hcr⟩⟩
  exact (Finset.mem_sdiff.1 heEF).2 (hF1 hmem)
theorem lemma71L (E : Finset (Finset (Fin n))) (k : ℕ) (Fl Tl : List (Finset (Fin n)))
    (hFn : Fl.Nodup) (hF1 : crisp E k ⊆ Fl.toFinset) (hF2 : Fl.toFinset ⊆ E)
    (hTr : ∀ u v : Fin n, (twoSection Tl.toFinset).Reachable u v ↔
      (twoSection (E \ Fl.toFinset)).Reachable u v) (S : Finset (Fin n)) :
    min (cut E S) k = min (cutW (Fl.map (fun e => (e, 1)) ++ Tl.map (fun t => (t, k))) S) k := by
  rw [cutW_append'', cutW_map_const, cutW_map_const, one_mul,
    ← card_bdry_of_nodup Fl hFn _ rfl S, cut_split' E _ hF2]
  rcases Nat.eq_zero_or_pos (Tl.countP (fun t => decide (Cross t S))) with hT | hT
  · have hT' := (bdry_eq_empty_iff Tl S).2 hT
    have hEF : bdry (E \ Fl.toFinset) S = ∅ := by
      rcases (bdry (E \ Fl.toFinset) S).eq_empty_or_nonempty with h | h
      · exact h
      · obtain ⟨x, hx⟩ := bdry_nonempty_of_reach' _ Tl.toFinset (fun u v => (hTr u v).2) S h
        rw [hT'] at hx; simp at hx
    rw [hT, hEF]; simp
  · have hne : (bdry Tl.toFinset S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, bdry_eq_empty_iff]; omega
    have hk : k ≤ cut E S :=
      le_cut_of_uncrisp' E _ k hF1 S (bdry_nonempty_of_reach' _ _ (fun u v => (hTr u v).1) S hne)
    rw [cut_split' E _ hF2] at hk
    have h2 : k ≤ k * Tl.countP (fun t => decide (Cross t S)) := Nat.le_mul_of_pos_right k hT
    omega
end cuts
section stars
variable {n : ℕ} (J : Finset (Finset (Fin n)))
theorem stars_trueLabs : stars n (trueLabs n J) =
    (List.finRange n).filterMap (fun v => if trueLab J v = v then none else some {trueLab J v, v}) := by
  unfold stars
  congr 1
  funext v
  have hg := trueLabs_getD J v
  split_ifs with h1 h2 h3 h3
  · rfl
  · exact absurd (Fin.ext (hg ▸ h2)) h3
  · exact absurd (by rw [h3] at hg; exact hg) h2
  · congr 2; exact Fin.ext hg
  · exact absurd (hg ▸ (trueLab J v).isLt) h1
  · exact absurd (hg ▸ (trueLab J v).isLt) h1
theorem mem_stars (t : Finset (Fin n)) :
    t ∈ stars n (trueLabs n J) ↔ ∃ v, trueLab J v ≠ v ∧ t = {trueLab J v, v} := by
  rw [stars_trueLabs]
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩
    by_cases h : trueLab J v = v
    · rw [if_pos h] at hv; exact absurd hv (by simp)
    · rw [if_neg h] at hv; exact ⟨v, h, (Option.some.inj hv).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, by rw [if_neg hv]⟩
theorem stars_reach (u v : Fin n) :
    (twoSection (stars n (trueLabs n J)).toFinset).Reachable u v ↔ (twoSection J).Reachable u v := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨hne, t, ht, hb, hc⟩ := hbc
      rw [List.mem_toFinset, mem_stars] at ht
      obtain ⟨w, -, rfl⟩ := ht
      have hr := trueLab_reach J w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact absurd rfl hne
      · exact hr
      · exact hr.symm
      · exact absurd rfl hne
  · intro h
    have hT : ∀ w, (twoSection (stars n (trueLabs n J)).toFinset).Reachable (trueLab J w) w := by
      intro w
      by_cases hw : trueLab J w = w
      · rw [hw]
      · refine SimpleGraph.Adj.reachable ⟨hw, {trueLab J w, w}, ?_, by simp, by simp⟩
        rw [List.mem_toFinset, mem_stars]; exact ⟨w, hw, rfl⟩
    have := trueLab_eq_of_reach J u v h
    have h1 := hT u
    rw [this] at h1
    exact h1.symm.trans (hT v)
end stars
section filter
variable {n : ℕ}
theorem sInf_sep_lt_iff' (f : Finset (Fin n) → ℕ) {u v : Fin n} (huv : u ≠ v) (k : ℕ) :
    sInf {c : ℕ | ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S = c} < k ↔
      ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S < k := by
  have hne : {c : ℕ | ∃ S : Finset (Fin n), (u ∈ S ↔ v ∉ S) ∧ f S = c}.Nonempty := by
    refine ⟨f {u}, {u}, ?_, rfl⟩
    simp [Finset.mem_singleton, Ne.symm huv]
  constructor
  · intro h
    obtain ⟨S, hS, hc⟩ := Nat.sInf_mem hne
    exact ⟨S, hS, hc ▸ h⟩
  · rintro ⟨S, hS, hlt⟩
    exact lt_of_le_of_lt (Nat.sInf_le ⟨S, hS, rfl⟩) hlt
theorem crosses_iff' (e S : Finset (Fin n)) :
    ((e ∩ S).Nonempty ∧ (e \ S).Nonempty) ↔ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ (u ∈ S ↔ v ∉ S) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [Finset.mem_inter] at ha
    rw [Finset.mem_sdiff] at hb
    refine ⟨a, ha.1, b, hb.1, ?_, ⟨fun _ => hb.2, fun _ => ha.2⟩⟩
    rintro rfl; exact hb.2 ha.2
  · rintro ⟨u, hu, v, hv, -, h⟩
    by_cases huS : u ∈ S
    · exact ⟨⟨u, Finset.mem_inter.2 ⟨hu, huS⟩⟩, ⟨v, Finset.mem_sdiff.2 ⟨hv, h.1 huS⟩⟩⟩
    · have hvS : v ∈ S := by by_contra hvS; exact huS (h.2 hvS)
      exact ⟨⟨v, Finset.mem_inter.2 ⟨hv, hvS⟩⟩, ⟨u, Finset.mem_sdiff.2 ⟨hu, huS⟩⟩⟩
theorem mem_crisp_iff_lamW (E : Finset (Finset (Fin n))) (k : ℕ) (H : List (Finset (Fin n) × ℕ))
    (hH : ∀ S, min (cut E S) k = min (cutW H S) k) (e : Finset (Fin n)) (he : e ∈ E) :
    e ∈ crisp E k ↔ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ lamW H u v < k := by
  have hc : e ∈ crisp E k ↔ ∃ S : Finset (Fin n), cut E S < k ∧ e ∈ bdry E S := by simp [crisp]
  rw [hc]
  constructor
  · rintro ⟨S, hS, heS⟩
    obtain ⟨u, hu, v, hv, huv, hsep⟩ := (crosses_iff' e S).1 (Finset.mem_filter.1 heS).2
    refine ⟨u, hu, v, hv, huv, (sInf_sep_lt_iff' (cutW H) huv k).2 ⟨S, hsep, ?_⟩⟩
    have := hH S; omega
  · rintro ⟨u, hu, v, hv, huv, hlam⟩
    obtain ⟨S, hsep, hS⟩ := (sInf_sep_lt_iff' (cutW H) huv k).1 hlam
    refine ⟨S, ?_, Finset.mem_filter.2 ⟨he, (crosses_iff' e S).2 ⟨u, hu, v, hv, huv, hsep⟩⟩⟩
    have := hH S; omega
theorem crispB_eq (E : Finset (Finset (Fin n))) (k : ℕ) (H : List (Finset (Fin n) × ℕ))
    (hH : ∀ S, min (cut E S) k = min (cutW H S) k) (e : List ℕ) (he : toFS n e ∈ E) :
    crispB n k H e = decide (toFS n e ∈ crisp E k) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_crisp_iff_lamW E k H hH _ he]
  simp only [crispB, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, mem_toFS']
  constructor
  · rintro ⟨u, hu, v, ⟨⟨hv, huv⟩, hlt⟩⟩
    rw [FLOW.capFlow_fst H u v k huv] at hlt
    exact ⟨u, hu, v, hv, huv, by omega⟩
  · rintro ⟨u, hu, v, hv, huv, hlt⟩
    refine ⟨u, hu, v, ⟨hv, huv⟩, ?_⟩
    rw [FLOW.capFlow_fst H u v k huv]; omega
end filter
section assembly
variable {n : ℕ}
theorem hatH_cut (E : Finset (Finset (Fin n))) (k : ℕ) (D : List (List ℕ)) (hD : GoodD E D)
    (hcr : crisp E k ⊆ toFam n D) (S : Finset (Fin n)) :
    min (cut E S) k = min (cutW (hatH n k D (trueLabs n (E \ toFam n D))) S) k := by
  have hfam : (D.map (toFS n)).toFinset = toFam n D := rfl
  have := lemma71L E k (D.map (toFS n)) (stars n (trueLabs n (E \ toFam n D)))
    (map_toFS_nodup E D hD) (hfam ▸ hcr) (hfam ▸ toFam_subset E D hD)
    (fun u v => by rw [hfam]; exact stars_reach _ u v) S
  rw [List.map_map] at this
  exact this
theorem sort_filter_eq (E : Finset (Finset (Fin n))) (k : ℕ) (D : List (List ℕ)) (hD : GoodD E D)
    (hcr : crisp E k ⊆ toFam n D) (c : List ℕ → Bool)
    (hc : ∀ e ∈ D, c e = decide (toFS n e ∈ crisp E k)) :
    sortL (D.filter c) = ((crisp E k).image canon).sort (· ≤ ·) := by
  classical
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ h1 h2; exact le_antisymm h1 h2
  · exact (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; exact h1.trans h2)
      (fun a b => by simpa using le_total a b) _).imp (by simp)
  · exact Finset.pairwise_sort _ _
  · refine (List.mergeSort_perm _ _).trans (List.perm_of_nodup_nodup_toFinset_eq (hD.2.filter _)
      (Finset.sort_nodup _ _) ?_)
    ext x
    rw [Finset.sort_toFinset, List.mem_toFinset, List.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hcx⟩
      rw [hc x hx, decide_eq_true_iff] at hcx
      exact ⟨toFS n x, hcx, ((hD.1 x hx).2).symm⟩
    · rintro ⟨c', hc', rfl⟩
      have hm := hcr hc'
      simp only [toFam, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      rw [← (hD.1 y hy).2]
      exact ⟨hy, by rw [hc y hy, decide_eq_true_iff]; exact hc'⟩
theorem finalOut_eq (E : Finset (Finset (Fin n))) (k : ℕ) (D : List (List ℕ)) (hD : GoodD E D)
    (hcr : crisp E k ⊆ toFam n D) :
    finalOut n k D (trueLabs n (E \ toFam n D)) = canonOut E k := by
  have hH := hatH_cut E k D hD hcr
  unfold finalOut canonOut
  rw [sort_filter_eq E k D hD hcr _ (fun e he => crispB_eq E k _ hH e (hD.1 e he).1),
    FLOW.bigClassesK_eq_canon E _ k hH]
theorem canonOut_correct (E : Finset (Finset (Fin n))) (k : ℕ) : IsCorrect E k (canonOut E k) := by
  classical
  set Ls := ((crisp E k).image canon).sort (· ≤ ·) with hLs
  have hmem : ∀ x, x ∈ Ls ↔ ∃ c ∈ crisp E k, canon c = x := by
    intro x; rw [hLs, Finset.mem_sort, Finset.mem_image]
  have hnd : (Ls.map (toFS n)).Nodup := by
    refine (Finset.sort_nodup _ _).map_on ?_
    intro x hx y hy hxy
    obtain ⟨c, -, rfl⟩ := (hmem x).1 hx
    obtain ⟨c', -, rfl⟩ := (hmem y).1 hy
    rw [toFS_canon', toFS_canon'] at hxy; rw [hxy]
  have htf : (Ls.map (toFS n)).toFinset = crisp E k := by
    ext c
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c', hc', rfl⟩ := (hmem x).1 hx
      rwa [toFS_canon']
    · intro hc
      exact ⟨canon c, (hmem _).2 ⟨c, hc, rfl⟩, toFS_canon' c⟩
  exact ⟨Ls.map (toFS n), _, rfl, hnd, htf, FLOW.canonOut_cut E k _ hnd htf⟩
theorem finalOut_correct (E : Finset (Finset (Fin n))) (k : ℕ) (D : List (List ℕ)) (hD : GoodD E D)
    (hcr : crisp E k ⊆ toFam n D) :
    finalOut n k D (trueLabs n (E \ toFam n D)) = canonOut E k ∧
      IsCorrect E k (finalOut n k D (trueLabs n (E \ toFam n D))) := by
  rw [finalOut_eq E k D hD hcr]
  exact ⟨rfl, canonOut_correct E k⟩
end assembly
end HypRecov.FIN

end
section
namespace HypRecov.FIN
open HypRecov.AGM HypRecov.ALG
section regs
variable {p : ℕ}
theorem inc_sub (n : ℕ) (U : List ℕ) (W W' : ℕ → ℕ → ZMod p) (a : ℕ) :
    inc n U (fun u v => W u v - W' u v) a = fun i => inc n U W a i - inc n U W' a i := by
  funext i; unfold inc; split_ifs <;> ring
theorem inc_add (n : ℕ) (U : List ℕ) (W W' : ℕ → ℕ → ZMod p) (a : ℕ) :
    inc n U (fun u v => W u v + W' u v) a = fun i => inc n U W a i + inc n U W' a i := by
  funext i; unfold inc; split_ifs <;> ring
theorem meas_sub (l N : ℕ) (s : List Bool) (x x' : ℕ → ZMod p) (j : ℕ) :
    meas p l N s (fun i => x i - x' i) j = meas p l N s x j - meas p l N s x' j := by
  unfold meas; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _
theorem meas_add (l N : ℕ) (s : List Bool) (x x' : ℕ → ZMod p) (j : ℕ) :
    meas p l N s (fun i => x i + x' i) j = meas p l N s x j + meas p l N s x' j := by
  unfold meas; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
theorem vertexRegs_sub (n l L B : ℕ) (U : List ℕ) (W W' : ℕ → ℕ → ZMod p) (seeds) (a : ℕ) :
    subRegs (vertexRegs p n l L B U W seeds a) (vertexRegs p n l L B U W' seeds a) =
      vertexRegs p n l L B U (fun u v => W u v - W' u v) seeds a := by
  simp only [subRegs, vertexRegs, measRows, List.zipWith_map, List.zipWith_self, inc_sub, ← meas_sub]
theorem vertexRegs_add (n l L B : ℕ) (U : List ℕ) (W W' : ℕ → ℕ → ZMod p) (seeds) (a : ℕ) :
    addRegs (vertexRegs p n l L B U W seeds a) (vertexRegs p n l L B U W' seeds a) =
      vertexRegs p n l L B U (fun u v => W u v + W' u v) seeds a := by
  simp only [addRegs, vertexRegs, measRows, List.zipWith_map, List.zipWith_self, inc_add, ← meas_add]
theorem allRegs_sub (n l L B : ℕ) (W W' : ℕ → ℕ → ZMod p) (seeds) :
    List.zipWith subRegs (allRegs p n l L B W seeds) (allRegs p n l L B W' seeds) =
      allRegs p n l L B (fun u v => W u v - W' u v) seeds := by
  simp only [allRegs, List.zipWith_map, List.zipWith_self, vertexRegs_sub]
theorem allRegs_add (n l L B : ℕ) (W W' : ℕ → ℕ → ZMod p) (seeds) :
    List.zipWith addRegs (allRegs p n l L B W seeds) (allRegs p n l L B W' seeds) =
      allRegs p n l L B (fun u v => W u v + W' u v) seeds := by
  simp only [allRegs, List.zipWith_map, List.zipWith_self, vertexRegs_add]
theorem length_allRegs (n l L B : ℕ) (W : ℕ → ℕ → ZMod p) (seeds) :
    (allRegs p n l L B W seeds).length = n := by simp [allRegs]
theorem allRegs_congr (n l L B : ℕ) (W W' : ℕ → ℕ → ZMod p) (seeds)
    (h : ∀ u v, u < v → v < n → W u v = W' u v) :
    allRegs p n l L B W seeds = allRegs p n l L B W' seeds := by
  have hi : ∀ a, inc n (List.range n) W a = inc n (List.range n) W' a := by
    intro a; funext i; unfold inc
    split_ifs with h1 <;> try rfl
    all_goals (rw [h _ _ h1.1 (List.mem_range.1 h1.2.2)])
  unfold allRegs; congr 1; funext a; unfold vertexRegs; rw [hi a]
end regs
section reach
variable (F : List (ℕ × ℕ))
def RF (n : ℕ) (x y : ℕ) : Prop := fAdjB F x y = true ∧ y < n
theorem fAdjB_iff (x y : ℕ) :
    fAdjB F x y = true ↔ ∃ e ∈ F, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
  simp [fAdjB, List.any_eq_true]
theorem fAdjB_symm (x y : ℕ) : fAdjB F x y = fAdjB F y x := by
  apply Bool.eq_iff_iff.2
  rw [fAdjB_iff, fAdjB_iff]
  exact exists_congr fun e => and_congr Iff.rfl or_comm
theorem mem_reachF {n s : ℕ} (hs : s < n) (y : ℕ) :
    y ∈ reachF F n s ↔ Relation.ReflTransGen (RF F n) s y := by
  set r : ℕ → ℕ → ℤ := fun x y => if fAdjB F x y then 1 else 0 with hr
  have hpos : ∀ x y, 0 < r x y ↔ fAdjB F x y = true := by
    intro x y; simp only [hr]; split_ifs with h <;> simp [h]
  constructor
  · have key : ∀ j y, y ∈ FLOW.reach r n s j → Relation.ReflTransGen (RF F n) s y := by
      intro j
      induction j with
      | zero => intro y hy; rw [FLOW.mem_reach_zero] at hy; subst hy; exact Relation.ReflTransGen.refl
      | succ j ih =>
        intro y hy
        rcases (FLOW.mem_reach_succ r n s j y).1 hy with h | ⟨hy, x, hx, hrx⟩
        · exact ih y h
        · exact (ih x hx).tail ⟨(hpos x y).1 hrx, hy⟩
    exact key n y
  · intro h
    induction h with
    | refl => exact FLOW.s_mem_reach r n s n
    | tail _ hbc ih => exact FLOW.reach_closed r n s hs _ ih _ hbc.2 ((hpos _ _).2 hbc.1)
theorem rtg_symm {α : Type*} {r : α → α → Prop} (hs : ∀ x y, r x y → r y x) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih
theorem labelsOf_eq {n : ℕ} (J : Finset (Finset (Fin n)))
    (h : ∀ u v : Fin n, Relation.ReflTransGen (RF F n) u.val v.val ↔ (twoSection J).Reachable u v) :
    labelsOf n F = trueLabs n J := by
  apply List.ext_getElem (by simp [labelsOf, trueLabs])
  intro i h1 h2
  have hi : i < n := by simpa [labelsOf] using h1
  simp only [labelsOf, trueLabs, List.getElem_map, List.getElem_range, List.getElem_finRange]
  set m := trueLab J ⟨i, hi⟩ with hm
  have hpred : ∀ u (hu : u < n), ((reachF F n i).contains u = true ↔
      (twoSection J).Reachable ⟨i, hi⟩ ⟨u, hu⟩) := by
    intro u hu
    rw [List.contains_iff_mem, mem_reachF F hi]
    exact h ⟨i, hi⟩ ⟨u, hu⟩
  have hfind : (List.range n).find? (fun u => (reachF F n i).contains u) = some m.val := by
    rw [List.find?_range_eq_some]
    refine ⟨(hpred m.val m.isLt).2 (trueLab_reach J ⟨i, hi⟩).symm, List.mem_range.2 m.isLt, ?_⟩
    intro j hj
    by_contra hc
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
    have hjn : j < n := lt_trans hj m.isLt
    have hr := (hpred j hjn).1 hc
    have := trueLab_le J ⟨i, hi⟩ ⟨j, hjn⟩ hr.symm
    rw [← hm] at this
    exact absurd (Fin.le_def.1 this) (by simp; omega)
  rw [hfind]; rfl
end reach
end HypRecov.FIN

end
section
open PunctSketch
namespace HypRecov.FIN
open HypRecov.AGM HypRecov.ALG HypRecov.PR
section stream
variable {n : ℕ}
theorem card_qsets (e : Finset (Fin n)) (u v : Fin n) (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e)
    (q : ℕ) (hq : 2 ≤ q) :
    ((Finset.univ.powersetCard q).filter (fun A => (u ∈ A ∧ v ∈ A) ∧ A ⊆ e)).card =
      (e.card - 2).choose (q - 2) := by
  classical
  have huv2 : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
  have hsub : ({u, v} : Finset (Fin n)) ⊆ e := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hce : (e \ {u, v}).card = e.card - 2 := by
    rw [Finset.card_sdiff_of_subset hsub, huv2]
  rw [← hce, ← Finset.card_powersetCard]
  apply Finset.card_nbij' (fun A => A \ {u, v}) (fun B => B ∪ {u, v})
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    obtain ⟨hAq, ⟨huA, hvA⟩, hAe⟩ := hA
    have hs : ({u, v} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hAe le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hs, huv2, hAq]
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB
    obtain ⟨hBe, hBq⟩ := hB
    have hdis : Disjoint B {u, v} := by
      rw [Finset.disjoint_left]; intro x hx hx'
      exact (Finset.mem_sdiff.1 (hBe hx)).2 hx'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, ⟨by simp, by simp⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hBq, huv2]; omega
    · exact Finset.union_subset (hBe.trans Finset.sdiff_subset) hsub
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
    have hs : ({u, v} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hA.2.1.1
      · exact hA.2.1.2
    exact Finset.sdiff_union_of_subset hs
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hB
    have hdis : Disjoint B {u, v} := by
      rw [Finset.disjoint_left]; intro x hx hx'
      exact (Finset.mem_sdiff.1 (hB.1 hx)).2 hx'
    exact Finset.union_sdiff_cancel_right hdis
theorem sum_net_eq {p r q : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r)
    (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E q σ) (u v : Fin n) (huv : u ≠ v)
    (hq : 2 ≤ q) :
    ∑ A ∈ (Finset.univ.powersetCard q).filter (fun A => u ∈ A ∧ v ∈ A), ((net σ A : ℤ) : ZMod p) =
      ((codeg E u v * (r - 2).choose (q - 2) : ℕ) : ZMod p) := by
  classical
  have h1 : ∀ A ∈ (Finset.univ.powersetCard q).filter (fun A => u ∈ A ∧ v ∈ A),
      ((net σ A : ℤ) : ZMod p) = (((E.filter (fun e => A ⊆ e)).card : ℕ) : ZMod p) := by
    intro A hA
    have hAq : A.card = q := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2
    rw [hσ.2 A hAq]; push_cast; rfl
  rw [Finset.sum_congr rfl h1, ← Nat.cast_sum]
  congr 1
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  unfold codeg
  rw [Finset.card_filter, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter, Finset.filter_filter]
  by_cases hin : u ∈ e ∧ v ∈ e
  · rw [if_pos hin, one_mul, card_qsets e u v huv hin.1 hin.2 q hq, hE e he]
  · rw [if_neg hin, zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro A - ⟨⟨huA, hvA⟩, hAe⟩
    exact hin ⟨hAe huA, hAe hvA⟩
theorem choose_ne_zero_mod {p r q : ℕ} (hp : p.Prime) (hrp : r < p) (hqr : q ≤ r) :
    (((r - 2).choose (q - 2) : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hfac : (r - 2).choose (q - 2) ∣ (r - 2).factorial :=
    ⟨(q - 2).factorial * (r - 2 - (q - 2)).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
  have := (hp.dvd_factorial).1 (hdvd.trans hfac)
  omega
theorem pairW_valid {p r q : ℕ} (hp : p.Prime) (hrp : r < p) (hq : 2 ≤ q) (hqr : q ≤ r)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E q σ) (u v : ℕ) (huv : u < v) (hv : v < n) :
    pairW p r q n (net σ) u v = codW p E u v := by
  have := Fact.mk hp
  have hu : u < n := lt_trans huv hv
  unfold pairW codW
  rw [dif_pos ⟨hu, hv⟩, dif_pos ⟨hu, hv⟩]
  rw [sum_net_eq E hE σ hσ ⟨u, hu⟩ ⟨v, hv⟩ (by simp [Fin.ext_iff]; omega) hq, Nat.cast_mul,
    mul_assoc, mul_inv_cancel₀ (choose_ne_zero_mod hp hrp hqr), mul_one]
  rfl
theorem finRegsY_valid {p r q : ℕ} (hp : p.Prime) (hrp : r < p) (hq : 2 ≤ q) (hqr : q ≤ r)
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (σ : List (Finset (Fin n) × ℤ))
    (hσ : IsValidStream E q σ) (l L B : ℕ) (seeds : List (List (List Bool))) :
    finRegsY p r q n l L B seeds (net σ) = allRegs p n l L B (codW p E) seeds :=
  allRegs_congr n l L B _ _ seeds fun u v huv hv => pairW_valid hp hrp hq hqr E hE σ hσ u v huv hv
theorem pairW_add {p r q : ℕ} (y y' : Finset (Fin n) → ℤ) (u v : ℕ) :
    pairW p r q n (y + y') u v = pairW p r q n y u v + pairW p r q n y' u v := by
  unfold pairW; split_ifs
  · simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, add_mul]
  · simp
theorem pairW_sub {p r q : ℕ} (y y' : Finset (Fin n) → ℤ) (u v : ℕ) :
    pairW p r q n (y - y') u v = pairW p r q n y u v - pairW p r q n y' u v := by
  unfold pairW; split_ifs
  · simp only [Pi.sub_apply, Int.cast_sub, Finset.sum_sub_distrib, sub_mul]
  · simp
theorem finRegsY_add {p r q l L B : ℕ} (seeds : List (List (List Bool))) (y y' : Finset (Fin n) → ℤ) :
    List.zipWith addRegs (finRegsY p r q n l L B seeds y) (finRegsY p r q n l L B seeds y') =
      finRegsY p r q n l L B seeds (y + y') := by
  unfold finRegsY; rw [allRegs_add]; congr 1; funext u v; rw [pairW_add]
theorem finRegsY_sub {p r q l L B : ℕ} (seeds : List (List (List Bool))) (y y' : Finset (Fin n) → ℤ) :
    List.zipWith subRegs (finRegsY p r q n l L B seeds y) (finRegsY p r q n l L B seeds y') =
      finRegsY p r q n l L B seeds (y - y') := by
  unfold finRegsY; rw [allRegs_sub]; congr 1; funext u v; rw [pairW_sub]
end stream
def ForestOK (n : ℕ) {p : ℕ} (W : ℕ → ℕ → ZMod p) (F : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ F, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ W (min e.1 e.2) (max e.1 e.2) ≠ 0) ∧
  (∀ u v, u < v → v < n → W u v ≠ 0 → Relation.ReflTransGen (fun x y => fAdjB F x y = true) u v)
def AGMSpec (n l L B P : ℕ) {Ω : Type*} [Fintype Ω] (sd : Ω → List (List (List Bool))) (ε : ℝ) :
    Prop :=
  ∀ p, p.Prime → P ≤ p → p < 4 * P → ∀ W : ℕ → ℕ → ZMod p,
    coinProb (fun c : Ω => ¬ ForestOK n W
      (forestDecode p n l L B (List.range n) (sd c) (allRegs p n l L B W (sd c)))) ≤ ε
def GoodPrime (n Fmax : ℕ) (E : Finset (Finset (Fin n))) (p : ℕ) : Prop :=
  ∀ u v : Fin n, ∀ t : ℕ, t ≤ Fmax → (codeg E u v : ℤ) ≠ t → ¬ (p : ℤ) ∣ ((codeg E u v : ℤ) - t)
def resW {n : ℕ} (p : ℕ) (E : Finset (Finset (Fin n))) (D : List (List ℕ)) (u v : ℕ) : ZMod p :=
  codW p E u v - (cntD D u v : ZMod p)
section det
variable {n : ℕ}
theorem resW_ne_zero_iff {p Fmax : ℕ} (E : Finset (Finset (Fin n))) (D : List (List ℕ))
    (hg : GoodPrime n Fmax E p) (hD : GoodD E D) (hDl : D.length ≤ Fmax) (u v : Fin n) :
    resW p E D u.val v.val ≠ 0 ↔ codeg (E \ toFam n D) u v ≠ 0 := by
  have hcod : codW p E u.val v.val = ((codeg E u v : ℕ) : ZMod p) := by
    unfold codW; rw [dif_pos ⟨u.isLt, v.isLt⟩]; rfl
  have hsplit := codeg_sdiff E (toFam_subset E D hD) u v
  have ht := (codeg_le_length D u v).trans hDl
  unfold resW
  rw [hcod, cntD_eq E D hD u v, hsplit, Nat.cast_add, add_sub_cancel_right]
  constructor
  · intro h h0; rw [h0, Nat.cast_zero] at h; exact h rfl
  · intro h h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    apply hg u v _ ht
    · rw [hsplit]; push_cast; omega
    · rw [hsplit]; push_cast; simp only [add_sub_cancel_right]; exact_mod_cast h0
theorem resW_adj_iff {p Fmax : ℕ} (E : Finset (Finset (Fin n))) (D : List (List ℕ))
    (hg : GoodPrime n Fmax E p) (hD : GoodD E D) (hDl : D.length ≤ Fmax) (a b : Fin n) (hab : a ≠ b) :
    resW p E D (min a.val b.val) (max a.val b.val) ≠ 0 ↔ (twoSection (E \ toFam n D)).Adj a b := by
  rcases le_total a.val b.val with h | h
  · rw [min_eq_left h, max_eq_right h, resW_ne_zero_iff E D hg hD hDl a b]
    exact codeg_ne_zero_iff _ a b hab
  · rw [min_eq_right h, max_eq_left h, resW_ne_zero_iff E D hg hD hDl b a, codeg_symm]
    exact codeg_ne_zero_iff _ a b hab
theorem reach_iff_of_forestOK {p : ℕ} (W : ℕ → ℕ → ZMod p) (F : List (ℕ × ℕ))
    (G : SimpleGraph (Fin n)) (hF : ForestOK n W F)
    (hW : ∀ a b : Fin n, a ≠ b → (W (min a.val b.val) (max a.val b.val) ≠ 0 ↔ G.Adj a b))
    (u v : Fin n) : Relation.ReflTransGen (RF F n) u.val v.val ↔ G.Reachable u v := by
  have step : ∀ x y, fAdjB F x y = true →
      ∃ (hx : x < n) (hy : y < n), G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    obtain ⟨e, he, hxy'⟩ := (fAdjB_iff F x y).1 hxy
    obtain ⟨h1, h2, h3, h4⟩ := hF.1 e he
    have hm : x < n ∧ y < n ∧ x ≠ y ∧ W (min x y) (max x y) ≠ 0 := by
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2, h3, h4⟩
      · exact ⟨h2, h1, h3.symm, by rwa [min_comm, max_comm]⟩
    refine ⟨hm.1, hm.2.1, (hW ⟨x, hm.1⟩ ⟨y, hm.2.1⟩ (by simp [Fin.ext_iff, hm.2.2.1])).1 hm.2.2.2⟩
  constructor
  · suffices h : ∀ y, Relation.ReflTransGen (RF F n) u.val y → ∀ hy : y < n, G.Reachable u ⟨y, hy⟩ by
      intro hr; exact h v.val hr v.isLt
    intro y hy
    induction hy with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hc
      obtain ⟨hb, hc', hadj⟩ := step _ _ hbc.1
      exact (ih hb).trans (SimpleGraph.Adj.reachable hadj)
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    refine Relation.ReflTransGen.lift' Fin.val ?_ _ _ h
    intro a b hab
    have hne : a ≠ b := G.ne_of_adj hab
    have hWab := (hW a b hne).2 hab
    have hsymm : ∀ x y, RF F n x y → RF F n y x := by
      intro x y hxy
      obtain ⟨hx, -, -⟩ := step _ _ hxy.1
      exact ⟨by rw [fAdjB_symm]; exact hxy.1, hx⟩
    have hmono : ∀ x y, Relation.ReflTransGen (fun x y => fAdjB F x y = true) x y →
        Relation.ReflTransGen (RF F n) x y := by
      intro x y hxy
      exact Relation.ReflTransGen.mono (fun x y hxy => ⟨hxy, (step x y hxy).2.1⟩) _ _ hxy
    have hlt : min a.val b.val < max a.val b.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    have hmax : max a.val b.val < n := max_lt a.isLt b.isLt
    have hr := hmono _ _ (hF.2 _ _ hlt hmax hWab)
    show Relation.ReflTransGen (RF F n) a.val b.val
    rcases le_total a.val b.val with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle] at hr
    · rw [min_eq_right hle, max_eq_left hle] at hr
      exact rtg_symm hsymm hr
theorem finComp_eq {p Fmax : ℕ} (l L B : ℕ) (E : Finset (Finset (Fin n))) (D : List (List ℕ))
    (hg : GoodPrime n Fmax E p) (hD : GoodD E D) (hDl : D.length ≤ Fmax)
    (seeds : List (List (List Bool)))
    (hF : ForestOK n (resW p E D)
      (forestDecode p n l L B (List.range n) seeds (allRegs p n l L B (resW p E D) seeds))) :
    finComp n l L B p seeds (allRegs p n l L B (codW p E) seeds) D =
      some (trueLabs n (E \ toFam n D)) := by
  unfold finComp
  rw [if_pos (length_allRegs _ _ _ _ _ _), allRegs_sub]
  congr 1
  apply labelsOf_eq
  exact reach_iff_of_forestOK _ _ _ hF (resW_adj_iff E D hg hD hDl)
end det
theorem finComp_prob {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (pr : Ω₁ → ℕ) (sd : Ω₂ → List (List (List Bool))) {n r q l L B P Fmax : ℕ}
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (hq : 2 ≤ q) (hqr : q ≤ r)
    (hrP : r < P) (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E q σ)
    (D : List (List ℕ)) (hD : GoodD E D) (hDl : D.length ≤ Fmax)
    (hpr : ∀ ω, (pr ω).Prime ∧ P ≤ pr ω ∧ pr ω < 4 * P) (ε₁ ε₂ : ℝ)
    (h1 : coinProb (fun ω => ¬ GoodPrime n Fmax E (pr ω)) ≤ ε₁)
    (h2 : AGMSpec n l L B P sd ε₂) (hε₂ : 0 ≤ ε₂) :
    coinProb (fun ω : Ω₁ × Ω₂ =>
      finComp n l L B (pr ω.1) (sd ω.2) (finRegsY (pr ω.1) r q n l L B (sd ω.2) (net σ)) D ≠
        some (trueLabs n (E \ toFam n D))) ≤ ε₁ + ε₂ := by
  classical
  have hsub : ∀ ω : Ω₁ × Ω₂,
      finComp n l L B (pr ω.1) (sd ω.2) (finRegsY (pr ω.1) r q n l L B (sd ω.2) (net σ)) D ≠
        some (trueLabs n (E \ toFam n D)) →
      (¬ GoodPrime n Fmax E (pr ω.1)) ∨ (GoodPrime n Fmax E (pr ω.1) ∧
        ¬ ForestOK n (resW (pr ω.1) E D) (forestDecode (pr ω.1) n l L B (List.range n) (sd ω.2)
          (allRegs (pr ω.1) n l L B (resW (pr ω.1) E D) (sd ω.2)))) := by
    intro ω hne
    by_contra hc
    push Not at hc
    apply hne
    rw [finRegsY_valid (hpr ω.1).1 (lt_of_lt_of_le hrP (hpr ω.1).2.1) hq hqr E hE σ hσ]
    exact finComp_eq l L B E D hc.1 hD hDl _ (hc.2 hc.1)
  refine (coinProb_mono hsub).trans ((coinProb_or_le _ _).trans ?_)
  apply add_le_add
  · rw [coinProb_fst (fun a => ¬ GoodPrime n Fmax E (pr a))]; exact h1
  · apply coinProb_prod_fiber_fst (fun a b => GoodPrime n Fmax E (pr a) ∧
      ¬ ForestOK n (resW (pr a) E D) (forestDecode (pr a) n l L B (List.range n) (sd b)
          (allRegs (pr a) n l L B (resW (pr a) E D) (sd b)))) ε₂ hε₂
    intro a
    by_cases hga : GoodPrime n Fmax E (pr a)
    · refine (coinProb_mono fun b hb => hb.2).trans ?_
      exact h2 (pr a) (hpr a).1 (hpr a).2.1 (hpr a).2.2 _
    · refine (coinProb_mono (B := fun _ : Ω₂ => False) fun b hb => (hga hb.1).elim).trans ?_
      rw [coinProb_false]; exact hε₂
end HypRecov.FIN

end
section
open PunctSketch
namespace HypRecov.FIN
open HypRecov.PR HypRecov.ALG
abbrev PCoin (P : ℕ) := Fin (primeTrials P finS) → Fin (primeBits P) → Fin 2
def finPrime (P : ℕ) (ω : PCoin P) : ℕ := pickPrime P (primeBits P) (primeTrials P finS) ω
section prime
variable {n : ℕ}
noncomputable def badX (E : Finset (Finset (Fin n))) (P Fmax : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin n × Fin n × Fin (Fmax + 1))).biUnion fun x =>
    if (codeg E x.1 x.2.1 : ℤ) ≠ (x.2.2.val : ℤ) then
      (((codeg E x.1 x.2.1 : ℤ) - x.2.2.val).natAbs.primeFactors).filter (P ≤ ·)
    else ∅
theorem codeg_le_two_pow (E : Finset (Finset (Fin n))) (u v : Fin n) : codeg E u v ≤ 2 ^ n := by
  unfold codeg
  refine (Finset.card_filter_le _ _).trans ((Finset.card_le_univ E).trans ?_)
  simp
theorem badX_card (E : Finset (Finset (Fin n))) (P Fmax : ℕ) (hP : 2 ≤ P) :
    (badX E P Fmax).card ≤ finX0 n Fmax := by
  unfold badX finX0
  refine (Finset.card_biUnion_le_card_mul _ _ (n + Fmax + 1) ?_).trans ?_
  · intro x _
    split_ifs with h
    · refine le_of_lt (card_primeFactors_ge_lt _ (sub_ne_zero.2 h) _ P hP ?_)
      have h1 := Int.natAbs_sub_le (codeg E x.1 x.2.1 : ℤ) (x.2.2.val : ℤ)
      simp only [Int.natAbs_natCast] at h1
      have h2 := codeg_le_two_pow E x.1 x.2.1
      have h3 : x.2.2.val < 2 ^ Fmax := lt_of_le_of_lt (Nat.le_of_lt_succ x.2.2.isLt) Nat.lt_two_pow_self
      have h4 : 2 ^ n ≤ 2 ^ (n + Fmax) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 2 ^ Fmax ≤ 2 ^ (n + Fmax) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 : 2 ^ (n + Fmax + 1) = 2 * 2 ^ (n + Fmax) := by rw [pow_succ]; ring
      omega
    · simp
  · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring_nf; exact le_refl _
theorem lenP_two_pow (e : ℕ) : lenP (2 ^ e) = e + 3 := by
  unfold lenP
  rw [show 4 * 2 ^ e = 2 ^ (e + 2) by rw [pow_add]; ring, Nat.log_pow (by norm_num)]
theorem finE_bound (P0 n Fmax : ℕ) :
    3584 * (finE P0 n Fmax + 3) * finX0 n Fmax ≤ 2 ^ finE P0 n Fmax ∧
      P0 < 2 ^ finE P0 n Fmax ∧ 2 ^ 20 ≤ 2 ^ finE P0 n Fmax := by
  set a := Nat.log 2 (P0 + finX0 n Fmax)
  have hlt : P0 + finX0 n Fmax < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hpa : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have he : finE P0 n Fmax = 2 * a + 42 := rfl
  have hpow : 2 ^ (2 * a + 42) = 2 ^ 42 * (2 ^ a * 2 ^ a) := by
    rw [show 2 * a + 42 = 42 + a + a by ring, pow_add, pow_add, mul_assoc]
  have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [he, hpow]
    have hX : finX0 n Fmax ≤ 2 * 2 ^ a := by omega
    have hA : 2 * a + 42 + 3 ≤ 47 * 2 ^ a := by omega
    calc 3584 * (2 * a + 42 + 3) * finX0 n Fmax ≤ 3584 * (47 * 2 ^ a) * (2 * 2 ^ a) := by
          gcongr
      _ = 336896 * (2 ^ a * 2 ^ a) := by ring
      _ ≤ 2 ^ 42 * (2 ^ a * 2 ^ a) := by gcongr; norm_num
  · rw [he]
    have : 2 ^ (a + 1) ≤ 2 ^ (2 * a + 42) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rw [he]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem finPrime_spec (P0 n Fmax : ℕ) (ω : PCoin (finP P0 n Fmax)) :
    (finPrime _ ω).Prime ∧ finP P0 n Fmax ≤ finPrime _ ω ∧ finPrime _ ω < 4 * finP P0 n Fmax := by
  have h20 := (finE_bound P0 n Fmax).2.2
  exact ⟨pickPrime_prime _ _ _ ω, pickPrime_mem _ _ _ (by unfold finP; omega) ω⟩
theorem arith_bound (P e X c : ℕ) (hb : 3584 * (e + 3) * X ≤ P) (hc : c ≤ X) (hP : 0 < P) :
    ((42 * (e + 3) : ℕ) : ℝ) * (c * (2 / (3 * P))) ≤ 1 / 128 := by
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have hbR : (3584 : ℝ) * (e + 3) * X ≤ P := by exact_mod_cast hb
  have hcR : (c : ℝ) ≤ X := by exact_mod_cast hc
  rw [show (c : ℝ) * (2 / (3 * P)) = c * 2 / (3 * P) by ring, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  push_cast
  have hE0 : (0 : ℝ) ≤ e + 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcR hE0]
theorem goodPrime_prob (E : Finset (Finset (Fin n))) (P0 Fmax : ℕ) :
    coinProb (fun ω : PCoin (finP P0 n Fmax) => ¬ GoodPrime n Fmax E (finPrime _ ω)) ≤ 1 / 64 := by
  classical
  obtain ⟨hb, -, h20⟩ := finE_bound P0 n Fmax
  have hPdef : finP P0 n Fmax = 2 ^ finE P0 n Fmax := rfl
  generalize hPg : finP P0 n Fmax = P at *
  have hP20 : 2 ^ 20 ≤ P := by rw [hPdef]; exact h20
  rw [← hPdef] at hb
  have hX : ∀ x, ¬ GoodPrime n Fmax E x → x.Prime → P ≤ x → x < 4 * P → x ∈ badX E P Fmax := by
    intro x hx hxp hPx _
    unfold GoodPrime at hx
    push Not at hx
    obtain ⟨u, v, t, ht, hne, hdvd⟩ := hx
    unfold badX
    rw [Finset.mem_biUnion]
    refine ⟨(u, v, ⟨t, Nat.lt_succ_of_le ht⟩), Finset.mem_univ _, ?_⟩
    simp only
    rw [if_pos hne, Finset.mem_filter]
    exact ⟨mem_primeFactors_of_dvd _ (sub_ne_zero.2 hne) x hxp hdvd, hPx⟩
  have h := coinProb_pickPrime_bad_le' P finS hP20 (fun x => ¬ GoodPrime n Fmax E x) _ hX
  refine h.trans ?_
  have hc := badX_card E P Fmax (by omega)
  have hlen : primeTrials P finS = 42 * (finE P0 n Fmax + 3) := by
    unfold primeTrials finS; rw [hPdef, lenP_two_pow]; ring
  rw [hlen]
  have key := arith_bound P (finE P0 n Fmax) (finX0 n Fmax) _ hb hc (by omega)
  have : ((1 : ℝ) / 2) ^ finS = 1 / 128 := by unfold finS; norm_num
  rw [this]; linarith
theorem finComp_prob_concrete {Ω₂ : Type*} [Fintype Ω₂] [Nonempty Ω₂]
    (sd : Ω₂ → List (List (List Bool))) {r q l L B P0 Fmax : ℕ}
    (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = r) (hq : 2 ≤ q) (hqr : q ≤ r)
    (hrP : r < P0) (σ : List (Finset (Fin n) × ℤ)) (hσ : IsValidStream E q σ)
    (D : List (List ℕ)) (hD : GoodD E D) (hDl : D.length ≤ Fmax) (ε₂ : ℝ)
    (h2 : AGMSpec n l L B (finP P0 n Fmax) sd ε₂) (hε₂ : 0 ≤ ε₂) :
    coinProb (fun ω : PCoin (finP P0 n Fmax) × Ω₂ =>
      finComp n l L B (finPrime _ ω.1) (sd ω.2)
          (finRegsY (finPrime _ ω.1) r q n l L B (sd ω.2) (net σ)) D ≠
        some (trueLabs n (E \ toFam n D))) ≤ 1 / 64 + ε₂ :=
  finComp_prob (finPrime (finP P0 n Fmax)) sd E hE hq hqr
    (lt_trans hrP (finE_bound P0 n Fmax).2.1) σ hσ D hD hDl (finPrime_spec P0 n Fmax) _ _
    (goodPrime_prob E P0 Fmax) h2 hε₂
theorem goodD_of_genuine {k : ℕ} (E : Finset (Finset (Fin n))) (D : List (List ℕ))
    (h : Genuine n k E D) : GoodD E D ∧ D.length ≤ k * (n - 1) :=
  ⟨⟨h.1, h.2.1⟩, h.2.2⟩
end prime
end HypRecov.FIN

end
section
namespace HypRecov.K2
def sampU (n : ℕ) (col : List (List ℕ)) (i c : ℕ) : List ℕ :=
  (List.range n).filter (fun a => (col.getD i []).getD a 0 == c)
def sampSeeds (Lφ B S : ℕ) (seedBits : List (List (List Bool))) (i c : ℕ) : List (List (List Bool)) :=
  AGM.cutSeeds Lφ B S ((seedBits.getD i []).getD c [])
def k2Cert (p n l Lφ B S L h : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (regs : List (List (List (AGM.Regs p)))) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun i => (List.range h).flatMap fun c =>
    AGM.forestDecode p n l Lφ B (sampU n col i c) (sampSeeds Lφ B S seedBits i c)
      ((regs.getD i []).getD c [])
def k2Regs (p n l Lφ B S L h : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (W : ℕ → ℕ → ZMod p) : List (List (List (AGM.Regs p))) :=
  (List.range L).map fun i => (List.range h).map fun c =>
    (sampU n col i c).map (AGM.vertexRegs p n l Lφ B (sampU n col i c) W (sampSeeds Lφ B S seedBits i c))
end HypRecov.K2

end
section
namespace HypRecov.K2
def k2h (r : ℕ) : ℕ := 2 ^ Nat.clog 2 (r + 1)
def k2Z (n : ℕ) : ℕ := n + 128
def k2L (n r : ℕ) : ℕ := AS.asL (k2h r) (k2Z n)
def k2M (n r : ℕ) : ℕ := k2L n r * k2h r * AGM.agmL n * n
def k2B (n r : ℕ) : ℕ := 4 * (Nat.log 2 (k2M n r) + 9)
def k2P0 (n r : ℕ) : ℕ := 512 * k2M n r * k2B n r * (GF.d (AGM.agmLevel n) + 1) * (n * n) + n * n + r
def k2P (n r : ℕ) : ℕ := FIN.finP (k2P0 n r) n 0
def k2S (n P : ℕ) : ℕ := AGM.seedLen (AGM.agmLevel n) (AGM.agmBz (4 * P))
def k2m (n B P : ℕ) : ℕ := AGM.agmL n * (B * k2S n P)
def k2MF (n : ℕ) : ℕ := AGM.agmL n * n
def k2BF (n : ℕ) : ℕ := 4 * (Nat.log 2 (k2MF n) + 9)
def k2P0F (n r : ℕ) : ℕ := 512 * k2MF n * k2BF n * (GF.d (AGM.agmLevel n) + 1) * (n * n) + n * n + r + 1
def k2PF (n r : ℕ) : ℕ := FIN.finP (k2P0F n r) n (n - 1)
end HypRecov.K2

end
section
namespace HypRecov.K2
open PunctSketch HypRecov.PR
theorem rtg_of_FR (F : List (ℕ × ℕ)) (x y : ℕ) (h : AGM.FR F x y) :
    Relation.ReflTransGen (fun a b => FIN.fAdjB F a b = true) x y := by
  induction h with
  | rel a b hab =>
    exact Relation.ReflTransGen.single ((FIN.fAdjB_iff F a b).2 ⟨_, hab, Or.inl ⟨rfl, rfl⟩⟩)
  | refl a => exact Relation.ReflTransGen.refl
  | symm a b _ ih =>
    have : Std.Symm (fun a b => FIN.fAdjB F a b = true) :=
      ⟨fun a b hh => by rw [FIN.fAdjB_symm]; exact hh⟩
    exact Relation.ReflTransGen.stdSymm.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
theorem forestOK_of_spanning {n p : ℕ} (W : ℕ → ℕ → ZMod p) (F : List (ℕ × ℕ))
    (hF : AGM.IsSpanningForest (AGM.sAdj (List.range n) W) (List.range n) F) : FIN.ForestOK n W F := by
  refine ⟨fun e he => ?_, fun u v huv hv hW => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hF.1 e he
    exact ⟨List.mem_range.1 h1, List.mem_range.1 h2, h3, h4⟩
  · have hs : AGM.sAdj (List.range n) W u v :=
      ⟨List.mem_range.2 (by omega), List.mem_range.2 hv, by omega, by
        rw [min_eq_left huv.le, max_eq_right huv.le]; exact hW⟩
    have := (hF.2.1 u (List.mem_range.2 (by omega)) v (List.mem_range.2 hv)).2 (.rel _ _ hs)
    exact rtg_of_FR F u v this
def finSd (n B P : ℕ) (c : Fin (k2m n B P) → Fin 2) : List (List (List Bool)) :=
  AGM.cutSeeds (AGM.agmL n) B (k2S n P) (bitsOf c)
theorem agmSpec_std (n B P : ℕ) (hnP : n * n ≤ P) :
    FIN.AGMSpec n (AGM.agmLevel n) (AGM.agmL n) B P (finSd n B P)
      (AGM.agmL n * (n * ((13 / 16 : ℝ) ^ B + B * ((GF.d (AGM.agmLevel n) + 1) *
        (2 * (n * n : ℕ) / (P : ℝ)))))) := by
  intro p hp hPp hp4 W
  have : Fact p.Prime := ⟨hp⟩
  have hU : (List.range n).Nodup := List.nodup_range
  have hUn : ∀ u ∈ List.range n, u < n := fun u hu => List.mem_range.1 hu
  have hz : p ≤ 2 ^ AGM.agmBz (4 * P) := hp4.le.trans (AGM.le_two_pow_agmBz (4 * P))
  have key := AGM.forest_bad_le_flat n (AGM.agmLevel n) (AGM.agmL n) B (AGM.agmBz (4 * P))
    (List.range n) hU hUn W (by omega) (AGM.four_nn_le_agmLevel n) hz
    (by rw [List.length_range]; exact AGM.lt_two_pow_agmL n)
  refine le_trans (coinProb_mono (fun c hc hF => hc (forestOK_of_spanning W _ hF))) (le_trans key ?_)
  rcases Nat.eq_zero_or_pos P with hP0 | hPpos'
  · subst hP0; omega
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hPpos'
  have hPp' : (P : ℝ) ≤ p := by exact_mod_cast hPp
  have h1 : (2 * (n * n : ℕ) / (p : ℝ)) ≤ 2 * (n * n : ℕ) / (P : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hPpos hPp'
  rw [List.length_range]
  gcongr
end HypRecov.K2

end
section
namespace HypRecov.K2
def k2Dec (n r : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool))) (pK : ℕ)
    (regsK : List (List (List (AGM.Regs pK)))) (p0 : ℕ) (seedsF : List (List (List Bool)))
    (regsF : List (AGM.Regs p0)) : List Bool :=
  let D := bridges n r (k2Cert pK n (AGM.agmLevel n) (AGM.agmL n) (k2B n r) (k2S n (k2P n r))
    (k2L n r) (k2h r) col seedBits regsK)
  match FIN.finComp n (AGM.agmLevel n) (AGM.agmL n) (k2BF n) p0 seedsF regsF D with
  | some lab => FIN.finalOut n 2 D lab
  | none => []
end HypRecov.K2

end


