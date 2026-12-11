-- Prove2me | Definitions.hex_52.hex_07.Def_SQChunk074lj
-- name    : SQChunk074lj
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T14:02:05.231866+00:00
-- url     : https://prove2.me/theorems/520752ee-79d7-53da-a495-455818745540
-- title:
--   SQChunk074lj
-- statement:
--   SQChunk074lj is the next block chunk after SQChunk074li in the square-exponent development (chain ...lh->li->lj). Its sole first import is the published SERVER module Definitions.Def_SQChunk074li (PUBLISHED run521 1st poll, job 4e6f7f8c-6016-4216-bbe4-e858b2f722f4, theorem_id ba6fb42b-f7c3-530d-a6e0-404658c04253, server sha c7c34a05 == posted; server name verified from li poll metadata = SQChunk074li exactly as staged L1). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (future waiver ledger: 075a hb750k+075b hb900k CONFIRMED embed verbatim; 081a hb550000->parent_ext CONFIRMED-NECESSARY embed verbatim, stripped 6a0e3cc4 KNOWN-BAD; 076b/c/d+077c+078d UNNECESSARY gate-drop-line fresh-restage, 078d stripped 08ce4774 prepackaged gatedrop own-rebuild before its turn; 097a hb4000000 UNPROVEN record-or-HOLD before its turn). CONDITIONAL notation: local-notation family canary-cleared (SQ074le run516) PASS-WITH-NOTE; lj itself has ZERO local notation per scan. Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/local notation absent); gate521 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lj (3.6s) WALL 6.18s <=120s peakRSS 7376300KiB pinned v4.33.1 shared-cache squareexp sandbox (sandbox byte-identical, sha asserted; sandbox-clear 0s), FULL64 recomputed fresh == metadata handoffs/sq074lj-prestage/Def_SQChunk074lj/metadata.json (068c7d16).

import Definitions.hex_ba.hex_6f.Def_SQChunk074li

set_option autoImplicit false

/-! # Growth estimates for a single encoded phase -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u d d' i k b v Δ Δ' : ℕ} {ρ C : ℝ}

private theorem exponent {a b i j : ℕ} (h : a ≤ b) (hb : 0 < b) (hk : i ≤ j) : a ^ i ≤ b ^ j :=
  (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hb hk)

theorem Completion.one (D : Inside S L T P u d i) (H : Enough S L) (hσ : 0 ≤ L.σ)
    (hn : i + 1 ≤ L.steps) (hk : 0 < k) (hr : k ≤ L.K) (hv : v ≤ u)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hl : 4 + ρ + C ≤ L.K)
    (q : Phase.Output S T P L.w L.r u v Δ Δ' d' k ρ C L.σ) :
    Nonempty (Completion S L T P u v Δ Δ' d' i 1 ρ C) := by
  have hi : i ≤ L.steps := by omega
  have hA := H.pos
  have hB := exponent (D.base H hi) hA hr
  have he : (Phase.rate S T L.r P) ^ k ≤ L.extra := exponent (D.rate H hi) (by positivity) hr
  have hs : (Phase.short S T L.r P) ^ k ≤ L.small ^ L.K :=
    exponent (D.short H hi) (by unfold Limits.small; positivity) hr
  have hz : 0 ≤ S.fringe.Z + L.σ := add_nonneg S.fringe.total_nonneg hσ
  let Q := Phase.after S T L.r P k ρ C L.σ
  have bound (a c : ℕ) (hb : a ≤ L.K ^ i * c) : k * a ≤ L.K ^ (i + 1) * c := by
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul hr hb
  have hp : Inside S L q.next Q v d' (i + 1) := by
    refine ⟨?_, D.lower.trans q.lower, ?_, q.degree, q.core, q.single,
      q.spans.trans hB, q.counters.trans hB, ?_, ?_, ?_, bound _ _ D.load,
      Nat.mul_pos hk D.reach, bound _ _ D.origins, ?_, ?_, ?_⟩
    · have := D.height
      have := q.height
      rw [Nat.succ_mul]
      omega
    · have := D.upper
      have := q.upper
      rw [Nat.succ_mul]
      omega
    · exact q.bits.trans (Nat.mul_le_mul (Nat.add_le_add_left (D.tags hi) 1) he)
    · change P.tag + _ ≤ _
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add D.tag he
    · exact (hv.trans D.capacity).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk))
    · exact add_nonneg (mul_nonneg hρ D.width) (mul_nonneg hC hz)
    · exact add_nonneg D.mass (mul_nonneg (by norm_num) D.width)
    · let Z := S.fringe.Z + L.σ
      change 0 ≤ Z at hz
      change (P.mass + 2 * P.width) + (ρ * P.width + C * Z) + Z ≤ _
      calc
        _ ≤ (4 + ρ + C) * (P.mass + P.width + Z) := by
          nlinarith only [D.mass, D.width, hz, mul_nonneg hρ D.mass, mul_nonneg hC D.mass,
            mul_nonneg hρ hz, mul_nonneg hC D.width]
        _ ≤ (L.K : ℝ) * ((L.K ^ i : ℕ) * (L.start.mass + L.start.width + Z)) :=
          mul_le_mul hl D.potential (add_nonneg (add_nonneg D.mass D.width) hz) (Nat.cast_nonneg _)
        _ = _ := by rw [pow_succ', Nat.cast_mul, mul_assoc]
  refine ⟨⟨q.next, Q, hp, le_rfl, q.labels, by simpa using q.few.trans hs,
    fun t ht => (q.small t ht).trans hs, q.scale, q.size, ?_, q.transfer⟩⟩
  rw [one_mul]
  refine q.cost.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (D.hosts hi)) ?_)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (D.seats hi)) hs))
  exact exponent (Nat.add_le_add_left (D.short H hi) _) (by omega) hr

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Composition of an encoded sequence with uniform budgets -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u v w d d' d'' i k b n n' Δ Δ' Δ'' : ℕ} {ρ ρ' C C' : ℝ}

private theorem weaken {X : Assembly.Snapshot.{1} F S.input S.output}
    {A B : Snapshot.Data S T u → Prop} (h : ∀ i, A i → B i) {G : Set (Table F)}
    (ht : Transforms F k G X (Snapshot.restrict A) n) :
    Transforms F k G X (Snapshot.restrict B) n := by
  obtain ⟨f, hf, he⟩ := ht
  refine ⟨f, hf, fun s => ?_⟩
  obtain ⟨I, _, q, c, hw, hc⟩ := he s
  exact ⟨I, inferInstance, fun j => ⟨(q j).val, h _ (q j).property⟩, c, hw, hc⟩

private theorem Completion.relax (p : Completion S L T P u v Δ Δ' d' i n ρ C)
    (hd : d' ≤ d'') (hg : Δ' ≤ Δ'') (hρ : ρ ≤ ρ') (hc : C ≤ C')
    (hx : 0 ≤ P.width) (hs : 0 ≤ L.σ) :
    Nonempty (Completion S L T P u v Δ Δ'' d'' i n ρ' C') := by
  have hi : Inside S L p.next p.budget v d'' (i + n) :=
    { p.inside with degree := p.inside.degree.trans hd }
  have hZ := add_nonneg S.fringe.total_nonneg hs
  refine ⟨⟨p.next, p.budget, hi, p.width.trans (by gcongr), p.labels, p.few, p.small,
     p.scale, p.size, p.cost, ?_⟩⟩
  refine weaken ?_ p.transfer
  intro t ht
  exact { ht with bounded := ht.bounded.mono hg (by unfold degreeBound; omega) le_rfl }

private theorem Completion.chain (p : Completion S L T P u v Δ Δ' d' i n ρ C)
    (q : Completion S L p.next p.budget v w Δ' Δ'' d'' (i + n) n' ρ' C') (hp : 0 ≤ ρ') :
    Nonempty (Completion S L T P u w Δ Δ'' d'' i (n + n') (ρ' * ρ) (ρ' * C + C')) := by
  let A := p.labels ∪ q.labels
  let j := max p.scale q.scale
  have hi := q.inside
  rw [Nat.add_assoc] at hi
  refine ⟨⟨q.next, q.budget, hi, ?_, A, ?_, ?_, j, p.size + q.size, ?_, ?_⟩⟩
  · linarith only [q.width, mul_le_mul_of_nonneg_left p.width hp]
  · rw [add_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add p.few q.few)
  · intro k hk
    exact (Finset.mem_union.mp hk).elim (p.small k) (q.small k)
  · rw [add_mul]
    exact Nat.add_le_add p.cost q.cost
  · have g := p.transfer.widen (v := j) (L' := Allowed F L.w ∪ ↑A)
      (le_max_left _ _) (fun _ h => h.imp_right (Finset.mem_union_left _))
    have g' := q.transfer.widen (v := j) (L' := Allowed F L.w ∪ ↑A)
      (le_max_right _ _) (fun _ h => h.imp_right (Finset.mem_union_right _))
    exact g.comp g'

private theorem Sequence.positive (q : Sequence F k Δ Δ' d d' b n ρ C) :
    0 < b ∧ 0 ≤ ρ := by
  induction q with
  | one _ hb _ _ hr _ _ => exact ⟨hb, hr⟩
  | comp _ _ ih ih' => exact ⟨Nat.mul_pos ih.1 ih'.1, mul_nonneg ih'.2 ih.2⟩
  | relax _ _ _ hr _ ih => exact ⟨ih.1, ih.2.trans hr⟩

theorem Sequence.run (q : Sequence F L.K Δ Δ' d d' b n ρ C)
    (H : Enough S L) (hσ : 0 ≤ L.σ) (t : Inside S L T P u d i) (hn : i + n ≤ L.steps)
    (hu : u = b * v) (hv : 0 < v) (hdiv : S.z ∣ v) (hU : u ∣ S.U) (hU' : u ≤ S.U) :
    Nonempty (Completion S L T P u v Δ Δ' d' i n ρ C) := by
  induction q generalizing T P u v i with
  | one q hb hp hr hρ hc hl =>
    have hk : 2 ≤ L.K := by exact_mod_cast (show (2 : ℝ) ≤ L.K by linarith)
    have h := t.input H hσ hn hr hk hp hu hv hdiv hU hU'
    obtain ⟨r⟩ := q _ _ _ _ _ _ _ _ h
    exact Completion.one t H hσ hn hp hr (by rw [hu]; exact Nat.le_mul_of_pos_left _ hb) hρ hc hl r
  | @comp Δ Δ' Δ'' d d' d'' b b' n n' ρ ρ' C C' p q ih ih' =>
    have hu' : u = b * (b' * v) := by rw [hu, mul_assoc]
    have hm : 0 < b' * v := Nat.mul_pos q.positive.1 hv
    have hmid : b' * v ≤ u := by rw [hu']; exact Nat.le_mul_of_pos_left _ p.positive.1
    have hd : b' * v ∣ u := by rw [hu']; exact dvd_mul_left _ _
    obtain ⟨a⟩ := ih t (by omega) hu' hm (hdiv.mul_left b') hU hU'
    obtain ⟨f⟩ := ih' a.inside (by omega) rfl hv hdiv (hd.trans hU) (hmid.trans hU')
    exact a.chain f q.positive.2
  | relax p hd hw hr hc ih =>
    obtain ⟨f⟩ := ih t hn hu hv hdiv hU hU'
    exact f.relax hw hd hr hc t.width hσ

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end


