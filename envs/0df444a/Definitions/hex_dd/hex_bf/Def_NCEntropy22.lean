-- Prove2me | Definitions.hex_dd.hex_bf.Def_NCEntropy22
-- name    : NCEntropy22
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:55:08.120955+00:00
-- url     : https://prove2.me/theorems/ddbfbe39-4837-54f4-8f3c-89cf72a10c5e
-- title:
--   Reports and residual entropy of a Bell pair
-- statement:
--   The two rows of reports have the joint public law obtained by projecting the full mask experiment. For paired uniform words, the kernel of the report map determines the number of indistinguishable shifts and hence the entropy of the reported symbols. Local isometries identify the residual output for each combination of first-port activation and second-port switching.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.SplitObservation, Noncomputability.DetailMass, Noncomputability.SeedAgreement, Noncomputability.BellDrawLaw.

import Definitions.hex_a3.hex_b6.Def_NCEntropy21
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Noncomputability.SplitObservation -/
section
/-! # A reversible split and a joint measurement of the surviving registers -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {A B V K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

variable {Z O : Type} [Fintype Z] [DecidableEq Z] [Fintype O] [DecidableEq O]

theorem law_then {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
    {X : Type} [Fintype X] (p : X → ℝ) (f : X → A) (g : A → V) :
    law (law p f) g = law p (fun x => g (f x)) := by
  funext z
  unfold law
  have h (a : A) : (if g a = z then ∑ x, if f x = a then p x else 0 else 0) =
      ∑ x, if f x = a then (if g a = z then p x else 0) else 0 := by
    by_cases e : g a = z <;> simp [e]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

theorem split_entropy (v : A → V) (k : A → K) (ρ : QIT.State (A × B))
    (inj : Function.Injective (fun a => (v a,k a)))
    (diag : ∀ i j, i ≠ j → block ρ.matrix i j = 0) :
    (splitOutput v k ρ).vonNeumann = ρ.vonNeumann := by
  rw [splitOutput, QIT.State.vonNeumann_reindex]
  exact encode_entropy _ _ inj diag

theorem split_law (v : A → V) (k : A → K) (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) :
    observationLaw ((QIT.Channel.idChannel K).prod Γ) (splitOutput v k ρ) =
      law (observationLaw Γ ρ) (fun i => (v i.1,k i.1,i.2)) := by
  funext ⟨i,j,z⟩
  let f := fun a => (v a, k a)
  have eq : observationLaw ((QIT.Channel.idChannel K).prod Γ)
      (splitOutput v k ρ) (i,j,z) = observationLaw Γ (encodeRecord f ρ) ((i,j),z) := by
    apply congrArg Complex.re
    change QIT.MatrixMap.kron (QIT.Channel.idChannel V).map
      (QIT.MatrixMap.kron (QIT.Channel.idChannel K).map Γ.map)
        (splitOutput v k ρ).matrix (i,j,z) (i,j,z) =
      QIT.MatrixMap.kron (QIT.Channel.idChannel (V × K)).map Γ.map
        (encodeRecord f ρ).matrix ((i,j),z) ((i,j),z)
    simp only [QIT.MatrixMap.kron_idChannel_left_apply_slice]
    erw [QIT.MatrixMap.kron_idChannel_left_apply_slice]
    rfl
  rw [eq, observation_push]
  simp only [law, f, Prod.mk.injEq, and_assoc]

theorem split_weights (v : A → V) (k : A → K) (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) (i : V) :
    ((splitOutput v k ρ).marginalA.matrix i i).re =
      law (observationLaw Γ ρ) (fun j => v j.1) i := by
  rw [observation_fst ((QIT.Channel.idChannel K).prod Γ), split_law]
  rw [← law_then (observationLaw Γ ρ) (fun j => (v j.1,k j.1,j.2)) Prod.fst]
  simp [law, Fintype.sum_prod_type]

theorem split_observed (v : A → V) (k : A → K) (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B))
    (g : K × Z → O) :
    ∃ Φ : QIT.Channel (K × B) O,
      (((QIT.Channel.idChannel V).prod Φ).applyState (splitOutput v k ρ)).matrix =
        Matrix.diagonal fun z =>
          (law (observationLaw Γ ρ) (fun j => (v j.1,g (k j.1,j.2))) z : ℂ) := by
  let Δ := (QIT.Channel.idChannel K).prod Γ
  have off (i j) (ne : i ≠ j) : block (splitOutput v k ρ).matrix i j = 0 := by
    ext ⟨x,u⟩ ⟨y,w⟩ : 1
    change block (encodeRecord (fun a => (v a,k a)) ρ).matrix (i,x) (j,y) u w = 0
    rw [encode_blocks, if_neg (fun e => ne (congrArg Prod.fst e)), Matrix.zero_apply]
  refine ⟨(QIT.Channel.prepare (fun z => QIT.Classical.basisState (g z))).comp Δ, ?_⟩
  rw [observation_read Δ _ g off]
  simp only [Δ, split_law, law_then]


end Noncomputability.Sampling
end

/- Noncomputability.DetailMass -/
section
/-! # Projecting the full mask experiment onto the two rows of reports -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

private theorem transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) {p : X → ℝ} {q : Y → ℝ} (h : ∀ x, p x = q (e x)) :
    law p e = q := by
  funext y
  calc
    _ = ∑ x, if e x = y then q (e x) else 0 := by simp only [law, h]
    _ = _ := (e.sum_comp (fun u => if u = y then q u else 0)).trans (by simp)

private theorem combine {X Y U V : Type} [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq V]
    {p : X → ℝ} {q : Y → ℝ} {r : U → ℝ} {s : V → ℝ} {f : X → U} {g : Y → V}
    (h : law p f = r) (t : law q g = s) :
    law (fun x : X × Y => p x.1 * q x.2) (fun x => (f x.1,g x.2)) =
      fun y => r y.1 * s y.2 := by
  rw [pair_push p q f g, h, t]

private theorem chain {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {p : X → ℝ} {q : Y → ℝ} {r : Z → ℝ}
    {f : X → Y} {g : Y → Z} (e : law p f = q) (h : law q g = r) :
    law p (g ∘ f) = r := by
  rw [← h, ← e, law_then]
  rfl

private theorem identity_law {X : Type} [Fintype X] [DecidableEq X] (p : X → ℝ) :
    law p id = p := by
  funext x
  rw [law, sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

private theorem forget {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : X → ℝ) (q : Y → ℝ) (hq : ∑ y, q y = 1) : law (fun z : X × Y => p z.1 * q z.2) Prod.fst = p := by
  funext x
  simp [law, Fintype.sum_prod_type, ← mul_sum, hq]

theorem detail_projection (b : ℕ)
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (t : Fin n → ℝ) (P R : Fin n → Fin n → ℝ) :
    law (detailMass up act sw t P R) (unpack (b := b)) = experimentMass up act sw t P R := by
  let H := Fin n → Hash b
  letI := Switching.hash_nonempty b
  let e : Details b n ≃ BellDraw.Experiment b n × H :=
    { toFun := fun z => (unpack z,z.2.2)
      invFun := fun z => (z.1.1,z.1.2,z.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have one : ∑ _ : H, (Fintype.card H : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  exact chain (transport e (fun _ => rfl)) (forget (experimentMass up act sw t P R) _ one)

/-- The first table is already in the ordinary mask draw. The second
is sampled independently. Both are retained alongside the port modes. -/
theorem detail_rows (b : ℕ)
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (t : Fin n → ℝ) (P R : Fin n → Fin n → ℝ) :
    law (detailMass up act sw t P R) (rowsOf (b := b)) =
      fun z => partsMass (4/5) (rawRate p) (rawRate p) (p^3) t P z.1 *
        partsMass 0 p 0 (p^3) t R z.2 := by
  let D := Fin n → Decision n
  let H := Fin n → Hash b
  let M := Fin n → Mode
  let choices (w : (D × D) × H) :=
    (decisionArray (rawRate p) (p^3) t P w.1.1 * decisionArray p (p^3) t R w.1.2) *
      (Fintype.card H : ℝ)⁻¹
  let e : Details b n ≃ BellDraw b n × ((D × D) × H) := Equiv.refl _
  let j : ((M × M) × H) × ((D × D) × H) ≃ Parts b n × Parts b n :=
    { toFun := fun w => ((w.1.1.1,w.1.2,w.2.1.1),(w.1.1.2,w.2.2,w.2.1.2))
      invFun := fun z => (((z.1.1,z.2.1),z.1.2.1),(z.1.2.2,z.2.2.2),z.2.2.1)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h := combine (mode_hash_law b up act sw hu ha hs) (identity_law choices)
  refine chain (transport e ?_) (chain h (transport j ?_))
  · intro z
    simp only [detailMass, experimentMass, unpack, choices, e, Equiv.refl_apply, mul_assoc, H]
  · intro z
    simp only [partsMass, choices, j, Equiv.coe_fn_mk, H]
    ring

theorem compress_law (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    law (fullMass r h up act sw) compress = fun z => keepMass p z.1 * tapeMass r h z.2 := by
  let t := r.markRate
  let P := h.rate (p^5)
  let R := fun j i => h.rate (p^5) i j
  have rows := detail_rows b up act sw hu ha hs t P R
  have left := parts_law b (4/5) (rawRate p) (rawRate p) (p^3) t P
  have right := parts_law b 0 p 0 (p^3) t R
  have both := chain rows (combine left right)
  have all := combine both (identity_law (coinMass r.V r.γ : Coins m k → ℝ))
  let D := Seeds b r.n × Masks r.n
  let join : (D × D) × Coins m k ≃ Keeps r.n × Tape m k b r.n :=
    { toFun := fun z => ((z.1.1.2,z.1.2.2),z.1.1.1,z.1.2.1,z.2)
      invFun := fun w => (((w.2.1,w.1.1),(w.2.2.1,w.1.2)),w.2.2.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine chain all (transport join ?_)
  intro z
  simp only [keepMass, tapeMass, join, Equiv.coe_fn_mk, P, R, t]
  ring

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SeedAgreement -/
section
/-! # Agreement of seed reports with both Bell decisions -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical

variable {b n : ℕ}

theorem first_agrees (ω : BellDraw b n) (x : Fin n → Decision n) :
    marks (assemble (modeX ω) ω.1.2.2.2 x) = firstMarks ω (marked x) := by
  funext i
  by_cases hi : Sum.inr () ∈ mask ω i
  · have no : report ω i = none := by
      by_contra h
      rw [eligible ω i h] at hi
      exact (notMem_empty _) hi
    simp [marks, assemble, modeX, hi, seedMark, firstMarks, firstWidth, initialFirst, raw, whole, no]
  · rcases hr : report ω i with _ | (_ | _) <;>
      simp [marks, assemble, modeX, hi, seedMark, firstMarks, firstWidth, initialFirst, raw, whole,
        hr, marked]

theorem second_agrees (ω : BellDraw b n) (y : Fin n → Decision n) (h : Fin n → Hash b) :
    marks (assemble (modeY ω) h y) = secondMarks ω (marked y) h := by
  funext i
  by_cases hi : i ∈ switches ω <;>
    simp [marks, assemble, modeY, secondWidth, initialSecond, hi, seedMark, secondMarks, marked]

theorem flags_agree (ω : BellDraw b n) (x y : Fin n → Decision n) (h : Fin n → Hash b) :
    (offers (assemble (modeX ω) ω.1.2.2.2 x) (BellDraw.kept x),
     offers (assemble (modeY ω) h y) (BellDraw.kept y)) = finalFlags ω x y := by
  rw [decision_flags]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [offers, assemble, seedPort, BellDraw.kept]

theorem held_agrees (ω : BellDraw b n) (x : Fin n → Decision n) :
    held (assemble (modeX ω) ω.1.2.2.2 x) = univ.filter (fun i => Sum.inr () ∈ mask ω i) := by
  ext i
  simp [held, assemble, modeX]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BellDrawLaw -/
section
/-! # Public flag identities for any finite Bell matching -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BellDraw

variable {b n : ℕ} {p : ℝ} (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)

/-- Only independence between the two families of choices enters this identity. -/
theorem independent_events (P : Assignment b n → Masks n → Prop) (Q : Masks n → Prop)
    [∀ t V, Decidable (P t V)] [DecidablePred Q] :
    (∑ ω : BellDraw b n, if P ω.1 ω.2.1 ∧ Q (switches ω) then mass up act sw ω else 0) =
      (∑ S, if Q S then sw.mass S else 0) *
        ∑ t : Assignment b n, ∑ V, if P t V then assignmentMass up t * act.mass V else 0 := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun V _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : P t V <;> by_cases k : Q S <;> simp [switches, mass, h, k]
  ring

private theorem first_sum (b : ℕ) :
    (∑ t : Assignment b n, ∑ V, assignmentMass up t * act.mass V) = 1 := by
  simp only [← mul_sum, act.one, mul_one, (assignment_law b up).2.1]

theorem probability (b : ℕ) :
    (∀ ω : BellDraw b n, 0 ≤ mass up act sw ω) ∧
    (∑ ω : BellDraw b n, mass up act sw ω) = 1 := by
  constructor
  · intro ω
    exact mul_nonneg ((assignment_law b up).1 ω.1) (mul_nonneg (act.nonneg _) (sw.nonneg _))
  · simpa only [and_true, if_true, sw.one, first_sum up act b, one_mul] using
      independent_events up act sw (b := b) (fun _ _ => True) (fun _ => True)

private theorem retained (b : ℕ) (i : Fin n) (l : Graph.Site) :
    (∑ t : Assignment b n, ∑ V,
      if l ∈ firstMask t i then assignmentMass up t * act.mass V else 0) = 4/5 := by
  rw [← mask_retention (b := b) up i l]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : l ∈ firstMask t i <;> simp [h, ← mul_sum, act.one]

private theorem off (j : Fin n) :
    (∑ S, if j ∉ S then sw.mass S else 0) = 1-p := by
  calc
    _ = (∑ S, sw.mass S) - ∑ S, if j ∈ S then sw.mass S else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun S _ => by by_cases h : j ∈ S <;> simp [h]
    _ = _ := by rw [sw.one, sw.marginal]

private theorem event_transfer {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    (q : Ω → ℝ) (f : Ω → X) (P : X → Prop) [DecidablePred P] :
    (∑ ω, if P (f ω) then q ω else 0) = ∑ x, if P x then law q f x else 0 := by
  have expand (x : X) : (if P x then law q f x else 0) =
      ∑ ω, if f ω = x then (if P x then q ω else 0) else 0 := by
    by_cases h : P x <;> simp [h, law]
  simp_rw [expand]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => by simp

/-- The flags may include additional choices such as deletion coins.
Only their projection to the original experiment matters here. -/
theorem before_flags {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (f : Ω → BellDraw b n)
    (project : law q f = mass up act sw) (σ : Equiv.Perm (Fin n)) :
    ∃ d : BeforeFlags q σ p,
      (∀ ω i, d.first ω i = initialFirst (.inr ()) (mask (f ω) i) (report (f ω) i)) ∧
      (∀ ω, d.S ω = switches (f ω)) ∧
      (∀ ω, d.base b ω = ∑ i, preliminaryPair (Graph.widths b) b (mask (f ω) i)
        (report (f ω) i) (decide (σ i ∈ switches (f ω)))) ∧
      d.full b = (2-4/5-rawRate p-rawRate p)*n*(Graph.total b : ℝ) +
        (1-p)*(rawRate p + rawRate p/2)*n*b := by
  have both (P : Assignment b n → Masks n → Prop) (Q : Masks n → Prop)
      [∀ t V, Decidable (P t V)] [DecidablePred Q] :
      (∑ ω, if P (f ω).1 (f ω).2.1 ∧ Q (switches (f ω)) then q ω else 0) =
        (∑ S, if Q S then sw.mass S else 0) *
          ∑ t, ∑ V, if P t V then assignmentMass up t * act.mass V else 0 := by
    refine (event_transfer q f (fun z => P z.1 z.2.1 ∧ Q (switches z))).trans ?_
    rw [project]
    exact independent_events up act sw P Q
  let d : BeforeFlags q σ p :=
    { I := Graph.Site
      d := Graph.widths b
      j := .inr ()
      V := fun ω => mask (f ω)
      r := fun ω => report (f ω)
      S := fun ω => switches (f ω)
      blank := by
        intro ω i keep
        by_contra h
        rw [eligible (f ω) i h] at keep
        exact notMem_empty _ keep
      one := by
        simpa only [and_true, if_true, sw.one, first_sum up act b, one_mul] using
          both (fun _ _ => True) (fun _ => True)
      retain := by
        intro i l
        simpa only [and_true, if_true, sw.one, one_mul, retained up act b, mask] using!
          both (fun t _ => l ∈ firstMask t i) (fun _ => True)
      report := by
        intro i a
        simpa only [and_true, if_true, sw.one, one_mul, report_rate up act i a, report] using!
          both (fun t V => (draw t V i).1 = some a) (fun _ => True)
      switched := by
        intro i
        simpa only [true_and, if_true, sw.marginal, first_sum up act b, mul_one] using
          both (fun _ _ => True) (fun S => σ i ∈ S)
      unpaired := by
        intro i
        simpa only [off sw, retained up act b, mask] using!
          both (fun t _ => Sum.inr () ∈ firstMask t i) (fun S => σ i ∉ S)
      joint := by
        intro i a
        simpa only [off sw, report_rate up act i a, report] using!
          both (fun t V => (draw t V i).1 = some a) (fun S => σ i ∉ S) }
  refine ⟨d, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  have total : (∑ j, Graph.widths b j) = Graph.total b := by
    simp [Fintype.sum_sum_type, Graph.widths, Graph.total]
    ring
  simp only [d, BeforeFlags.full, total]

end BellDraw

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.FlagDraw -/
section
/-! # The joint flag law from independent port decisions -/

namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ} {p : ℝ}

private theorem array_probability (a d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (ok : Feasible a d t P) :
    (∀ z, 0 ≤ decisionArray a d t P z) ∧ (∑ z, decisionArray a d t P z) = 1 := by
  have h (i) := decision_law a (t i) d (P i) (ok.pos i) (ok.budget i)
    (ok.nn i) (ok.mark i) ok.drop
  exact ⟨fun z => prod_nonneg fun i _ => (h i).1 (z i),
    product_mass (fun i => decisionMass a (t i) d (P i)) (fun i => (h i).2)⟩

/-- The extra decisions sum out independently of the preliminary mask. -/
theorem experiment_projection (b : ℕ)
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (t : Fin n → ℝ) (P R : Fin n → Fin n → ℝ)
    (left : Feasible (rawRate p) (p^3) t P) (right : Feasible p (p^3) t R) :
    (∀ z : Experiment b n, 0 ≤ experimentMass up act sw t P R z) ∧
    (∑ z : Experiment b n, experimentMass up act sw t P R z) = 1 ∧
    law (experimentMass up act sw t P R) (fun z : Experiment b n => z.1) = mass up act sw := by
  obtain ⟨nn, one⟩ := probability up act sw b
  obtain ⟨nnx, onex⟩ := array_probability _ _ _ _ left
  obtain ⟨nny, oney⟩ := array_probability _ _ _ _ right
  refine ⟨fun z => mul_nonneg (nn z.1) (mul_nonneg (nnx z.2.1) (nny z.2.2)), ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, experimentMass, ← mul_sum, oney, onex, mul_one, one]
  · funext ω
    unfold law
    rw [Fintype.sum_prod_type]
    refine (sum_eq_single ω ?_ ?_).trans ?_
    · intro δ _ h
      simp [h]
    · simp
    · simp only [if_true, Fintype.sum_prod_type, experimentMass, ← mul_sum, oney, onex, mul_one]

private noncomputable def matchMass (a d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → Noncomputability.Sampling.Nomination.Port n) (i : Fin n) (v : Mode) :=
  ∑ z, decisionMass a (t i) d (P i) z * (if decision v z = w i then (1:ℝ) else 0)

private theorem match_single (θ a u d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (ok : Feasible a d t P) (w : Fin n → Noncomputability.Sampling.Nomination.Port n) (i : Fin n) :
    (∑ v, modeMass θ a u v * matchMass a d t P w i v) =
      portMass θ (eligibleRate a (t i) d) u (P i) (w i) := by
  unfold matchMass
  rw [decision_mean θ a u (t i) d (P i) (ok.pos i) (fun z => if z = w i then 1 else 0)]
  simp

private theorem match_array (a d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (w : Fin n → Noncomputability.Sampling.Nomination.Port n) (v : Fin n → Mode) :
    (∑ x, if (fun i => decision (v i) (x i)) = w then decisionArray a d t P x else 0) =
      ∏ i, matchMass a d t P w i (v i) := by
  unfold matchMass
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : (fun i => decision (v i) (x i)) = w
  · rw [if_pos he]
    refine prod_congr rfl fun i _ => ?_
    rw [if_pos (congrFun he i), mul_one]
  · rw [if_neg he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    exact (prod_eq_zero (mem_univ i) (by rw [if_neg hi, mul_zero])).symm

/-- Push the primitive law through the pointwise port rule. The two
lists of nominations remain independent, including at equal positions. -/
theorem experiment_flags (b : ℕ)
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (t : Fin n → ℝ) (P R : Fin n → Fin n → ℝ)
    (left : Feasible (rawRate p) (p^3) t P) (right : Feasible p (p^3) t R)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    law (experimentMass up act sw t P R) (decided (b := b)) = fun w =>
      (∏ i, portMass (4/5) (eligibleRate (rawRate p) (t i) (p^3)) (rawRate p) (P i) (w.1 i)) *
        (∏ j, portMass 0 (eligibleRate p (t j) (p^3)) 0 (R j) (w.2 j)) := by
  funext w
  let f := matchMass (rawRate p) (p^3) t P w.1
  let g := matchMass p (p^3) t R w.2
  have avg := mode_product b up act sw hu ha hs f g
  simp only [f, g, match_single _ _ _ _ t P left, match_single _ _ _ _ t R right] at avg
  rw [← avg]
  unfold law
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [← match_array, ← match_array, sum_mul, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [decided, decision_flags, experimentMass]
  by_cases hx : (fun i => decision (modeX ω i) (x i)) = w.1 <;>
    by_cases hy : (fun i => decision (modeY ω i) (y i)) = w.2 <;>
      simp [hx, hy, Prod.ext_iff]

/-- One law supplies both projections required by the Bell estimate. -/
theorem experiment_public {b m k Δ : ℕ} {F : ℝ} (r : BellPlan m k Δ b p F)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (t : Fin r.n → ℝ) (P R : Fin r.n → Fin r.n → ℝ)
    (left : Feasible (rawRate p) (p^3) t P) (right : Feasible p (p^3) t R)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (first : ∀ i, r.T.p i = portMass (4/5) (eligibleRate (rawRate p) (t i) (p^3)) (rawRate p) (P i))
    (second : ∀ j, r.T.r j = portMass 0 (eligibleRate p (t j) (p^3)) 0 (R j))
    (product : r.P = r.T.productCoins r.V r.γ)
    (bias : ∀ j ∈ r.V, 0 ≤ r.γ j ∧ r.γ j ≤ 1) :
    let q := fun z : Experiment b r.n × Coins m k =>
      experimentMass up act sw t P R z.1 * coinMass r.V r.γ z.2
    (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
    law q (fun z => z.1.1) = mass up act sw ∧
    r.Public q (fun z => decided z.1) Prod.snd := by
  intro q
  obtain ⟨nn, one, proj⟩ := experiment_projection b up act sw t P R left right
  obtain ⟨nnc, onec, _⟩ := coin_product m r.V r.γ bias
  refine ⟨fun z => mul_nonneg (nn z.1) (nnc z.2), ?_, ?_, ?_⟩
  · simp only [q, Fintype.sum_prod_type, ← mul_sum, onec, mul_one, one]
  · rw [← proj]
    funext ω
    unfold law
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z.1 = ω <;> simp [q, h, ← mul_sum, onec]
  · apply r.public_of_coin_product product (experimentMass up act sw t P R)
      (decided (b := b))
    rw [experiment_flags b up act sw t P R left right hu ha hs]
    funext w
    simp only [Test.flagMass, first, second]

end Noncomputability.Sampling.Pivot.BellDraw
end

/- Noncomputability.WordExtensionModel -/
section
/-! # An augmented output specified by its reduced matrix -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open scoped Matrix

/-- An independent uniform register can be added to the state. Isometries
into a common space allow unused coordinates on either side. -/
def AddsUniform {Z X : Type} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    (ρ : QIT.State Z) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    (τ : QIT.State X) : Prop :=
  ∃ (V : Matrix (X ⊕ (Z × A)) X ℂ) (W : Matrix (X ⊕ (Z × A)) (Z × A) ℂ),
    Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      V * τ.matrix * Vᴴ = W * (ρ.prod (QIT.State.maximallyMixed A)).matrix * Wᴴ

/-- After adjoining independent words, trace out the unused outputs C.
Only the resulting matrix is prescribed. C may be entangled with it. -/
def WordExtension {m k b n : ℕ} {Y B Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]
    (ρ : QIT.State Z) (A C : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype C] [DecidableEq C] (g : Rows b n → Y) (live : Rows b n → Finset (Slot m k))
    (D : Rows b n → QIT.State B) : Prop :=
  ∃ τ : QIT.State (C × Strings m k b × Y × B), AddsUniform ρ A τ ∧
    τ.marginalB.matrix = ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ •
      ((freshWords (live x) b).prod ((QIT.Classical.basisState (g x)).prod (D x))).matrix

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.OutcomeProduct -/
section
/-! # A reported outcome and an arbitrary reference -/

noncomputable section
namespace Noncomputability.Sampling
open ReferencePurity Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768

variable {A B X Y Z : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]


private theorem tensor_ext (f h : QIT.MatrixMap (A × B) A)
    (agree : ∀ T S, f (T ⊗ₖ S) = h (T ⊗ₖ S)) (D) : f D = h D := by
  rw [QIT.MatrixMap.map_eq_sum_single f D, QIT.MatrixMap.map_eq_sum_single h D]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  refine sum_congr rfl ?_
  rintro ⟨k,l⟩ _
  rw [QIT.single_prod_eq_kronecker_single]
  exact congrArg (fun x => D (i,j) (k,l) • x) (agree _ _)

private def contributions (E : QIT.CMatrix A) (P : X → QIT.CMatrix B) (g : X → Z) (z : Z) :
    QIT.MatrixMap (A × B) A where
  toFun T := ∑ x, if g x = z then
    QIT.partialTraceB ((E ⊗ₖ P x) * T * (E ⊗ₖ P x)ᴴ) else 0
  map_add' := by
    intro S T
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split
    · rw [Matrix.mul_add, Matrix.add_mul, ← QIT.MatrixMap.partialTraceB_apply, map_add]
      rfl
    · simp
  map_smul' := by
    intro c T
    rw [smul_sum]
    refine sum_congr rfl fun x _ => ?_
    split
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← QIT.MatrixMap.partialTraceB_apply, map_smul]
      rfl
    · simp

omit [Fintype Z] in
private theorem contributions_tensor (E : QIT.CMatrix A) (P : X → QIT.CMatrix B)
    (g : X → Z) (z : Z) (T : QIT.CMatrix A) (S : QIT.CMatrix B) :
    contributions E P g z (T ⊗ₖ S) =
      (∑ x, if g x = z then (P x * S * (P x)ᴴ).trace else 0) • (E * T * Eᴴ) := by
  rw [sum_smul]
  change (∑ x, if g x = z then
    QIT.partialTraceB ((E ⊗ₖ P x) * (T ⊗ₖ S) * (E ⊗ₖ P x)ᴴ) else 0) = _
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
    exact QIT.partialTraceB_kronecker _ _
  · simp

theorem joint_outcome (M : Y → QIT.CMatrix A) (P : X → QIT.CMatrix B) (g : X → Z)
    (Φ : QIT.Channel A (Y × A)) (Ψ : QIT.Channel B Z)
    (store : StoresOutcome M Φ) (report : ReportsLabel P g Ψ) (ρ : QIT.State (A × B))
    (i j : Z × Y) :
    block (jointOutcome Φ Ψ ρ).matrix i j =
      if i = j then ∑ x, if g x = i.1 then QIT.partialTraceB
        ((M i.2 ⊗ₖ P x) * ρ.matrix * (M i.2 ⊗ₖ P x)ᴴ) else 0 else 0 := by
  let L : QIT.MatrixMap (A × B) A :=
    { toFun := fun T a b => (Φ.prod Ψ).map T ((i.2,a),i.1) ((j.2,b),j.1)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  let R := if i = j then contributions (M i.2) P g i.1 else (0 : QIT.MatrixMap (A × B) A)
  have agree (T S) : L (T ⊗ₖ S) = R (T ⊗ₖ S) := by
    ext a b : 1
    change (Φ.prod Ψ).map (T ⊗ₖ S) ((i.2,a),i.1) ((j.2,b),j.1) = _
    erw [QIT.Channel.prod_map_kronecker Φ Ψ T S]
    change block (Φ.map T) i.2 j.2 a b * Ψ.map S i.1 j.1 = _
    rw [store, report]
    unfold R
    by_cases h : i = j
    · subst j
      simp only [if_true, contributions_tensor, Matrix.smul_apply, smul_eq_mul]
      rw [mul_comm]
    · rw [if_neg h]
      by_cases e : i.1 = j.1
      · have ne : i.2 ≠ j.2 := fun w => h (Prod.ext e w)
        simp [ne]
      · simp [e]
  change L ρ.matrix = _
  rw [tensor_ext L R agree]
  unfold R
  split <;> rfl

theorem single_outcome (P : X → QIT.CMatrix B) (g : X → Z) (Ψ : QIT.Channel B Z)
    (report : ReportsLabel P g Ψ) (ρ : QIT.State (A × B)) (i j : Z) :
    block (singleOutcome Ψ ρ).matrix i j =
      if i = j then ∑ x, if g x = i then QIT.partialTraceB
        (((1 : QIT.CMatrix A) ⊗ₖ P x) * ρ.matrix * ((1 : QIT.CMatrix A) ⊗ₖ P x)ᴴ)
      else 0 else 0 := by
  let Φ := QIT.Channel.idChannel A
  let L : QIT.MatrixMap (A × B) A :=
    { toFun := fun T a b => (Φ.prod Ψ).map T (a,i) (b,j)
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  let R := if i = j then contributions (1 : QIT.CMatrix A) P g i
    else (0 : QIT.MatrixMap (A × B) A)
  have agree (T S) : L (T ⊗ₖ S) = R (T ⊗ₖ S) := by
    ext a b : 1
    change (Φ.prod Ψ).map (T ⊗ₖ S) (a,i) (b,j) = _
    erw [QIT.Channel.prod_map_kronecker Φ Ψ T S]
    change Φ.map T a b * Ψ.map S i j = _
    rw [report]
    unfold R
    have idT : Φ.map T = T := by simp [Φ, QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]
    by_cases h : i = j
    · simp [h, contributions_tensor, idT, mul_comm]
    · simp [h]
  change L ρ.matrix = _
  rw [tensor_ext L R agree]
  unfold R
  split <;> rfl

end Noncomputability.Sampling
end
end

/- Noncomputability.InvisibleCount -/
section
/-! # Dimension of the shifts invisible to both copies -/

namespace Noncomputability.Sampling.Pivot
open Sharing Switching Nomination
open scoped Classical

private theorem invisible_dim {b : ℕ} {a c : Option Bool} {h l : Hash b}
    (U : Submodule (ZMod 2) (Word b))
    (mem : ∀ x, (readWord a h x = 0 ∧ readWord c l x = 0) ↔ x ∈ U) :
    QIT.log2 (Fintype.card (Invisible a c h l)) = Module.finrank (ZMod 2) U := by
  let e : Invisible a c h l ≃ U := Equiv.subtypeEquivRight mem
  rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- A full read fixes the shift. With no second read, a hash leaves its
kernel free and an absent first read leaves the whole word free. -/
theorem invisible_count {b : ℕ} (even : 2 ∣ b) (a c : Option Bool) (binary : c ≠ some false)
    (h l : Hash b) :
    QIT.log2 (Fintype.card (Invisible a c h l)) = (b:ℝ)*(1 - fraction c)*(1 - fraction a) := by
  rcases c with _|(_|_)
  · rcases a with _|(_|_)
    · rw [invisible_dim ⊤ (by intro x; simp [readWord])]
      simp [Word, fraction]
    · rw [invisible_dim h.val.ker (by intro x; simp [readWord, Hash.map])]
      have rank := h.val.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr h.property] at rank
      have dim : b/2 + Module.finrank (ZMod 2) h.val.ker = b := by
        simpa [Word] using rank
      have half : 2 * Module.finrank (ZMod 2) h.val.ker = b := by omega
      have half' : 2 * (Module.finrank (ZMod 2) h.val.ker : ℝ) = b := by exact_mod_cast half
      simp only [fraction]
      linarith
    · rw [invisible_dim ⊥ (by intro x; simp [readWord])]
      simp [fraction]
  · exact (binary rfl).elim
  · rw [invisible_dim ⊥ (by
      intro x
      simp [readWord, and_comm]
      rintro rfl
      simp)]
    simp [fraction]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ShiftEntropy -/
section
/-! # Entropy of a homomorphic observation of a uniform group element -/

namespace Noncomputability.Control
open Finset

private theorem image_bits {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : X → ℝ) (f : X → Y) :
    bits (law q f) = -(∑ x, q x * QIT.log2 (law q f (f x))) := by
  have term (p : ℝ) : QIT.xlog2 p = p * QIT.log2 p := by
    by_cases h : p = 0 <;> simp [QIT.xlog2,h]
  have push (h : Y → ℝ) : ∑ y, law q f y * h y = ∑ x, q x * h (f x) := by
    simp only [law, sum_mul]
    rw [sum_comm]
    simp
  simp only [bits, term]
  rw [push (fun y => QIT.log2 (law q f y))]

/-- All nonempty fibers of the observation are translates of its kernel. -/
theorem uniform_hom_bits {X Y : Type} [Fintype X] [AddCommGroup X]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y] (f : X →+ Y) :
    let q := fun _ : X => (Fintype.card X : ℝ)⁻¹
    bits (law q f) = QIT.log2 (Fintype.card X) -
      QIT.log2 (Fintype.card {x : X // f x = 0}) := by
  intro q
  let K := {x : X // f x = 0}
  letI : Nonempty K := ⟨⟨0,map_zero f⟩⟩
  have one : ∑ x, q x = 1 := by
    rw [show q = fun _ : X => (Fintype.card X : ℝ)⁻¹ from rfl,
      sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have each (x : X) : law q f (f x) = (Fintype.card K : ℝ) / Fintype.card X := by
    let e : {z : X // f z = f x} ≃ K :=
      { toFun z := ⟨z.val - x, by rw [map_sub, z.property, sub_self]⟩
        invFun z := ⟨z.val + x, by rw [map_add, z.property, zero_add]⟩
        left_inv z := Subtype.ext (sub_add_cancel _ _)
        right_inv z := Subtype.ext (add_sub_cancel_right _ _) }
    dsimp only [law, q]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      Fintype.card_congr e, div_eq_mul_inv]
  rw [image_bits]
  simp_rw [each]
  rw [← sum_mul, one, one_mul]
  change -QIT.log2 ((Fintype.card K : ℝ) / Fintype.card X) =
    QIT.log2 (Fintype.card X) - QIT.log2 (Fintype.card K)
  unfold QIT.log2
  rw [Real.log_div (by positivity) (by positivity), sub_div, neg_sub]

/-- Distinct shifts of the fine observation that are invisible to the coarse
observation yield a corresponding lower bound on the entropy difference. -/
theorem shift_entropy {X Y Z I : Type} [Fintype X] [AddCommGroup X]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype I] [Nonempty I]
    (f : X →+ Y) (g : X →+ Z) (refine : ∀ x, f x = 0 → g x = 0)
    (t : I → X) (hidden : ∀ i, g (t i) = 0)
    (separate : Function.Injective (fun i => f (t i))) :
    let q := fun _ : X => (Fintype.card X : ℝ)⁻¹
    QIT.log2 (Fintype.card I) ≤ bits (law q f) - bits (law q g) := by
  let K := {x : X // f x = 0}
  let L := {x : X // g x = 0}
  letI : Nonempty K := ⟨⟨0,map_zero f⟩⟩
  let shift : I × K → L := fun a =>
    ⟨t a.1 + a.2.val, by rw [map_add, hidden, refine _ a.2.property, zero_add]⟩
  have inj : Function.Injective shift := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : t i + x.val = t j + y.val := congrArg Subtype.val eq
    have view := congrArg f same
    rw [map_add, map_add, x.property, y.property, add_zero, add_zero] at view
    have ij : i = j := separate view
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel same))
  have card := Fintype.card_le_of_injective shift inj
  rw [Fintype.card_prod] at card
  have bound : QIT.log2 ((Fintype.card I : ℝ) * Fintype.card K) ≤
      QIT.log2 (Fintype.card L) := by
    unfold QIT.log2
    apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
    exact Real.log_le_log (by positivity) (by exact_mod_cast card)
  rw [QIT.log2_mul (by positivity) (by positivity)] at bound
  dsimp only
  rw [uniform_hom_bits f, uniform_hom_bits g]
  change QIT.log2 (Fintype.card I) ≤
    (QIT.log2 (Fintype.card X) - QIT.log2 (Fintype.card K)) -
    (QIT.log2 (Fintype.card X) - QIT.log2 (Fintype.card L))
  linarith only [bound]

/-- If the shifts exhaust the fine observations on the kernel of the
coarse observation, they account for the entire entropy difference. -/
theorem shift_entropy_eq {X Y Z I : Type} [Fintype X] [AddCommGroup X]
    [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype I] [Nonempty I]
    (f : X →+ Y) (g : X →+ Z) (refine : ∀ x, f x = 0 → g x = 0)
    (t : I → X) (hidden : ∀ i, g (t i) = 0)
    (separate : Function.Injective (fun i => f (t i)))
    (cover : ∀ x, g x = 0 → ∃ i, f x = f (t i)) :
    let q := fun _ : X => (Fintype.card X : ℝ)⁻¹
    QIT.log2 (Fintype.card I) = bits (law q f) - bits (law q g) := by
  dsimp only
  refine le_antisymm (shift_entropy f g refine t hidden separate) ?_
  let K := {x : X // f x = 0}
  let L := {x : X // g x = 0}
  letI : Nonempty K := ⟨⟨0,map_zero f⟩⟩
  letI : Nonempty L := ⟨⟨0,map_zero g⟩⟩
  let shift : I × K → L := fun a =>
    ⟨t a.1 + a.2.val, by rw [map_add, hidden, refine _ a.2.property, zero_add]⟩
  have surj : Function.Surjective shift := by
    intro x
    obtain ⟨i,hi⟩ := cover x.val x.property
    refine ⟨(i,⟨x.val - t i, by rw [map_sub, hi, sub_self]⟩), Subtype.ext ?_⟩
    change t i + (x.val - t i) = x.val
    rw [add_comm, sub_add_cancel]
  have card := Fintype.card_le_of_surjective shift surj
  rw [Fintype.card_prod] at card
  have bound : QIT.log2 (Fintype.card L) ≤
      QIT.log2 ((Fintype.card I : ℝ) * Fintype.card K) := by
    unfold QIT.log2
    apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
    exact Real.log_le_log (by positivity) (by exact_mod_cast card)
  rw [QIT.log2_mul (by positivity) (by positivity)] at bound
  rw [uniform_hom_bits f, uniform_hom_bits g]
  change (QIT.log2 (Fintype.card X) - QIT.log2 (Fintype.card K)) -
    (QIT.log2 (Fintype.card X) - QIT.log2 (Fintype.card L)) ≤ QIT.log2 (Fintype.card I)
  linarith only [bound]

end Noncomputability.Control
end

/- Noncomputability.ActivatedWords -/
section
/-! # Entropy of the classical words at an activated Bell pair -/

namespace Noncomputability.Sampling.Pivot
open Control Sharing Switching Nomination Graph Finset
open scoped Classical

variable {b : ℕ}

private theorem word_dimension (b : ℕ) : QIT.log2 (Fintype.card (Word b)) = (b:ℝ) := by
  have card : (Fintype.card (Word b) : ℝ) = (2:ℝ)^b := by simp [Word, ZMod.card]
  rw [card, QIT.log2, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- The two reports are a homomorphic observation whose kernel is the
set of shifts invisible at both ports. -/
theorem joint_word_bits (even : 2 ∣ b) (a c : Option Bool) (binary : c ≠ some false)
    (h l : Hash b) :
    bits (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹)
      (fun x => (readWord a h x, readWord c l x))) =
      b * Repair.jointWidth (fraction a) (fraction c) := by
  let F := (readWord a h).prod (readWord c l)
  let e : {x // F x = 0} ≃ Invisible a c h l :=
    Equiv.subtypeEquivRight fun x => by
      change (readWord a h x, readWord c l x) = (0,0) ↔ _
      exact ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩
  refine (uniform_hom_bits F).trans ?_
  rw [word_dimension, Fintype.card_congr e, invisible_count even a c binary h l,
    Repair.jointWidth]
  ring

/-- A raw report is uniform on all b bits. A surjective half-width
hash gives a uniform word on the shorter alphabet. -/
theorem read_word_bits (even : 2 ∣ b) (r : Bool) (h : Hash b) :
    bits (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) (readWord (some r) h)) =
      ((if r then b else b/2 : ℕ) : ℝ) := by
  let e : {x // readWord (some r) h x = 0} ≃ Invisible (some r) none h h :=
    Equiv.subtypeEquivRight fun x => by simp [readWord]
  rw [uniform_hom_bits, word_dimension, Fintype.card_congr e,
    invisible_count even _ _ (by simp) h h]
  have half : ((b/2 : ℕ) : ℝ) = (b:ℝ)/2 := by
    have eq : b/2 * 2 = b := Nat.div_mul_cancel even
    exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (by exact_mod_cast eq)
  cases r <;> simp [fraction, half]
  ring

/-- Once the second port reveals the word, no deterministic report on
the first port can increase its entropy. -/
theorem paired_word_bits {Y : Type} [Fintype Y] [DecidableEq Y] (g : Word b → Y) :
    bits (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) (fun x => (g x,x))) =
      (b:ℝ) := by
  let q := fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹
  have pos (x) : 0 ≤ q x := by unfold q; positivity
  have one : ∑ x, q x = 1 := by
    simp only [q,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity :
      (Fintype.card (Word b) : ℝ) ≠ 0)]
  have word : bits (law q id) = (b:ℝ) := by
    have observed : law q id = q := by
      funext x
      rw [law, sum_eq_single_of_mem x (mem_univ _)]
      · exact if_pos rfl
      · exact fun y _ hy => if_neg hy
    have term (x) : QIT.xlog2 (q x) = q x * (-QIT.log2 (Fintype.card (Word b))) := by
      rw [QIT.xlog2, if_neg (by unfold q; positivity)]
      simp only [q, QIT.log2, Real.log_inv, neg_div]
    rw [observed,bits]
    simp only [term, ← sum_mul, one, one_mul, neg_neg, word_dimension]
  rw [← word]
  exact le_antisymm
    (determined_bits q pos one _ _ fun x y h => congrArg (fun z => (g z,z)) h)
    (determined_bits q pos one _ _ fun _ _ h => congrArg Prod.snd h)

private theorem total_width (b : ℕ) : (∑ j, widths b j) = total b := by
  simp [Fintype.sum_sum_type,widths,total]
  ring

/-- An ordinary partner contributes its full log dimension after depolarization. -/
theorem activated_ordinary (even : 2 ∣ b) (r : Bool) (h : Hash b) :
    bits (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) (readWord (some r) h)) +
      total b = preliminaryPair (widths b) b ∅ (some r) false := by
  rw [read_word_bits even, preliminaryPair.eq_def]
  cases r <;> simp only [total_width, Mask.width, sum_empty, Nat.cast_zero,
    Bool.false_eq_true, if_false, if_true, Option.isSome_some] <;> ring

/-- A switched partner reveals the whole word and keeps a residual
sector of log dimension total b minus b. -/
theorem activated_switched (r : Bool) (h : Hash b) :
    bits (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹)
      (fun x => (readWord (some r) h x,x))) + ((total b : ℝ) - b) =
      preliminaryPair (widths b) b ∅ (some r) true := by
  rw [paired_word_bits, preliminaryPair.eq_def]
  simp only [total_width, Mask.width, sum_empty, Nat.cast_zero, if_true, Option.isSome_some]
  ring

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ActivatedOrdinary -/
section
/-! # Activating the first port of a masked Bell pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli Finset ReferencePurity Control
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768

/-- Summing a local instrument over its outcomes preserves the other
marginal. This holds on every input matrix, without normalization. -/
theorem instrument_partial_trace {A B I : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype I] (X : Matrix (A × B) (A × B) ℂ)
    (Q : I → Matrix B B ℂ) (complete : ∑ i, (Q i)ᴴ * Q i = 1) :
    let P := fun i => (1 : Matrix A A ℂ) ⊗ₖ Q i
    (∑ i, QIT.partialTraceB (P i * X * (P i)ᴴ)) = QIT.partialTraceB X := by
  intro P
  ext x y : 1
  have one (i) : QIT.partialTraceB (P i * X * (P i)ᴴ) x y =
      ((Q i)ᴴ * Q i * block X x y).trace := by
    change (block (P i * X * (P i)ᴴ) x y).trace = _
    dsimp only [P]
    rw [block_local,Matrix.trace_mul_cycle]
  rw [Matrix.sum_apply]
  simp only [one,← Matrix.trace_sum,← Matrix.sum_mul,complete,Matrix.one_mul]
  rfl

private theorem report_state {A I Z : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [Fintype Z] [DecidableEq Z] (Y : I → Matrix A A ℂ)
    (pos : ∀ y, (Y y).PosSemidef) (q : I → ℝ) (tr : ∀ y, (Y y).trace = (q y : ℂ))
    (τ : QIT.State A) (sum : ∑ y, Y y = τ.matrix) (g : I → Z) :
    ∃ σ : QIT.State (Z × A),
      (∀ i j, block σ.matrix i j = if i = j then ∑ y, if g y = i then Y y else 0 else 0) ∧
      σ.marginalA.matrix = Matrix.diagonal (fun i => (law q g i : ℂ)) ∧
      σ.marginalB = τ ∧ σ.vonNeumann ≤ bits (law q g) + QIT.log2 (Fintype.card A) := by
  let M := ∑ y, (QIT.Classical.basisState (g y)).matrix ⊗ₖ Y y
  have hM : M.PosSemidef :=
    Matrix.posSemidef_sum univ fun y _ => (QIT.Classical.basisState (g y)).pos.kronecker (pos y)
  have mass : M.trace = 1 := by
    simp only [M,Matrix.trace_sum,Matrix.trace_kronecker,QIT.State.trace_eq_one,one_mul]
    rw [← Matrix.trace_sum,sum,τ.trace_eq_one]
  let σ : QIT.State (Z × A) := ⟨M,hM,mass⟩
  have blocks (i j) : block σ.matrix i j =
      if i = j then ∑ y, if g y = i then Y y else 0 else 0 := by
    ext a b : 1
    change M (i,a) (j,b) = _
    by_cases h : i = j
    · subst j
      simp only [M,Matrix.sum_apply,Matrix.kroneckerMap_apply,QIT.Classical.basisState_matrix,
        Matrix.single_apply,and_self,if_true]
      refine sum_congr rfl fun y _ => ?_
      by_cases hi : g y = i <;> simp [hi]
    · rw [if_neg h,Matrix.zero_apply]
      unfold M
      rw [Matrix.sum_apply]
      refine sum_eq_zero fun y _ => ?_
      have ne : ¬ (g y = i ∧ g y = j) := fun eq => h (eq.1.symm.trans eq.2)
      rw [Matrix.kroneckerMap_apply,QIT.Classical.basisState_matrix,Matrix.single_apply,
        if_neg ne,zero_mul]
  have first : σ.marginalA.matrix = Matrix.diagonal (fun i => (law q g i : ℂ)) := by
    ext i j : 1
    change (block σ.matrix i j).trace = _
    rw [blocks,Matrix.diagonal_apply]
    split
    · rw [Matrix.trace_sum,law,Complex.ofReal_sum]
      refine sum_congr rfl fun y _ => ?_
      by_cases hi : g y = i <;> simp [hi,tr]
    · exact Matrix.trace_zero _ _
  have second : σ.marginalB = τ := by
    apply QIT.State.ext
    have iden : σ.marginalB.matrix = ∑ i, block σ.matrix i i := by
      ext a b : 1
      rw [Matrix.sum_apply]
      rfl
    rw [iden]
    simp only [blocks,if_true]
    rw [sum_comm]
    simpa using sum
  refine ⟨σ,blocks,first,second,?_⟩
  have sub := σ.mutualInformation_nonneg
  unfold QIT.mutualInformation at sub
  have e : σ.marginalA.vonNeumann = bits (law q g) :=
    QIT.State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ _ first
  rw [e,second] at sub
  exact (sub_nonneg.mp sub).trans (add_le_add le_rfl (QIT.State.vonNeumann_le_log_card τ))

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
    (H K : AddSubgroup (Mask.Dual (widths b)))

include actU actV

/-- The first port is the right tensor factor in the masked Bell state.
Its projection probabilities agree with those on the opposite port. -/
theorem activated_projector_trace (y : Word b) :
    let ρ := Mask.maskedBell (widths b) U V' H K
    let P := (1 : Register (total b) 1) ⊗ₖ payloadProjector L w y
    (P * ρ.matrix * Pᴴ).trace = (Fintype.card (Word b) : ℂ)⁻¹ := by
  dsimp only
  rw [← bell_branch_trace L w U V' actU actV H K y,
    Mask.masked_bell (widths b) (physical L w) U V' actU actV]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.trace_sum]
  refine congrArg (fun c : ℂ => ((Fintype.card (Rows (total b) 1) : ℂ)^2)⁻¹ • c) ?_
  refine sum_congr rfl fun x _ => ?_
  have unit : (V' (flipCharacter y)).valᴴ * (V' (flipCharacter y)).val = 1 :=
    (V' (flipCharacter y)).property.1
  simp only [bellBranch, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_kronecker]
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (V' (flipCharacter y)).val, Matrix.mul_assoc (V' (flipCharacter y)).val,
    Matrix.trace_mul_cycle (V' (flipCharacter y)).val, unit, Matrix.one_mul, mul_comm]

/-- The ordinary second output remains maximally mixed after averaging
over the measured first symbol. -/
theorem activated_partner :
    let ρ := Mask.maskedBell (widths b) U V' H K
    let P := fun y => (1 : Register (total b) 1) ⊗ₖ payloadProjector L w y
    (∑ y, QIT.partialTraceB (P y * ρ.matrix * (P y)ᴴ)) =
      (QIT.State.maximallyMixed (Rows (total b) 1)).matrix := by
  have complete : ∑ y, (payloadProjector L w y)ᴴ * payloadProjector L w y = 1 := by
    simp only [payload_projector_adjoint,payload_projector_mul,if_true,payload_projector_sum]
  refine (instrument_partial_trace _ (payloadProjector L w) complete).trans ?_
  rw [Mask.masked_bell (widths b) (physical L w) U V' actU actV,QIT.partialTraceB_smul]
  let s := Mask.common (widths b) H K
  let A := fun x => W (physical L w x)
  have reduce : QIT.partialTraceB (∑ x ∈ s, A x ⊗ₖ A x) =
      ∑ x ∈ s, (A x).trace • A x := by
    have tr (x) : QIT.partialTraceB (A x ⊗ₖ A x) = (A x).trace • A x :=
      QIT.partialTraceB_kronecker _ _
    simp_rw [← tr]
    ext i j : 1
    simp only [QIT.partialTraceB,Matrix.sum_apply]
    rw [sum_comm]
  have zero : 0 ∈ s := mem_filter.mpr ⟨mem_univ _,fun φ _ => map_zero φ,fun φ _ => map_zero φ⟩
  have nz : (Fintype.card (Rows (total b) 1) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [reduce,sum_eq_single_of_mem 0 zero]
  · dsimp only [A]
    rw [map_zero,W_zero,Matrix.trace_one,smul_smul,pow_two,mul_inv,mul_assoc,
      inv_mul_cancel₀ nz,mul_one,QIT.State.maximallyMixed_matrix,Complex.ofReal_inv,
      Complex.ofReal_natCast]
  · intro x _ hx
    have ne : physical L w x ≠ 0 :=
      fun eq => hx ((physical L w).injective (eq.trans (map_zero _).symm))
    dsimp only [A]
    rw [W_trace_zero _ ne,zero_smul]

/-- Report any deterministic function of the measured symbol, including
a non-injective hash, and retain the full second register. -/
theorem activated_ordinary {Z : Type} [Fintype Z] [DecidableEq Z] (g : Word b → Z) :
    let ρ := Mask.maskedBell (widths b) U V' H K
    let P := fun y => (1 : Register (total b) 1) ⊗ₖ payloadProjector L w y
    let p := law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) g
    ∃ σ : QIT.State (Z × Rows (total b) 1),
      (∀ i j, block σ.matrix i j = if i = j then
        ∑ y, if g y = i then QIT.partialTraceB (P y * ρ.matrix * (P y)ᴴ) else 0 else 0) ∧
      σ.marginalA.matrix = Matrix.diagonal (fun i => (p i : ℂ)) ∧
      σ.marginalB = QIT.State.maximallyMixed (Rows (total b) 1) ∧
      σ.vonNeumann ≤ bits p + total b := by
  intro ρ P p
  let Y := fun y => QIT.partialTraceB (P y * ρ.matrix * (P y)ᴴ)
  have pos (y) : (Y y).PosSemidef :=
    QIT.partialTraceB_posSemidef (ρ.pos.mul_mul_conjTranspose_same _)
  have tr (y) : (Y y).trace = (((Fintype.card (Word b) : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv,Complex.ofReal_natCast]
    exact (QIT.partialTraceB_trace _).trans (activated_projector_trace L w U V' actU actV H K y)
  obtain ⟨σ,out,first,second,upper⟩ := report_state Y pos
    (fun _ => (Fintype.card (Word b) : ℝ)⁻¹) tr _
    (activated_partner L w U V' actU actV H K) g
  refine ⟨σ,out,first,second,upper.trans_eq ?_⟩
  have size : Fintype.card (Rows (total b) 1) = 2^(total b) := by
    simp [Rows,Word,ZMod.card]
  rw [size,Nat.cast_pow,Nat.cast_ofNat,QIT.log2,Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

end Noncomputability.Graph
end

/- Noncomputability.ActivatedTrace -/
section
/-! # The corrected output after discarding the first port of a Bell pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

private theorem partial_sum {I A B : Type} [Fintype B] (s : Finset I)
    (X : I → Matrix (A × B) (A × B) ℂ) :
    QIT.partialTraceB (∑ i ∈ s, X i) = ∑ i ∈ s, QIT.partialTraceB (X i) := by
  ext a c : 1
  simp only [QIT.partialTraceB, Matrix.sum_apply]
  rw [sum_comm]

/-- The physical first port is the second tensor factor. After tracing
it out, the corrected subnormalized state is the same for every outcome. -/
theorem activated_trace (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
    (H K : AddSubgroup (Mask.Dual (widths b))) (y : Word b) :
    let ρ := Mask.maskedBell (widths b) U V' H K
    let M := bellBranch L w V' y
    QIT.partialTraceB (M * ρ.matrix * Mᴴ) =
      (Fintype.card (Rows (total b) 1) : ℂ)⁻¹ • payloadProjector L w 0 := by
  dsimp only
  rw [Mask.masked_bell (widths b) (physical L w) U V' actU actV,
    Matrix.mul_smul, Matrix.smul_mul, QIT.partialTraceB_smul,
    Matrix.mul_sum, Matrix.sum_mul, partial_sum]
  have zero : 0 ∈ Mask.common (widths b) H K :=
    mem_filter.mpr ⟨mem_univ _,fun φ _ => map_zero φ,fun φ _ => map_zero φ⟩
  have trace (A B : Register (total b) 1) :
      QIT.partialTraceB (A ⊗ₖ B) = B.trace • A := QIT.partialTraceB_kronecker _ _
  simp only [bellBranch, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, trace]
  rw [sum_eq_single_of_mem 0 zero]
  · have nz : (Fintype.card (Rows (total b) 1) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [map_zero, W_zero, Matrix.mul_one, Matrix.trace_one, Matrix.conjTranspose_mul,
      payload_projector_adjoint, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (payloadProjector L w y) (payloadProjector L w y),
      payload_projector_mul, if_pos rfl, payload_flip L w V' actV, word_add_self,
      smul_smul, pow_two, mul_inv, mul_assoc, inv_mul_cancel₀ nz, mul_one]
  · intro x _ hx
    have ne : physical L w x ≠ 0 :=
      fun eq => hx ((physical L w).injective (eq.trans (map_zero _).symm))
    rw [W_trace_zero _ ne, zero_smul]

private theorem sector_trace (y : Word b) :
    (payloadProjector L w y).trace =
      (Fintype.card (Word b) : ℂ)⁻¹ * Fintype.card (Rows (total b) 1) := by
  unfold payloadProjector
  rw [Matrix.trace_smul,Matrix.trace_sum,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [show payload ((0 : Word b),0) = 0 by simp [payload],map_zero,W_zero]
    simp [dot]
  · intro v _ hv
    have ne : physical L w (payload (v,0)) ≠ 0 := by
      intro eq
      have old := (physical L w).injective (eq.trans (map_zero _).symm)
      have label : payload (v,0) (.inr ()) = (v,0) := (join b).symm_apply_apply _
      rw [old] at label
      exact hv (congrArg Prod.fst label.symm)
    rw [Matrix.trace_smul,W_trace_zero _ ne,smul_zero]

/-- The positive trace-one state in the zero sector has the entropy
of the full port less the width of the recorded symbol. -/
theorem activated_residual :
    ∃ η : QIT.State (Rows (total b) 1),
      η.matrix = (Fintype.card (Word b) : ℂ) •
        ((Fintype.card (Rows (total b) 1) : ℂ)⁻¹ • payloadProjector L w 0) ∧
      η.vonNeumann = (total b : ℝ) - b := by
  let P := payloadProjector L w 0
  let r := (Fintype.card (Word b) : ℝ) / (Fintype.card (Rows (total b) 1) : ℝ)
  have hr : 0 ≤ (r : ℂ) := Complex.zero_le_real.mpr (by unfold r; positivity)
  have idem : P * P = P := by rw [payload_projector_mul, if_pos rfl]
  have pos : P.PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rw [show Pᴴ = P from payload_projector_adjoint L w 0, idem] at h
    exact h
  have tr : ((r : ℂ) • P).trace = 1 := by
    have u : (Fintype.card (Word b) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have v : (Fintype.card (Rows (total b) 1) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    unfold P r
    rw [Matrix.trace_smul, sector_trace, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp
  let η : QIT.State (Rows (total b) 1) := ⟨(r : ℂ) • P, pos.smul hr, tr⟩
  refine ⟨η,?_,?_⟩
  · change (r : ℂ) • P = _
    unfold r
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_eq_mul_inv,smul_smul]
  · have flat : η.matrix * η.matrix = (r : ℂ) • η.matrix := by
      change ((r : ℂ) • P) * ((r : ℂ) • P) = (r : ℂ) • ((r : ℂ) • P)
      rw [Matrix.smul_mul, Matrix.mul_smul, idem]
    rw [Sampling.flat_spectrum η r flat]
    have words : Fintype.card (Word b) = 2^b := by simp [Word,ZMod.card]
    have rows : Fintype.card (Rows (total b) 1) = 2^(total b) := by
      simp [Rows,Word,ZMod.card]
    unfold r
    rw [words,rows,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,QIT.log2,
      Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    field_simp [(Real.log_pos one_lt_two).ne']
    ring

end Noncomputability.Graph
end

/- Noncomputability.ActivatedOutputs -/
section
/-! # Outputs of the two local channels at an activated Bell pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')

/-- The switched instrument is fixed before the other port chooses its report. -/
theorem pair_instruments :
    ∃ Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1),
      StoresOutcome (sectorOperator L w V') Φ ∧
      ∀ (r : Bool) (h : Hash b),
        ∃ Ψ : QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)),
          ReportsLabel (payloadProjector L w) (Pivot.readWord (some r) h) Ψ := by
  obtain ⟨Φ, store⟩ := record_exists _ (sector_complete L w V')
  refine ⟨Φ, store, fun r h => ?_⟩
  exact report_exists _ (payload_complete L w) _

include actU actV

theorem ordinary_output (H K : AddSubgroup (Mask.Dual (widths b)))
    {Z : Type} [Fintype Z] [DecidableEq Z] (g : Word b → Z)
    (Ψ : QIT.Channel (Rows (total b) 1) Z)
    (report : ReportsLabel (payloadProjector L w) g Ψ) :
    let σ := singleOutcome Ψ (Mask.maskedBell (widths b) U V' H K)
    let p := law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) g
    σ.marginalA.matrix = Matrix.diagonal (fun i => (p i : ℂ)) ∧
    σ.marginalB = QIT.State.maximallyMixed (Rows (total b) 1) ∧
    σ.vonNeumann ≤ bits p + total b := by
  intro σ p
  let ρ := Mask.maskedBell (widths b) U V' H K
  obtain ⟨τ, blocks, hA, hB, ent⟩ := activated_ordinary L w U V' actU actV H K g
  have eq : σ = τ := by
    apply QIT.State.ext
    ext ⟨i,a⟩ ⟨j,c⟩ : 1
    change block (singleOutcome Ψ ρ).matrix i j a c = block τ.matrix i j a c
    rw [single_outcome _ _ _ report, blocks]
  rw [eq]
  exact ⟨hA, hB, ent⟩

/-- The common payload forces the two symbols to agree before the report is
coarsened. After correction every joint label has the same residual state. -/
theorem switched_output (H K : AddSubgroup (Mask.Dual (widths b)))
    (kept : ∀ v : Word b, payload (v,0) ∈ Mask.common (widths b) H K)
    {Z : Type} [Fintype Z] [DecidableEq Z] (g : Word b → Z)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : QIT.Channel (Rows (total b) 1) Z)
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (report : ReportsLabel (payloadProjector L w) g Ψ) :
    let σ := jointOutcome Φ Ψ (Mask.maskedBell (widths b) U V' H K)
    ∃ η : QIT.State (Rows (total b) 1),
      η.matrix = (Fintype.card (Word b) : ℂ) •
        ((Fintype.card (Rows (total b) 1) : ℂ)⁻¹ • payloadProjector L w 0) ∧
      η.vonNeumann = (total b : ℝ) - b ∧
      (∀ i j, block σ.matrix i j = if i = j then
        ∑ x, if (g x,x) = i then (Fintype.card (Word b) : ℝ)⁻¹ • η.matrix else 0 else 0) ∧
      σ.vonNeumann = total b := by
  intro σ
  let ρ := Mask.maskedBell (widths b) U V' H K
  obtain ⟨η, mat, entropy⟩ := activated_residual L w
  let q := (Fintype.card (Word b) : ℝ)⁻¹
  have scaled : q • η.matrix =
      (Fintype.card (Rows (total b) 1) : ℂ)⁻¹ • payloadProjector L w 0 := by
    have pos : (Fintype.card (Word b) : ℂ) ≠ 0 := by positivity
    rw [mat, ← Complex.coe_smul, smul_smul]
    simp only [q, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ pos, one_smul]
  have terms (x y : Word b) :
      let M := sectorOperator L w V' y ⊗ₖ payloadProjector L w x
      QIT.partialTraceB (M * ρ.matrix * Mᴴ) = if x = y then q • η.matrix else 0 := by
    have eq := activated_support L w U V' actU actV H K kept y x
    intro M
    rw [show M * ρ.matrix * Mᴴ = _ from eq]
    by_cases e : x = y
    · rw [if_pos e, if_pos e, scaled]
      exact activated_trace L w U V' actU actV H K y
    · rw [if_neg e, if_neg e, ← QIT.MatrixMap.partialTraceB_apply, map_zero]
  have blocks (i j : Z × Word b) : block σ.matrix i j =
      if i = j then ∑ x, if (g x,x) = i then q • η.matrix else 0 else 0 := by
    unfold σ
    rw [joint_outcome _ _ _ _ _ store report]
    split
    · refine sum_congr rfl fun x _ => ?_
      rw [show QIT.partialTraceB _ = _ from terms x i.2]
      rcases i with ⟨z,y⟩
      simp only [Prod.mk.injEq]
      by_cases e : g x = z <;> simp [e]
    · rfl
  refine ⟨η, mat, entropy, blocks, ?_⟩
  rw [report_side (fun _ : Word b => q) (fun _ => by unfold q; positivity)
    (fun x => (g x,x)) (fun _ => η) (fun _ _ _ => rfl) σ blocks,
    Pivot.paired_word_bits g, sum_const, card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity : (Fintype.card (Word b) : ℝ) ≠ 0), entropy]
  ring

theorem activated_outputs (even : 2 ∣ b) (r : Bool) (h : Hash b)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (report : ReportsLabel (payloadProjector L w) (Pivot.readWord (some r) h) Ψ)
    (R : Mask.Flag (widths b)) :
    let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) univ)
      (Mask.erase (widths b) R)
    (singleOutcome Ψ ρ).vonNeumann ≤ Pivot.preliminaryPair (widths b) b ∅ (some r) false ∧
      ∀ t : Fin 3, (∀ i, Mask.retained (R i) = switch b t i) →
        (jointOutcome Φ Ψ ρ).vonNeumann = Pivot.preliminaryPair (widths b) b ∅ (some r) true := by
  intro ρ
  constructor
  · rw [← Pivot.activated_ordinary even r h]
    exact (ordinary_output L w U V' actU actV _ _ _ Ψ report).2.2
  · intro t hR
    obtain ⟨_, _, _, _, ent⟩ := switched_output L w U V' actU actV _ _
      (kept_payload univ (mem_univ _) t R hR) _ Φ Ψ store report
    rw [← Pivot.activated_switched r h, Pivot.paired_word_bits]
    rw [show (jointOutcome Φ Ψ ρ).vonNeumann = (total b : ℝ) from ent]
    ring

end Noncomputability.Graph
end

/- Noncomputability.SwitchedPair -/
section
/-! # The corrected Bell state at a nonactivated first port -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling.Pivot Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

/-- The second mask can be ordinary or switched. -/
theorem dormant_pair (S : Finset Site) (R : Mask.Flag (widths b)) (s : Bool) :
    (Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S)
      (Mask.erase (widths b) R)).vonNeumann = preliminaryPair (widths b) b S none s := by
  have size : (∑ j, widths b j) = total b := by
    simp [Fintype.sum_sum_type,widths,total]
    ring
  rw [Mask.masked_width (widths b) (physical L w) U V' actU actV]
  cases s <;> simp [preliminaryPair,size,Mask.width]

/-- The sector label is uniform. When the first mask omits the payload,
all conditional residual states coincide. When the payload is present,
the first system carries the label in orthogonal subspaces. -/
theorem switched_pair (S : Finset Site) (t : Fin 3) (R : Mask.Flag (widths b))
    (hR : ∀ i, Mask.retained (R i) = switch b t i) :
    let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S)
      (Mask.erase (widths b) R)
    let M := bellRecorder L w V'
    ∃ (σ : QIT.State (Word b × Mask.PairRows (total b) 1))
      (τ : Word b → QIT.State (Mask.PairRows (total b) 1)),
      σ.matrix = M * ρ.matrix * Mᴴ ∧
      σ.vonNeumann = preliminaryPair (widths b) b S none true ∧
      (∀ y z, block σ.matrix y z = if y = z then
        (Fintype.card (Word b) : ℝ)⁻¹ • (τ y).matrix else 0) ∧
      (.inr () ∉ S → ∀ y, τ y = τ 0) ∧
      (.inr () ∈ S → ∀ y, ((1 : Register (total b) 1) ⊗ₖ payloadProjector L w y) *
        (τ y).matrix = (τ y).matrix) := by
  intro ρ M
  let H := Mask.forget (widths b) S
  let K := Mask.erase (widths b) R
  obtain ⟨σ,recorder,entropy,blocks,_⟩ :=
    bell_sectors L w U V' actU actV H K (switch_sector_mask L w t R hR)
  let N : ℝ := Fintype.card (Word b)
  have pos : 0 < N := by unfold N; positivity
  let A := bellBranch L w V'
  let τ (y : Word b) : QIT.State (Mask.PairRows (total b) 1) :=
    ⟨N • (A y * ρ.matrix * (A y)ᴴ),
     (ρ.pos.mul_mul_conjTranspose_same (A y)).smul pos.le,by
       rw [Matrix.trace_smul,Complex.real_smul]
       have tr := bell_branch_trace L w U V' actU actV H K y
       change (N:ℂ) * (bellBranch L w V' y * (Mask.maskedBell (widths b) U V' H K).matrix *
         (bellBranch L w V' y)ᴴ).trace = 1
       rw [tr,show (N:ℂ) = (Fintype.card (Word b) : ℂ) by simp [N],
         mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]⟩
  refine ⟨σ,τ,recorder,entropy.trans (dormant_pair L w U V' actU actV S R true),?_,?_,?_⟩
  · intro y z
    rw [blocks]
    split
    · exact (inv_smul_smul₀ pos.ne' (A y * ρ.matrix * (A y)ᴴ)).symm
    · rfl
  · intro absent y
    have eq (z) := bell_independent L w U V' actU actV S K absent z
    apply QIT.State.ext
    exact congrArg (fun C => N • C) ((eq y).trans (eq 0).symm)
  · intro present y
    change _ * (N • (A y * ρ.matrix * (A y)ᴴ)) = N • (A y * ρ.matrix * (A y)ᴴ)
    rw [Matrix.mul_smul]
    exact congrArg (fun C => N • C) (bell_first_support L w U V' actU actV H K
      (kept_payload S present t R hR) y)

end Noncomputability.Graph
end

/- Noncomputability.OutcomeIdle -/
section
/-! # Recording a local outcome with an arbitrary quantum reference -/

namespace Noncomputability.Sampling
open ReferencePurity Finset
open scoped Matrix Kronecker

/-- Apply the instrument to the first register only. Every matrix slice
of the untouched register, including off-diagonal slices, is retained. -/
theorem idle_outcome {A B Y : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype Y] [DecidableEq Y] (M : Y → QIT.CMatrix A)
    (Φ : QIT.Channel A (Y × A)) (store : StoresOutcome M Φ)
    (ρ : QIT.State (A × B)) (i j : Y) :
    block ((((Φ.prod (QIT.Channel.idChannel B)).applyState ρ).reindex
      (Equiv.prodAssoc Y A B)).matrix) i j =
      if i = j then (M i ⊗ₖ (1 : QIT.CMatrix B)) * ρ.matrix *
        (M i ⊗ₖ (1 : QIT.CMatrix B))ᴴ else 0 := by
  ext ⟨x,u⟩ ⟨y,v⟩ : 1
  change QIT.MatrixMap.kron Φ.map (QIT.Channel.idChannel B).map ρ.matrix
    ((i,x),u) ((j,y),v) = _
  rw [QIT.MatrixMap.kron_idChannel_apply_slice]
  let T : QIT.CMatrix A := Matrix.of fun a b => ρ.matrix (a,u) (b,v)
  change block (Φ.map T) i j x y = _
  rw [store T i j]
  by_cases h : i = j
  · rw [if_pos h,if_pos h]
    simp [T,Matrix.mul_apply,Matrix.conjTranspose_kronecker,Matrix.kroneckerMap_apply,
      Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  · rw [if_neg h,if_neg h]
    rfl

end Noncomputability.Sampling
end

/- Noncomputability.SwitchedIdle -/
section
/-! # The switched instrument with a nonactivated Bell partner -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling.Pivot Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

/-- The actual local instrument has the same output as the isometric
recorder. The latter is already diagonal in the recorded symbol. -/
theorem switched_idle
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (store : Sampling.StoresOutcome (sectorOperator L w V') Φ)
    (S : Finset Site) (t : Fin 3) (R : Mask.Flag (widths b))
    (hR : ∀ i, Mask.retained (R i) = switch b t i) :
    let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S)
      (Mask.erase (widths b) R)
    let M := bellRecorder L w V'
    let σ := ((Φ.prod (QIT.Channel.idChannel (Rows (total b) 1))).applyState ρ).reindex
      (Equiv.prodAssoc (Word b) (Rows (total b) 1) (Rows (total b) 1))
    ∃ τ : Word b → QIT.State (Mask.PairRows (total b) 1),
      σ.matrix = M * ρ.matrix * Mᴴ ∧
      σ.vonNeumann = preliminaryPair (widths b) b S none true ∧
      (∀ y z, block σ.matrix y z = if y = z then
        (Fintype.card (Word b) : ℝ)⁻¹ • (τ y).matrix else 0) ∧
      (.inr () ∉ S → ∀ y, τ y = τ 0) ∧
      (.inr () ∈ S → ∀ y, ((1 : Register (total b) 1) ⊗ₖ payloadProjector L w y) *
        (τ y).matrix = (τ y).matrix) := by
  intro ρ M σ
  obtain ⟨ν,τ,rec,ent,blocks,absent,present⟩ := switched_pair L w U V' actU actV S t R hR
  have same (y z : Word b) : block σ.matrix y z = block ν.matrix y z := by
    refine (Sampling.idle_outcome (sectorOperator L w V') Φ store ρ y z).trans ?_
    by_cases h : y = z
    · subst z
      rw [if_pos rfl,rec]
      rfl
    · rw [blocks,if_neg h,if_neg h]
  have eq : σ = ν := by
    apply QIT.State.ext
    ext ⟨y,i⟩ ⟨z,j⟩ : 1
    exact congrArg (fun A => A i j) (same y z)
  rw [eq]
  exact ⟨τ,rec,ent,blocks,absent,present⟩

end Noncomputability.Graph
end

/- Noncomputability.SwitchedRest -/
section
/-! # Removing the public symbol from the entropy of a switched pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling.Pivot Finset Control
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 32768

private theorem word_entropy (b : ℕ) :
    bits (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) id) = (b:ℝ) := by
  let q := fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹
  have observed : law q id = q := by
    funext x
    rw [law, sum_eq_single_of_mem x (mem_univ _)]
    · exact if_pos rfl
    · exact fun y _ hy => if_neg hy
  have mass : ∑ x, q x = 1 := by
    simp only [q,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity :
      (Fintype.card (Word b) : ℝ) ≠ 0)]
  have size : (Fintype.card (Word b) : ℝ) = (2:ℝ)^b := by simp [Word,ZMod.card]
  have term (x) : QIT.xlog2 (q x) = q x * (-(b:ℝ)) := by
    rw [QIT.xlog2, if_neg (by unfold q; positivity)]
    unfold q
    rw [size,QIT.log2,Real.log_inv,neg_div,Real.log_pow,
      mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  change bits (law q id) = _
  rw [observed,bits]
  simp only [term,← sum_mul,mass,one_mul,neg_neg]

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

/-- A switched pair spends exactly b bits of its entropy on the uniform
label. The remaining entropy is averaged over the conditional states. -/
theorem switched_rest
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (store : Sampling.StoresOutcome (sectorOperator L w V') Φ)
    (S : Finset Site) (t : Fin 3) (R : Mask.Flag (widths b))
    (hR : ∀ i, Mask.retained (R i) = switch b t i) :
    let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S)
      (Mask.erase (widths b) R)
    let σ := ((Φ.prod (QIT.Channel.idChannel (Rows (total b) 1))).applyState ρ).reindex
      (Equiv.prodAssoc (Word b) (Rows (total b) 1) (Rows (total b) 1))
    ∃ τ : Word b → QIT.State (Mask.PairRows (total b) 1),
      (∑ y, (Fintype.card (Word b) : ℝ)⁻¹ * (τ y).vonNeumann) + b =
        preliminaryPair (widths b) b S none true ∧
      (∀ y z, block σ.matrix y z = if y = z then
        (Fintype.card (Word b) : ℝ)⁻¹ • (τ y).matrix else 0) ∧
      (.inr () ∉ S → ∀ y, τ y = τ 0) ∧
      (.inr () ∈ S → ∀ y, ((1 : Register (total b) 1) ⊗ₖ payloadProjector L w y) *
        (τ y).matrix = (τ y).matrix) := by
  intro ρ σ
  obtain ⟨τ,_,entropy,blocks,absent,present⟩ :=
    switched_idle L w U V' actU actV Φ store S t R hR
  refine ⟨τ,?_,blocks,absent,present⟩
  let q := fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹
  have eq := Sampling.report_side q (fun _ => by unfold q; positivity) id τ
    (fun _ _ he => congrArg τ he) σ (by
      intro i j
      rw [blocks]
      by_cases h : i = j
      · rw [if_pos h,if_pos h,sum_eq_single_of_mem i (mem_univ _)]
        · exact (if_pos rfl).symm
        · exact fun y _ hy => if_neg hy
      · rw [if_neg h,if_neg h])
  rw [add_comm]
  exact (congrArg (· + ∑ y, q y * (τ y).vonNeumann) (word_entropy b).symm).trans
    (eq.symm.trans entropy)

end Noncomputability.Graph
end

/- Noncomputability.PairResidual -/
section
/-! # A common residual space and the entropy balance at every pair -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

private theorem constant_average (b : ℕ) (c : ℝ) :
    (∑ _ : Word b, (Fintype.card (Word b) : ℝ)⁻¹ * c) = c := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

open Sampling.Nomination

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

/-- One common residual space suffices for all four types of pairs.
Only a switched pair with retained first payload can carry a residual
dependence on the word. -/
theorem pair_residual (even : 2 ∣ b)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (Ψ : Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1)) (pure : χ.vonNeumann = 0) (h : Hash b)
    (report : ∀ t, ReportsLabel (payloadProjector L w) (Pivot.readWord (some t) h) (Ψ t))
    (S : Finset Site) (R : Mask.Flag (widths b)) (r : Option Bool) (s : Bool)
    (activate : r ≠ none → S = ∅)
    (flag : s = true → ∃ t, ∀ i, Mask.retained (R i) = switch b t i) :
    ∃ T : Word b → QIT.State (Mask.PairRows (total b) 1),
      PairResidual L w U V' Φ Ψ χ h S R r s T ∧
      ((.inr () ∈ S ∧ s = true) ∨ ∀ y, T y = T 0) ∧
      pairExtra b S r s +
        (∑ y, (Fintype.card (Word b) : ℝ)⁻¹ * (T y).vonNeumann) +
        b * Repair.jointWidth (fraction (Pivot.initialFirst (.inr ()) S r))
          (fraction (if s then some true else none)) =
        Pivot.preliminaryPair (widths b) b S r s := by
  cases r with
  | none =>
    cases s with
    | false =>
      let ρ := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S)
        (Mask.erase (widths b) R)
      refine ⟨fun _ => ρ, fun _ => rfl, Or.inr fun _ => rfl, ?_⟩
      rw [constant_average, show ρ.vonNeumann = _ from
        dormant_pair L w U V' actU actV S R false]
      by_cases keep : Sum.inr () ∈ S <;>
        simp [pairExtra, Pivot.initialFirst, keep, fraction, Repair.jointWidth]
    | true =>
      obtain ⟨t, hR⟩ := flag rfl
      obtain ⟨T, ent, blocks, gone, kept⟩ :=
        switched_rest L w U V' actU actV Φ store S t R hR
      refine ⟨T, ⟨blocks, kept⟩, ?_, ?_⟩
      · by_cases keep : Sum.inr () ∈ S
        · exact Or.inl ⟨keep, rfl⟩
        · exact Or.inr (gone keep)
      · simp only [pairExtra, if_true, zero_add, Repair.jointWidth, fraction, mul_one, add_sub_cancel_left]
        simpa using ent
  | some t =>
    have empty := activate (by simp)
    subst S
    cases s with
    | false =>
      have obs := ordinary_output L w U V' actU actV (Mask.forget (widths b) univ)
        (Mask.erase (widths b) R) _ (Ψ t) (report t)
      refine ⟨fun _ => χ.prod χ, ⟨fun _ => rfl, obs.1⟩, Or.inr fun _ => rfl, ?_⟩
      rw [constant_average, QIT.State.vonNeumann_prod, pure, ← Pivot.activated_ordinary even t h,
        Pivot.read_word_bits even]
      have half : ((b/2 : ℕ) : ℝ) = (b:ℝ)/2 := by
        apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
        exact_mod_cast Nat.div_mul_cancel even
      cases t <;> simp [pairExtra, Pivot.initialFirst, fraction, Repair.jointWidth, half] <;> ring
    | true =>
      obtain ⟨l, hR⟩ := flag rfl
      obtain ⟨η, _, ent, blocks, _⟩ := switched_output L w U V' actU actV _ _
        (kept_payload univ (mem_univ _) l R hR) _ Φ (Ψ t) store (report t)
      refine ⟨fun _ => η.prod χ, ⟨η, fun _ => rfl, blocks⟩, Or.inr fun _ => rfl, ?_⟩
      rw [constant_average, QIT.State.vonNeumann_prod, pure, ent, ← Pivot.activated_switched t h,
        Pivot.paired_word_bits]
      simp [pairExtra, fraction, Repair.jointWidth]

end Noncomputability.Graph
end


