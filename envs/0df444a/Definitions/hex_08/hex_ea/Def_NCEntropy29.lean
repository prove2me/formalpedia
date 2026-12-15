-- Prove2me | Definitions.hex_08.hex_ea.Def_NCEntropy29
-- name    : NCEntropy29
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:04:10.556766+00:00
-- url     : https://prove2.me/theorems/08ea741d-4bca-5ac6-8d52-ca4309b79365
-- title:
--   Sampling the two arrays from a common measured state
-- statement:
--   The Bell calculation and the converse use different marginals of one public draw. For an arbitrary input the conditional information in the entropy profile is realized on a common quantum side register. Its measurement supplies the same two arrays for all choices of the raw and hashed reports, so the sampling hypotheses use one value of the provisional entropy excess.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.FineSource, Noncomputability.SeparateDraw, Noncomputability.FullProbability, Noncomputability.PreProbability.

import Definitions.hex_4d.hex_2b.Def_NCEntropy28

/- Noncomputability.FineSource -/
section
/-! # One public experiment for the Bell calculation and the converse -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

private theorem with_independent {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [DecidableEq Z] {p : X → ℝ} {q : Z → ℝ} {f : X → Z} (h : law p f = q)
    (w : Y → ℝ) :
    law (fun z : X × Y => p z.1 * w z.2) (fun z => (f z.1,z.2)) =
      fun z => q z.1 * w z.2 := by
  have e : law w id = w := by
    funext y
    rw [law, sum_eq_single y]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  exact (pair_push p w f id).trans (by rw [h,e])

theorem full_projection (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p) :
    law (fullMass r h up act sw) reduce =
      fun z => experimentMass up act sw r.markRate (h.rate (p^5))
        (fun j i => h.rate (p^5) i j) z.1 * coinMass r.V r.γ z.2 := by
  exact with_independent
    (detail_projection b up act sw r.markRate (h.rate (p^5)) (fun j i => h.rate (p^5) i j))
    (coinMass r.V r.γ)

theorem fine_flags (a : BellChoice b n) (c : Coins m k) :
    let z := compress (fine a c)
    (offers z.2.1 z.1.1,offers z.2.2.1 z.1.2) = a.flag ∧
      (hashes z.2.1,hashes z.2.2.1) = a.table ∧ z.2.2.2 = c := by
  refine ⟨?_,rfl,rfl⟩
  exact (flags_agree a.draw a.coarse.2.1 a.coarse.2.2 a.hash).trans (Graph.coarse_flags a)

/-- A refinement may retain all choices of the second mask. Forgetting
them gives both the earlier Bell hypothesis and the compressed report law. -/
theorem common_draw (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (joint : law w (fun i => fine (a i) (c i)) = fullMass r h up act sw) :
    law w (fun i => ((a i).coarse,c i)) =
      (fun z => experimentMass up act sw r.markRate (h.rate (p^5))
        (fun j i => h.rate (p^5) i j) z.1 * coinMass r.V r.γ z.2) ∧
    law w (fun i => compress (fine (a i) (c i))) =
      fun z => keepMass p z.1 * tapeMass r h z.2 := by
  have bell := full_projection r h up act sw
  have report := compress_law r h up act sw hu ha hs
  rw [← joint, law_then] at bell report
  exact ⟨bell,report⟩

theorem fine_measurement (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (g : OfferGraph k Δ) (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (hp : p ∈ Set.Icc (0:ℝ) 1)
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (joint : law w (fun i => fine (a i) (c i)) = fullMass r h up act sw)
    {B : Type} [Fintype B] [DecidableEq B] (q : Arrays b r.n → ℝ)
    (σ : QIT.State (Record m k b r.n × B)) (Γ : QIT.Channel B (Rows b r.n))
    (meas : observationLaw Γ σ = law (fun x : Arrays b r.n × Ω => q x.1 * w x.2)
      (fun x => observeDraw (x.1,fine (a x.2) (c x.2)))) :
    MeasuredLocally r g q σ Γ := by
  have jointTape := (common_draw r h up act sw hu ha hs w a c joint).2
  have tape : law w (fun i => (compress (fine (a i) (c i))).2) = tapeMass r h := by
    have e := congrArg (fun d => law d Prod.snd) jointTape
    simp only [law_then] at e
    refine e.trans ?_
    funext y
    rw [law, Fintype.sum_prod_type, sum_comm, sum_eq_single y]
    · simp only [if_true, ← sum_mul, (keep_valid r.n p hp).2, one_mul]
    · intro x _ hx
      simp [hx]
    · simp
  have locals := (one_use_flags r g h uses edges sites).1
  have same := tape.trans locals.symm
  let sample := fun z : Arrays b r.n × Tape m k b r.n => readout (pack z)
  let tapeOf := fun i => (compress (fine (a i) (c i))).2
  let draws := fun x : PermutationTest.Site m → LocalTape b k => ∏ v, oneUse g p (x v)
  have eq := congrArg (fun d => law d sample)
    ((pair_push q w id tapeOf).trans
      (show (fun z => law q id z.1 * law w tapeOf z.2) =
          law (fun z : Arrays b r.n × (PermutationTest.Site m → LocalTape b k) =>
            q z.1 * draws z.2) (fun z => (id z.1, numberTape r.e z.2)) by
        rw [pair_push q draws id (numberTape r.e)]
        exact funext fun z => congrArg (fun t => law q id z.1 * t) (congrFun same z.2)))
  simp only [law_then] at eq
  exact meas.trans eq

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SeparateDraw -/
section
/-! # The survival masks are independent of the retained information -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

theorem split_full_keeps (z : FullDraw m k b n) : (splitFull z).1 = (compress z).1 := rfl

theorem split_full_law (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p) :
    law (fullMass r h up act sw) splitFull =
      fun z => keepMass p z.1 * preMass r h up act sw z.2 := by
  funext z
  obtain ⟨x, rfl⟩ := splitFull.surjective z
  rw [law, sum_eq_single_of_mem x (mem_univ _)]
  · rw [if_pos rfl]
    have mem (d : Fin r.n → Decision r.n) (i : Fin r.n) :
        i ∈ BellDraw.kept d ↔ (d i).2.1 = true := by
      rw [BellDraw.kept, mem_filter, and_iff_right (mem_univ _)]
    simp only [fullMass, detailMass, experimentMass, unpack, decisionArray, decisionMass,
      splitFull, Equiv.coe_fn_mk, compress, rowsOf, formRow, keepMass, maskMass, mem,
      preMass, preRowMass, stripDecision, sub_sub_cancel,
      prod_mul_distrib]
    ac_rfl
  · intro y _ hy
    exact if_neg (fun e => hy (splitFull.injective e))

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FullProbability -/
section
/-! # Normalization of the full Bell draw -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

private theorem mass_of_projection {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    {p : X → ℝ} {q : Y → ℝ} {f : X → Y} (e : law p f = q) (h : ∑ y, q y = 1) :
    ∑ x, p x = 1 := by
  rw [← e] at h
  unfold law at h
  rw [sum_comm] at h
  simpa using h

theorem full_probability (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    (∀ z, 0 ≤ fullMass r h up act sw z) ∧ ∑ z, fullMass r h up act sw z = 1 := by
  have ht : ∀ i, r.markRate i ∈ Set.Icc (0:ℝ) 1 :=
    OfferGraph.mark_range (fun i => (r.e.symm i).2)
  obtain ⟨left, right⟩ := h.feasible p r.markRate hp adm ht
  obtain ⟨nn, total, _⟩ := experiment_projection b up act sw r.markRate _ _ left right
  obtain ⟨coins, one, _⟩ := coin_product m r.V r.γ uses.2.2.2.2
  have details := mass_of_projection (detail_projection b up act sw r.markRate _ _) total
  constructor
  · intro z
    exact mul_nonneg (mul_nonneg (nn (unpack z.1)) (by positivity)) (coins z.2)
  · simp only [fullMass, Fintype.sum_prod_type, ← mul_sum, one, mul_one, details]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.PreProbability -/
section
/-! # The marginal law before the survival choices -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

private theorem marginal_probability {X K V : Type} [Fintype X] [Fintype K] [Fintype V]
    [DecidableEq K] [DecidableEq V] {p : X → ℝ} {q : K → ℝ} {r : V → ℝ} {f : X → K × V}
    (split : law p f = fun z => q z.1 * r z.2) (nn : ∀ x, 0 ≤ p x)
    (total : ∑ x, p x = 1) (one : ∑ k, q k = 1) :
    (∀ v, 0 ≤ r v) ∧ ∑ v, r v = 1 := by
  have marginal (v : V) : ∑ k, law p f (k,v) = r v := by
    rw [split]
    simp only [← sum_mul, one, one_mul]
  constructor
  · intro v
    rw [← marginal]
    exact sum_nonneg fun _ _ => sum_nonneg fun x _ => ite_nonneg (nn x) le_rfl
  · have mass : ∑ z, law p f z = 1 := by
      unfold law
      rw [sum_comm]
      simpa using total
    rw [Fintype.sum_prod_type, sum_comm] at mass
    simpa only [marginal] using mass

theorem pre_probability (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    (∀ z, 0 ≤ preMass r h up act sw z) ∧ ∑ z, preMass r h up act sw z = 1 := by
  obtain ⟨nn, total⟩ := full_probability r h uses up act sw hp adm
  have one := (keep_valid r.n p ⟨hp.1.le, hp.2.trans (by norm_num)⟩).2
  exact marginal_probability (split_full_law r h up act sw) nn total one

theorem pre_ensemble (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    ∃ E : QIT.Ensemble (Skeleton m k b r.n) Unit,
      ∀ z, (E.probs z : ℝ) = preMass r h up act sw z := by
  obtain ⟨nn, total⟩ := pre_probability r h uses up act sw hp adm
  let E : QIT.Ensemble (Skeleton m k b r.n) Unit :=
    { probs := fun z => ⟨preMass r h up act sw z, nn z⟩
      weights_sum := by
        apply NNReal.eq
        erw [NNReal.coe_sum, NNReal.coe_one]
        exact total
      states := fun _ => QIT.Classical.basisState () }
  exact ⟨E, fun _ => rfl⟩

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ActiveMarginal -/
section
/-! # Forgetting the public choices that have no effect on the masks -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

private theorem on_first {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (p : X → ℝ) (q : Y → ℝ) (f : X → Z) (one : ∑ y, q y = 1) :
    law (fun z : X × Y => p z.1 * q z.2) (fun z => f z.1) = law p f := by
  funext z
  rw [law, Fintype.sum_prod_type, law]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f x = z <;> simp [e, ← mul_sum, one]

private theorem on_second {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq Z]
    (p : X → ℝ) (q : Y → ℝ) (f : Y → Z) (one : ∑ x, p x = 1) :
    law (fun z : X × Y => p z.1 * q z.2) (fun z => f z.2) = law q f := by
  funext z
  rw [law, Fintype.sum_prod_type, sum_comm, law]
  refine sum_congr rfl fun y _ => ?_
  by_cases e : f y = z <;> simp [e, ← sum_mul, one]

theorem active_marginal (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    law (initialMass r h up act sw) (fun z => (z.1.1.1, z.2)) =
      fun z => BellDraw.mass up act sw z.1 * extraMass z.2 := by
  have ht : ∀ i, r.markRate i ∈ Set.Icc (0:ℝ) 1 :=
    OfferGraph.mark_range (fun i => (r.e.symm i).2)
  obtain ⟨left, right⟩ := h.feasible p r.markRate hp adm ht
  have proj := (experiment_projection b up act sw r.markRate _ _ left right).2.2
  have coins := (coin_product m r.V r.γ uses.2.2.2.2).2.1
  have kept := (keep_valid r.n p ⟨hp.1.le, hp.2.trans (by norm_num)⟩).2
  have full := congrArg (fun d => law d (fun z : BellDraw.Experiment b r.n × Coins m k => z.1.1))
    (full_projection r h up act sw)
  simp only [law_then] at full
  rw [on_first _ _ Prod.fst coins, proj] at full
  let f := fun v : Skeleton m k b r.n => v.1.1
  have split := congrArg (fun d => law d (fun z : Keeps r.n × Skeleton m k b r.n => f z.2))
    (split_full_law r h up act sw)
  simp only [law_then] at split
  rw [on_second _ _ f kept] at split
  have marginal : law (preMass r h up act sw) f = BellDraw.mass up act sw := split.symm.trans full
  have unchanged : law (extraMass : Extra b r.n → ℝ) id = extraMass := by
    funext y
    rw [law, sum_eq_single_of_mem y (mem_univ _)]
    · exact if_pos rfl
    · exact fun x _ hx => if_neg hx
  exact (pair_push (preMass r h up act sw) extraMass f id).trans
    (by rw [marginal, unchanged])

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BranchInvariant -/
section
/-! # The preliminary channel depends only on the mask draw and its extra flags -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

theorem branch_invariant {C : Layout.Ports b} (J : Gates C) (valid : C.Valid p)
    (z z' : Initial m k b n) (same : (z.1.1.1,z.2) = (z'.1.1.1,z'.2))
    (N P : Branch b n (Pair b))
    (h : AtBlock J (chosen C valid z) z.1.2 N)
    (h' : AtBlock J (chosen C valid z') z'.1.2 P) : N.map = P.map := by
  rcases z with ⟨⟨⟨ω,d,t⟩,c⟩,u⟩
  rcases z' with ⟨⟨⟨ω',d',t'⟩,c'⟩,u'⟩
  change (ω,u) = (ω',u') at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  -- The two port equations inspect neither the nominations nor the second hash.
  exact at_block_unique J _ c c' N P h h'

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ConditionalAverage -/
section
/-! # Removing unused choices from the conditional entropy -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Δ : ℕ} {p F : ℝ}

private theorem sum_push {Ω Z : Type} [Fintype Ω] [Fintype Z] [DecidableEq Z]
    {p : Ω → ℝ} {g : Ω → Z} {q : Z → ℝ} (h : law p g = q) (f : Z → ℝ) :
    (∑ i, p i * f (g i)) = ∑ z, q z * f z := by
  rw [← h]
  unfold law
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem assemble_active (t : Assignment b n) (S : Masks n)
    (z : Masks n × Extra b n) :
    activeFlags t S (assembleSwitch z) = ((t,S,z.1),z.2) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  ext i
  simp [activeFlags, assembleSwitch]

theorem switch_average
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) (f : RawFlags b n → ℝ) :
    (∑ z : RawFlags b n, (BellDraw.mass up act sw z.1 * extraMass z.2) * f z) =
      ∑ t, assignmentMass up t * ∑ S, act.mass S *
        ∑ u, (∏ j, Mask.switchWeight (widths b) p (u j)) * f (activeFlags t S u) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have eq := sum_push (switch_extra (b := b) sw hs) (fun u => f (activeFlags t S u))
  simp only [assemble_active] at eq
  rw [← eq, Fintype.sum_prod_type]
  simp only [BellDraw.mass, mul_sum, mul_assoc]

theorem conditional_average
    (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (P : Provisional J valid r h up act sw)
    (uses : r.Uses h) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n)) :
    (∑ i, initialMass r h up act sw i * ((P.branch i).applyState ρ).vonNeumann) =
      ∑ t, assignmentMass up t * ∑ S, act.mass S *
        ∑ u, (∏ j, Mask.switchWeight (widths b) p (u j)) * branchEntropy P ρ t S u := by
  let f := fun x : RawFlags b r.n =>
    ((P.branch (representative m k x)).applyState ρ).vonNeumann
  refine Eq.trans ?_ (switch_average up act sw hs f)
  rw [← sum_push (active_marginal r h uses up act sw hp adm) f]
  refine sum_congr rfl fun i _ => congrArg (fun s : QIT.State _ => initialMass r h up act sw i *
    s.vonNeumann) ?_
  let j := representative m k (i.1.1.1,i.2)
  have eq := branch_invariant J valid i j rfl (P.branch i) (P.branch j) (P.build i) (P.build j)
  apply QIT.State.ext
  exact congrArg (fun T => T ρ.matrix) eq

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ActivationCost -/
section
/-! # Averaging the activated outputs without an independence assumption on the input -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Δ : ℕ} {p F : ℝ}

theorem masked_mean (C : Ports b) (up : Switching.Law n (3/5)) (p : ℝ)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (Graph.total b*n) 1))
    (ρ : QIT.State (PortWord b n × PortWord b n)) :
    let f := Mask.switchProfile (widths b) n p C.R A ρ
    let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Graph.Site))
    (∑ t, assignmentMass up t * maskEntropy C p A ρ t) =
      V + (2-4/5)*n*Graph.total b := by
  intro f V
  have term (t : Assignment b n) :
      maskEntropy C p A ρ t =
        f (t.1 ∪ (t.2.1 ×ˢ univ)) + 2 * (Graph.total b * (n:ℝ)) -
          Mask.width (Mask.portWidths (widths b) n) (t.1 ∪ (t.2.1 ×ˢ univ)) := by
    simp only [f, Mask.switchProfile, maskEntropy, Mask.graph_full_width, Nat.cast_mul]
    ring
  simp only [term, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [assignment_profile up f, ← sum_mul, (assignment_law b up).2.1, assignment_width up]
  dsimp only [V]
  ring

theorem activation_cost (C : Ports b) (even : 2 ∣ b)
    (up : Switching.Law n (3/5)) (act : Switching.Law n p)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (Graph.total b*n) 1))
    (ρ : QIT.State (PortWord b n × PortWord b n))
    {B : Type} [Fintype B] [DecidableEq B]
    (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n))
    (mass : R.q = assignmentMass up) (w : R.width = fun t i => (reportWidth t i : ℝ)) :
    let f := Mask.switchProfile (widths b) n p C.R A ρ
    let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Graph.Site))
    (∑ t, assignmentMass up t * ∑ S, act.mass S *
      (maskEntropy C p A ρ t - discardedBits t S + (R.bits t S - R.loss t S))) =
      BellPlan.preliminaryTotal p b n + V + p*(Switching.meanFraction p * n * b) -
        R.mean act R.loss := by
  intro f V
  have mask := masked_mean C up p A ρ
  change (∑ t, assignmentMass up t * maskEntropy C p A ρ t) =
    V + (2-4/5)*n*Graph.total b at mask
  have drops : (∑ t : Assignment b n, assignmentMass up t *
      ∑ S, act.mass S * discardedBits t S) = (rawRate p + rawRate p)*n*Graph.total b := by
    simp only [discardedBits, ← mul_assoc, ← sum_mul]
    rw [removed_mean up act]
  have base (t : Assignment b n) : (∑ S, act.mass S * maskEntropy C p A ρ t) =
      maskEntropy C p A ρ t := by rw [← sum_mul,act.one,one_mul]
  unfold Readouts.mean
  rw [mass]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, base, Readouts.bits, w]
  rw [mask,drops,readout_mean even up act]
  unfold BellPlan.preliminaryTotal Switching.meanFraction rawRate
  ring

theorem start_of_branches
    (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (P : Provisional J valid r h up act sw)
    (uses : r.Uses h) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (A : Mask.Dual (Mask.portWidths (widths b) r.n) → unitary (Register (Graph.total b*r.n) 1))
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    {B : Type} [Fintype B] [DecidableEq B]
    (R : Readouts b r.n (Assignment b r.n) (Word b) B (Survival.Rows b r.n))
    (mass : R.q = assignmentMass up) (w : R.width = fun t i => (reportWidth t i : ℝ))
    (step : ∀ t S, maskEntropy C p A ρ t - discardedBits t S + (R.bits t S - R.loss t S) ≤
      ∑ u, (∏ j, Mask.switchWeight (widths b) p (u j)) * branchEntropy P ρ t S u) :
    let f := Mask.switchProfile (widths b) r.n p C.R A ρ
    let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin r.n × Graph.Site))
    BellPlan.preliminaryTotal p b r.n + V + p*(Switching.meanFraction p * r.n * b) -
      R.mean act R.loss ≤ ∑ i, initialMass r h up act sw i *
        ((P.branch i).applyState ρ).vonNeumann := by
  intro f V
  letI := r.fd
  rw [conditional_average J valid r h up act sw P uses hp adm hs ρ]
  have base := activation_cost C r.valid.even up act A ρ R mass w
  refine le_trans (le_of_eq base.symm) ?_
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ((assignment_law b up).1 t)
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (step t S) (act.nonneg S)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ProfileCMI -/
section
/-! # Conditional mutual information of the four profile values -/

namespace Noncomputability.Switching
open Finset

variable {A P Q : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q]

/-- The constant and the two additive width corrections cancel in the
profile gap, leaving the conditional mutual information of A and P given Q. -/
theorem profile_cmi (ω : QIT.State (A × (P × Q))) (f00 f10 f01 f11 a b c : ℝ)
    (h00 : ω.marginalB.marginalB.vonNeumann = f00 + c)
    (h10 : ω.marginalB.vonNeumann = f10 + c - a)
    (h01 : (ω.reindex ((Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc A Q P).symm)).marginalA.vonNeumann = f01 + c - b)
    (h11 : ω.vonNeumann = f11 + c - a - b) :
    let g := (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc A Q P).symm
    (ω.reindex g).condMutualInfo = f10 + f01 - f11 - f00 := by
  intro g
  have side : (ω.reindex g).marginalBC = ω.marginalB.reindex (Equiv.prodComm P Q) := rfl
  have middle : (ω.reindex g).marginalBOfABC = ω.marginalB.marginalB := by
    apply QIT.State.ext
    ext x y : 1
    change (∑ i : A, ∑ j : P, ω.matrix (i,(j,x)) (i,(j,y))) =
      ∑ j : P, ∑ i : A, ω.matrix (i,(j,x)) (i,(j,y))
    exact sum_comm
  rw [QIT.State.condMutualInfo_eq, QIT.State.marginalAB_eq_marginalA, middle, side,
    QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_reindex, h00, h10, h01, h11]
  ring

private def swapLeft (J X P : Type) : J × (X × P) ≃ X × (J × P) where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Appending an independent register to P leaves the AQ marginal fixed.
Its entropy enters PQ and APQ equally, so the conditional information is unchanged. -/
theorem pad_side {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (ω : QIT.State (A × (P × Q))) :
    let g := fun A P Q : Type => (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc A Q P).symm
    ∃ τ : QIT.State (A × ((J × P) × Q)),
      (τ.reindex (g A (J × P) Q)).condMutualInfo = (ω.reindex (g A P Q)).condMutualInfo ∧
      (τ.reindex (g A (J × P) Q)).marginalA = (ω.reindex (g A P Q)).marginalA := by
  intro g
  let σ := ω.reindex (g A P Q)
  let ξ := QIT.State.maximallyMixed J
  let ρ := (ξ.prod σ).reindex (swapLeft J (A × Q) P)
  have aq : ρ.marginalA = σ.marginalA := by
    apply QIT.State.ext
    ext x y : 1
    change (∑ z : J × P, ξ.matrix z.1 z.1 * σ.matrix (x,z.2) (y,z.2)) =
      ∑ p : P, σ.matrix (x,p) (y,p)
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul]
    rw [show ∑ j, ξ.matrix j j = 1 from ξ.trace_eq_one, one_mul]
  have side : ρ.marginalBC = (ξ.prod σ.marginalBC).reindex (swapLeft J Q P) := by
    apply QIT.State.ext
    ext x y : 1
    exact (mul_sum univ (fun i => σ.matrix ((i,x.1),x.2.2) ((i,y.1),y.2.2))
      (ξ.matrix x.2.1 y.2.1)).symm
  have all : ρ.vonNeumann = ξ.vonNeumann + σ.vonNeumann :=
    (QIT.State.vonNeumann_reindex _ _).trans (QIT.State.vonNeumann_prod _ _)
  refine ⟨ρ.reindex (g A (J × P) Q).symm, ?_, aq⟩
  change ρ.condMutualInfo = σ.condMutualInfo
  simp only [QIT.State.condMutualInfo_eq, QIT.State.marginalBOfABC_eq,
    QIT.State.marginalAB_eq_marginalA, aq, side, all, QIT.State.vonNeumann_reindex,
    QIT.State.vonNeumann_prod]
  ring

end Noncomputability.Switching
end

/- Noncomputability.SplitMarginals -/
section
/-! # Conditional information from the two complementary replacement maps -/

namespace Noncomputability.Switching
open ReferencePurity Finset
open scoped Kronecker

private theorem replacement_entropy {T B J : Type} [Fintype T] [DecidableEq T]
    [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] [Nonempty J]
    (ρ : QIT.State T) (σ : QIT.State B) (e : T ≃ B × J)
    (h : ρ.reindex e = σ.prod (QIT.State.maximallyMixed J)) :
    ρ.vonNeumann = σ.vonNeumann + QIT.log2 (Fintype.card J) :=
  Control.spectator_entropy ρ σ J ⟨inferInstance,e,1,by simp,by simp [h]⟩

/-- Replacing A or P by uniform noise leaves the complementary marginal.
After subtracting both spectator entropies the gap equals I(A:P|Q). -/
theorem split_marginals {A P Q : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (ρ σ τ : QIT.State (Q × (A × P)))
    (left : ∀ i j, block σ.matrix i j =
      (QIT.State.maximallyMixed A).matrix ⊗ₖ QIT.partialTraceA (block ρ.matrix i j))
    (right : ∀ i j, block τ.matrix i j =
      QIT.partialTraceB (block ρ.matrix i j) ⊗ₖ (QIT.State.maximallyMixed P).matrix) :
    let g := (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc A Q P).symm
    ∃ ω : QIT.State (A × (P × Q)), (ω.reindex g).condMutualInfo =
      σ.vonNeumann + τ.vonNeumann - ρ.vonNeumann -
        (ρ.marginalA.vonNeumann + QIT.log2 (Fintype.card A) + QIT.log2 (Fintype.card P)) ∧
      ∀ i j x y, block (ω.reindex g).marginalA.matrix i j x y =
        QIT.partialTraceB (block ρ.matrix x y) i j := by
  intro g
  let f := (Equiv.prodComm Q (A × P)).trans (Equiv.prodAssoc A P Q)
  let ω := ρ.reindex f
  refine ⟨ω, ?_, fun _ _ _ _ => rfl⟩
  let e : Q × (A × P) ≃ (P × Q) × A := f.trans (Equiv.prodComm A (P × Q))
  have hσ := replacement_entropy σ ω.marginalB e (by
    apply QIT.State.ext
    ext ⟨⟨p,x⟩,a⟩ ⟨⟨p',y⟩,a'⟩ : 1
    change block σ.matrix x y (a,p) (a',p') = QIT.partialTraceA (block ρ.matrix x y) p p' *
      (QIT.State.maximallyMixed A).matrix a a'
    rw [left, Matrix.kroneckerMap_apply, mul_comm])
  have hτ := replacement_entropy τ (ω.reindex g).marginalA (f.trans g) (by
    apply QIT.State.ext
    ext ⟨⟨a,x⟩,p⟩ ⟨⟨a',y⟩,p'⟩ : 1
    change block τ.matrix x y (a,p) (a',p') = QIT.partialTraceB (block ρ.matrix x y) a a' *
      (QIT.State.maximallyMixed P).matrix p p'
    rw [right, Matrix.kroneckerMap_apply])
  have q : (ω.reindex g).marginalBOfABC = ρ.marginalA := by
    apply QIT.State.ext
    ext x y : 1
    change (∑ a : A, ∑ p : P, ρ.matrix (x,a,p) (y,a,p)) =
      ∑ z : A × P, ρ.matrix (x,z) (y,z)
    rw [Fintype.sum_prod_type]
  have side : (ω.reindex g).marginalBC = ω.marginalB.reindex (Equiv.prodComm P Q) := rfl
  rw [QIT.State.condMutualInfo_eq, QIT.State.marginalAB_eq_marginalA, side, q,
    QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_reindex,
    show ω.vonNeumann = ρ.vonNeumann from QIT.State.vonNeumann_reindex ρ f, hσ, hτ]
  ring

end Noncomputability.Switching
end

/- Noncomputability.SplitProfile -/
section
/-! # Realizing a four-term profile difference as conditional mutual information -/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Label d ≃+ Survival.Label b 1) {n k m : ℕ}
    (s : (Fin k ⊕ Fin m) ≃ Fin n) (T : Finset (Fin n))
    (hl : ∀ i, s (.inl i) ∈ T) (hr : ∀ i, s (.inr i) ∉ T)
    (U : Finset (Fin n × Ω)) (disj : Disjoint U (T ×ˢ (univ : Finset Ω)))

include hl hr disj

/-- Retain the entire input on T alongside the other output. Tracing
out one factor and restoring its mixed state gives each of the other
terms, including the correct spectator dimensions. -/
theorem split_profile
    (A : Dual (portWidths d n) → unitary (Register (b*n) 1))
    (act : ActsBySigns (portWidths d n) (flatEquiv d e n) A)
    (D : Survival.Rows (b*n) 1 ≃ Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1)
    (split : ∀ x : Label (portWidths d n), (W (flatEquiv d e n x)).submatrix D.symm D.symm =
      W (flatEquiv d e k (fun i => x (s (.inl i.1),i.2))) ⊗ₖ
      W (flatEquiv d e m (fun i => x (s (.inr i.1),i.2))))
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (Z : QIT.State (Q × Survival.Rows (b*n) 1)) :
    let V := T ×ˢ (univ : Finset Ω)
    let N := fun S => twirlState A (forget (portWidths d n) S) Z
    let g := (Equiv.prodCongr (Equiv.refl (Survival.Rows (b*k) 1))
      (Equiv.prodComm (Survival.Rows (b*m) 1) Q)).trans (Equiv.prodAssoc _ _ _).symm
    ∃ ω : QIT.State (Survival.Rows (b*k) 1 × (Survival.Rows (b*m) 1 × Q)),
      (ω.reindex g).condMutualInfo = (N U).vonNeumann + (N V).vonNeumann -
        (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann ∧
      ∀ i j x y, block (ω.reindex g).marginalA.matrix i j x y =
        QIT.partialTraceB ((block (N (U ∪ V)).matrix x y).submatrix D.symm D.symm) i j := by
  intro V N g
  let R S := (N S).reindex ((Equiv.refl Q).prodCongr D)
  have eq (S) (i j : Q) : block (R S).matrix i j =
      (noiseMap A (forget (portWidths d n) S) (block Z.matrix i j)).submatrix D.symm D.symm := by
    rw [← noise_block]
    rfl
  have fact (i j : Q) := split_noise d e s T hl hr U disj A act D split (block Z.matrix i j)
  obtain ⟨ω,cmi,marg⟩ := Switching.split_marginals (R (U ∪ V)) (R U) (R V)
    (fun i j => by rw [eq,eq]; exact (fact i j).1)
    (fun i j => by rw [eq,eq]; exact (fact i j).2)
  refine ⟨ω,?_,marg⟩
  have keep : (R (U ∪ V)).marginalA = Z.marginalA := by
    refine Eq.trans ?_ (retain_marginal (portWidths d n) (flatEquiv d e n) (U ∪ V) A act Z)
    apply QIT.State.ext
    ext i j : 1
    exact D.symm.sum_comp (fun a => (N (U ∪ V)).matrix (i,a) (j,a))
  have base : N ∅ = Z.marginalA.prod (QIT.State.maximallyMixed _) :=
    empty_twirl _ _ A act Z
  have entropy := Control.spectator_entropy (N ∅) Z.marginalA (Survival.Rows (b*n) 1)
    ⟨inferInstance, Equiv.refl _,1,by simp,by simp [base]⟩
  rw [cmi,keep,entropy,
    Fintype.card_congr D,Fintype.card_prod,Nat.cast_mul,
    QIT.log2_mul (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)]
  simp only [R, QIT.State.vonNeumann_reindex, add_assoc]

end Noncomputability.Mask
end

/- Noncomputability.RotatePadded -/
section
/-! # Padding and rotating the first register of a conditional information -/

namespace Noncomputability.Switching
open ReferencePurity
open scoped Matrix Kronecker ComplexOrder

variable {A P Q I X : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

private theorem relabel_cmi (E : I ≃ A) (D : P ≃ X) (ρ : QIT.State ((A × Q) × P)) :
    (ρ.reindex ((E.symm.prodCongr (Equiv.refl Q)).prodCongr D)).condMutualInfo =
      ρ.condMutualInfo := by
  let σ := ρ.reindex ((E.symm.prodCongr (Equiv.refl Q)).prodCongr D)
  have aq : σ.marginalA = ρ.marginalA.reindex (E.symm.prodCongr (Equiv.refl Q)) :=
    QIT.State.marginalA_reindex_prodCongr _ _ _
  have side : σ.marginalBC = ρ.marginalBC.reindex ((Equiv.refl Q).prodCongr D) := by
    apply QIT.State.ext
    ext x y : 1
    exact E.sum_comp (fun a => ρ.matrix ((a,x.1),D.symm x.2) ((a,y.1),D.symm y.2))
  have middle : σ.marginalBOfABC = ρ.marginalBOfABC := by
    change σ.marginalA.marginalB = ρ.marginalA.marginalB
    rw [aq]
    apply QIT.State.ext
    ext x y : 1
    exact E.sum_comp (fun a => ρ.marginalA.matrix (a,x) (a,y))
  change σ.condMutualInfo = _
  rw [QIT.State.condMutualInfo_eq, QIT.State.condMutualInfo_eq, middle, side,
    QIT.State.marginalAB_eq_marginalA, QIT.State.marginalAB_eq_marginalA, aq]
  simp only [σ, QIT.State.vonNeumann_reindex]

private theorem tensor_isometry (X : Type) [Fintype X] [DecidableEq X]
    (V : Matrix I I ℂ) (h : Vᴴ * V = 1) :
    (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ * (V ⊗ₖ (1 : Matrix X X ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, h, Matrix.one_mul, Matrix.one_kronecker_one]

omit [DecidableEq I] in
private theorem slice (V : Matrix I I ℂ) (T : Matrix (I × X) (I × X) ℂ)
    (i j : I) (x y : X) :
    ((V ⊗ₖ (1 : Matrix X X ℂ)) * T * (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ) (i,x) (j,y) =
      (V * (Matrix.of fun a b => T (a,x) (b,y)) * Vᴴ) i j := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

omit [DecidableEq I] in
private theorem rotated_marginal (V : Matrix I I ℂ) (T : Matrix (I × X) (I × X) ℂ) :
    QIT.partialTraceB ((V ⊗ₖ (1 : Matrix X X ℂ)) * T * (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ) =
      V * QIT.partialTraceB T * Vᴴ := by
  have part : (∑ x, Matrix.of fun a b => T (a,x) (b,x)) = QIT.partialTraceB T := by
    ext i j : 1
    rw [Matrix.sum_apply]
    rfl
  ext i j : 1
  change (∑ x : X, ((V ⊗ₖ (1 : Matrix X X ℂ)) * T * (V ⊗ₖ (1 : Matrix X X ℂ))ᴴ)
    (i,x) (j,x)) = _
  simp only [slice, ← Matrix.sum_apply, ← Matrix.sum_mul, ← Matrix.mul_sum, part]

private theorem rotate_first (U : unitary (Matrix I I ℂ)) (ρ : QIT.State ((I × Q) × X)) :
    ∃ σ : QIT.State ((I × Q) × X), σ.condMutualInfo = ρ.condMutualInfo ∧
      ∀ i j x y, block σ.marginalA.matrix i j x y =
        (U.val * (Matrix.of fun a b => block ρ.marginalA.matrix a b x y) * U.valᴴ) i j := by
  let V := U.val ⊗ₖ (1 : Matrix Q Q ℂ)
  let M := V ⊗ₖ (1 : Matrix X X ℂ)
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hV : Vᴴ * V = 1 := tensor_isometry Q _ hU
  have hM : Mᴴ * M = 1 := tensor_isometry X _ hV
  let σ : QIT.State ((I × Q) × X) :=
    ⟨M * ρ.matrix * Mᴴ, ρ.pos.mul_mul_conjTranspose_same M, by
      rw [Matrix.trace_mul_cycle, hM, Matrix.one_mul, ρ.trace_eq_one]⟩
  have aq : σ.marginalA.matrix = V * ρ.marginalA.matrix * Vᴴ := rotated_marginal V ρ.matrix
  have middle : σ.marginalBOfABC = ρ.marginalBOfABC := by
    apply QIT.State.ext
    change QIT.partialTraceA σ.marginalA.matrix = QIT.partialTraceA ρ.marginalA.matrix
    rw [aq, Control.local_trace _ V hV ⟨U.val,rfl⟩]
  have side : σ.marginalBC = ρ.marginalBC := by
    apply QIT.State.ext
    ext x y : 1
    let T := Matrix.of fun a b => ρ.matrix ((a,x.1),x.2) ((b,y.1),y.2)
    have entry (i : I) : σ.matrix ((i,x.1),x.2) ((i,y.1),y.2) = (U.val * T * U.valᴴ) i i :=
      (slice V ρ.matrix (i,x.1) (i,y.1) x.2 y.2).trans
        (slice U.val (Matrix.of fun a b => ρ.matrix (a,x.2) (b,y.2)) i i x.1 y.1)
    change (∑ i, σ.matrix ((i,x.1),x.2) ((i,y.1),y.2)) = T.trace
    simp_rw [entry]
    change (U.val * T * U.valᴴ).trace = _
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  refine ⟨σ, ?_, ?_⟩
  · rw [QIT.State.condMutualInfo_eq, QIT.State.condMutualInfo_eq, middle, side,
      QIT.State.marginalAB_eq_marginalA, QIT.State.marginalAB_eq_marginalA,
      Sharing.entropy_conjugation ρ σ M hM rfl,
      Sharing.entropy_conjugation ρ.marginalA σ.marginalA V hV aq]
  · intro i j x y
    rw [aq]
    exact slice U.val ρ.marginalA.matrix i j x y

/-- Add an independent copy of the input space to the side register,
relabel that enlarged register, and rotate the first register. -/
theorem rotate_padded [Nonempty A] (E : I ≃ A) (D : A × P ≃ X)
    (U : unitary (Matrix I I ℂ)) (ω : QIT.State (A × (P × Q))) :
    let g := fun A P Q : Type => (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm P Q)).trans
      (Equiv.prodAssoc A Q P).symm
    ∃ ξ : QIT.State (I × (X × Q)),
      (ξ.reindex (g I X Q)).condMutualInfo = (ω.reindex (g A P Q)).condMutualInfo ∧
      ∀ i j x y, block (ξ.reindex (g I X Q)).marginalA.matrix i j x y =
        (U.val * (Matrix.of fun a b => block (ω.reindex (g A P Q)).marginalA.matrix
          (E a) (E b) x y) * U.valᴴ) i j := by
  intro g
  obtain ⟨τ,cmi,aq⟩ := pad_side (J := A) ω
  let ρ := τ.reindex (g A (A × P) Q)
  let μ := ρ.reindex ((E.symm.prodCongr (Equiv.refl Q)).prodCongr D)
  obtain ⟨σ,eq,entries⟩ := rotate_first U μ
  have left : μ.marginalA =
      (ω.reindex (g A P Q)).marginalA.reindex (E.symm.prodCongr (Equiv.refl Q)) := by
    unfold μ
    rw [QIT.State.marginalA_reindex_prodCongr]
    exact congrArg (fun η => QIT.State.reindex η (E.symm.prodCongr (Equiv.refl Q))) aq
  refine ⟨σ.reindex (g I X Q).symm, eq.trans ((relabel_cmi E D ρ).trans cmi), ?_⟩
  rw [left] at entries
  exact entries

end Noncomputability.Switching
end

/- Noncomputability.RotatedCharacters -/
section
/-! # Character expectations on the rotated marginal of an arbitrary matrix -/

namespace Noncomputability.Switching
open ReferencePurity Finset
open scoped Matrix Kronecker

private theorem product_trace {A P : Type} [Fintype A] [Fintype P] [DecidableEq P]
    (T : Matrix (A × P) (A × P) ℂ) (Z : Matrix A A ℂ) :
    (T * (Z ⊗ₖ (1 : Matrix P P ℂ))).trace = (QIT.partialTraceB T * Z).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.partialTraceB,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The observable is local after splitting the registers and diagonal
after the rotation. The input can be an off-diagonal block of a joint state. -/
theorem rotated_character {A P I X : Type} [Fintype A] [DecidableEq A] [Fintype P]
    [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (E : I ≃ A) (D : A × P ≃ X) (U : unitary (Matrix I I ℂ))
    (M Y : Matrix X X ℂ) (Z : Matrix A A ℂ) (f : I → ℂ)
    (split : Y.submatrix D D = Z ⊗ₖ (1 : Matrix P P ℂ))
    (diag : U.val * Z.submatrix E E * U.valᴴ = Matrix.diagonal f) :
    (M * Y).trace = ∑ i, f i *
      (U.val * (QIT.partialTraceB (M.submatrix D D)).submatrix E E * U.valᴴ) i i := by
  have unit : U.valᴴ * U.val = 1 := U.property.1
  have rotate (S T : Matrix I I ℂ) :
      (S * T).trace = ((U.val * S * U.valᴴ) * (U.val * T * U.valᴴ)).trace := by
    have eq : (U.val * S * U.valᴴ) * (U.val * T * U.valᴴ) =
        U.val * (S * (U.valᴴ * U.val) * T) * U.valᴴ := by simp only [Matrix.mul_assoc]
    rw [eq, unit, Matrix.mul_one, Matrix.trace_mul_cycle, unit, Matrix.one_mul]
  rw [← Purity.trace_relabel D M Y, split, product_trace, Matrix.trace_mul_comm,
    ← Purity.trace_relabel E Z _, rotate, diag]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

end Noncomputability.Switching
end

/- Noncomputability.SelectedInput -/
section
/-! # Joint input for the reports on a fixed set of empty ports -/
namespace Noncomputability.Layout.Ports
open Graph Control ReferencePurity RealPauli Switching Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Rotate the selected sector into the payload basis. The Fourier moments
keep the entire other output as a matrix-valued reference. -/
theorem selected_input {b n k m : ℕ} (C : Ports b)
    (s : (Fin k ⊕ Fin m) ≃ Fin n) (T : Finset (Fin n))
    (hl : ∀ i, s (.inl i) ∈ T) (hr : ∀ i, s (.inr i) ∉ T)
    (U : Finset (Fin n × Site)) (disj : Disjoint U (T ×ˢ (univ : Finset Site)))
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (Z : QIT.State (Q × PortWord b n)) :
    let V := T ×ˢ (univ : Finset Site)
    let N := fun S => twirlState A (Mask.forget (Mask.portWidths (widths b) n) S) Z
    let g := fun I : Type => (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm (PortWord b n) Q)).trans
      (Equiv.prodAssoc _ _ _).symm
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
      (ξ : QIT.State ((Survival.Rows b k × J) × (PortWord b n × Q))),
      (ξ.reindex (g _)).condMutualInfo = (N U).vonNeumann + (N V).vonNeumann -
        (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann ∧
      ∀ v : Survival.Rows b k,
        (∑ i, sign (Survival.parity (v,i.1)) • block (ξ.reindex (g _)).marginalA.matrix i i) =
        coeff Z.matrix (RealPauli.W (payloadMap C.control C.helper n (extendRows s v,0))) := by
  intro V N g
  let e := physical C.control C.helper
  obtain ⟨D,split⟩ := Mask.split_pauli (widths b) e s
  obtain ⟨ω,hω,hm⟩ := Mask.split_profile (widths b) e s T hl hr U disj A act D split Z
  obtain ⟨J,fJ,dJ,nJ,P,L,hL⟩ := payload_sectors C.control C.helper k
  obtain ⟨ξ,cmi,entries⟩ := rotate_padded P D.symm L ω
  refine ⟨J,fJ,dJ,nJ,ξ,cmi.trans hω,?_⟩
  intro v
  obtain ⟨ps,hs⟩ := payload_partition C.control C.helper s D split v
  have sub : Mask.support (Mask.portWidths (widths b) n)
      (payloadArray b n (extendRows s v,0)) ⊆ U ∪ V := by
    refine hs.trans fun z hz => mem_union_right _ ?_
    obtain ⟨h,h'⟩ := mem_product.mp hz
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact mem_product.mpr ⟨hi ▸ hl i,h'⟩
  let Y := RealPauli.W (payloadMap C.control C.helper n (extendRows s v,0))
  have eq := Mask.retain_coeff (Mask.portWidths (widths b) n)
    (Mask.flatEquiv (widths b) e n) (U ∪ V) A act Z (payloadArray b n (extendRows s v,0))
  rw [if_pos sub] at eq
  change coeff (N (U ∪ V)).matrix Y = coeff Z.matrix Y at eq
  change _ = coeff Z.matrix Y
  rw [← eq]
  let f := fun i : Survival.Rows b k × J => sign (Survival.parity (v,i.1))
  have diag : L.val * (RealPauli.W (payloadMap C.control C.helper k (v,0))).submatrix P P *
      L.valᴴ = Matrix.diagonal f := by
    rw [hL, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp only [mul_one, f]
  ext x y : 1
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ (rotated_character P D.symm L (block (N (U ∪ V)).matrix x y) Y _ f ps diag).symm
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_apply, smul_eq_mul]
  exact congrArg (f i * ·) ((entries i i x y).trans (by simp only [hm]; rfl))

end Noncomputability.Layout.Ports
end

/- Noncomputability.ProfileReference -/
section
/-! # A common flagged quantum reference for the switched profile -/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- Put the switch flags and the second output together in a single
reference. Its flag entropy cancels in the four-term difference, as do
the additive width corrections for disjoint retained sets. -/
theorem profile_reference {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    {b m : ℕ} (A : Dual (portWidths d n) → unitary (Register b m))
    (ρ : QIT.State (PairRows b m)) :
    let F := Fin n → SwitchFlag d
    let H := fun u : F => erase (portWidths d n) (flagEquiv d n (choice d R ∘ u))
    let q := fun u : F => ∏ j, switchWeight d p (u j)
    ∃ Z : QIT.State ((F × Survival.Rows b m) × Survival.Rows b m),
      (∀ i j x y, block Z.matrix x y i j = flaggedNoise A H q (block ρ.matrix i j) x y) ∧
      ∀ U V : Finset (Fin n × Ω), Disjoint U V →
        let N := fun S => twirlState A (forget (portWidths d n) S) Z
        let f := switchProfile d n p R A ρ
        (N U).vonNeumann + (N V).vonNeumann - (N (U ∪ V)).vonNeumann - (N ∅).vonNeumann =
          f U + f V - f (U ∪ V) - f ∅ := by
  intro F H q
  obtain ⟨_, pos, one⟩ := switch_law d p hp hp1 n
  obtain ⟨Z, act, ent⟩ := flagged_profile A H q pos one ρ
  refine ⟨Z, act, ?_⟩
  intro U V disj N f
  let D := portWidths d n
  have eq (S) : (N S).vonNeumann = -(∑ u, QIT.xlog2 (q u)) +
      (f S + 2 * (width D univ : ℝ) - width D S) := by
    refine (ent (forget D S)).trans ?_
    have cancel (a x y z : ℝ) : a + x = a + ((x - y + z) + y - z) := by ring
    exact cancel _ _ (2 * (width D univ : ℝ)) (width D S)
  have add : width D (U ∪ V) = width D U + width D V := sum_union disj
  have zero : width D ∅ = 0 := sum_empty
  rw [eq, eq, eq, eq, add, zero, Nat.cast_add, Nat.cast_zero]
  ring

end Noncomputability.Mask
end

/- Noncomputability.PhysicalSide -/
section
/-! # One physical side state for every activation of a fixed assignment -/

namespace Noncomputability.Layout.Ports
open Graph Control ReferencePurity RealPauli Switching Sharing Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

/-- For an arbitrary joint input, choose the side states before the
activation set, the full-array ensemble, and its reported labels.
The same states work for every encoding with the specified fibers. -/
theorem physical_side {b n : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)
    (ρ : QIT.State (PortWord b n × PortWord b n)) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (side : Assignment b n → QIT.State ((Fin n → Word b) × B)),
      ∀ (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
        (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n)),
        C.Reads ρ E → R.state = side →
        (∀ t S, ∃ g, Reports E (R.input t S) g ∧ ∀ x y, g x = g y ↔ ∀ i ∈ S,
          (i ∈ assigned true t → x i = y i) ∧
          (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))) →
        R.LocalReadout C (Mask.switchProfile (widths b) n p C.R A ρ) := by
  let X := PortWord b n
  let F := Fin n → Mask.SwitchFlag (widths b)
  let Q := F × X
  let d := Mask.portWidths (widths b) n
  let H := fun u : F => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))
  let q := fun u : F => ∏ j, Mask.switchWeight (widths b) p (u j)
  let L := flaggedNoise A H q
  let f := Mask.switchProfile (widths b) n p C.R A ρ
  obtain ⟨ne,pos,one⟩ := Mask.switch_law (widths b) p hp hp1 n
  obtain ⟨Z,hZ,gap⟩ := Mask.profile_reference (widths b) n p hp hp1 C.R A ρ
  have avg := C.action_entropy p valid hp hp1 n A act
  let g := fun I : Type => (Equiv.prodCongr (Equiv.refl I) (Equiv.prodComm X Q)).trans
    (Equiv.prodAssoc I Q X).symm
  have per (t : Assignment b n) :
      ∃ side : QIT.State ((Fin n → Word b) × (X × Q)),
      ∀ (E : QIT.Ensemble (Survival.Rows b n) X)
        (R : Readouts b n (Assignment b n) (Word b) (X × Q) (Survival.Rows b n)),
        C.Reads ρ E → R.state t = side →
        ∀ (S : Finset (Fin n)) (h : Survival.Rows b n → Survival.Rows b n),
        Reports E (R.input t S) h → (∀ x y, h x = h y ↔ ∀ i ∈ S,
          (i ∈ assigned true t → x i = y i) ∧
          (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))) →
        ∃ U V : Finset (Fin n × Site), Disjoint U V ∧
          ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
            (ξ : QIT.State (I × (X × Q))) (Φ : QIT.Channel I (Survival.Rows b n)),
            let σ := (Φ.prod (QIT.Channel.idChannel (X × Q))).applyState ξ
            (ξ.reindex (g I)).condMutualInfo = f U + f V - f (U ∪ V) - f ∅ ∧
            σ.marginalA.vonNeumann = R.labelEntropy t S ∧
            σ.conditionalEntropy = R.bits t S - R.loss t S ∧
            σ.marginalA.vonNeumann - (σ.reindex (g _)).marginalA.conditionalEntropy = R.info C t S := by
    let T := assigned true t ∪ assigned false t
    let U := t.1 ∪ (t.2.1 ×ˢ (univ : Finset Site))
    let V := T ×ˢ (univ : Finset Site)
    have disj : Disjoint U V := provisional_disjoint t
    obtain ⟨s,hs,hr⟩ := Mask.port_partition T
    have hl (i) : s (.inl i) ∈ T := (hs i).symm ▸ (T.equivFin.symm i).property
    obtain ⟨J,fJ,dJ,nJ,ξ,cmi,mom⟩ := C.selected_input s T hl hr U disj A act Z
    let I := Survival.Rows b T.card × J
    obtain ⟨a,lift⟩ := report_lift t s hl hr J
    obtain ⟨side,meas⟩ := side_channel a ξ
    refine ⟨side,?_⟩
    intro E R read same S h rep fibers
    obtain ⟨r,enc,compat⟩ := lift S h fibers
    obtain ⟨Φ,action,cond⟩ := meas S _ r enc
    refine ⟨U,V,disj,I,inferInstance,inferInstance,ξ,Φ,?_⟩
    intro σ
    refine ⟨cmi.trans (gap U V disj),?_⟩
    -- Identify the entire label-reference state before taking entropies.
    obtain ⟨marg,blocks⟩ := reported_marginal ξ Φ r action
    let M := fun i : I => block (ξ.reindex (g I)).marginalA.matrix i i
    have grouped := group_reports s E (R.input t S) h rep r compat L M (by
      intro v
      exact (mom v).trans ((flagged_coeff L ρ Z hZ _).trans
        (congrArg L (C.read_moments ρ E read (extendRows s v)))))
    have out (i j) : block (σ.reindex (g _)).marginalA.matrix i j =
        if i = j then L (((R.input t S).probs i : ℝ) • ((R.input t S).states i).matrix) else 0 :=
      (blocks i j).trans (by split <;> [exact grouped i; rfl])
    obtain ⟨label,info⟩ := flagged_information A H q pos one (R.input t S)
      (σ.reindex (g _)).marginalA out
    rw [marg] at label info
    refine ⟨label,?_,info.trans ?_⟩
    · unfold Readouts.bits Readouts.loss readoutDeficit
      rw [same, sub_sub_cancel]
      exact cond
    · let D := R.input t S
      change Mask.switchEntropy (widths b) n p C.R A D.averageState -
        ∑ i, (D.probs i : ℝ) * Mask.switchEntropy (widths b) n p C.R A (D.states i) = _
      simp only [avg]
      rfl
  choose side realize using per
  refine ⟨X × Q,inferInstance,inferInstance,side,?_⟩
  intro E R read same reports t S
  obtain ⟨h,rep,fibers⟩ := reports t S
  obtain ⟨U,V,disj,I,fi,di,ξ,Φ,ok⟩ := realize t E R read (congrFun same t) S h rep fibers
  exact ⟨U,V,disj,I,X,Q,Survival.Rows b n,fi,di,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,ξ,Φ,ok⟩

end Noncomputability.Layout.Ports
end

/- Noncomputability.ReadoutSide -/
section
/-! # Realization of the raw and hashed observations in equation (7) -/

namespace Noncomputability.Layout
open Nonadditivity Channels FlagEntropy Graph Control Sharing Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

/-- Construct the joint readout states before choosing the activation
law, then apply the entropy inequalities to the resulting local channels. -/
theorem Ports.realize_readouts {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (small : p ≤ 1/(20*(1+17090328))) (even : 2 ∣ b) (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1), Mask.ActsBySigns d e A ∧
      Mask.BlockAction C.switched C.T (widths b) n id
        (fun u => ∏ j, Mask.switchWeight (widths b) p (u j))
        (fun u => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))) A ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (up : Law n (3/5)),
        let ρ := toState (pureState v hv)
        let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
          (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
          (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n)), C.Reads ρ E ∧
          R.q = assignmentMass up ∧ R.width = (fun t i => (reportWidth t i : ℝ)) ∧
          (∀ t S, ∃ g, Reports E (R.input t S) g ∧ ∀ x y, g x = g y ↔ ∀ i ∈ S,
            (i ∈ assigned true t → x i = y i) ∧
            (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))) ∧
          R.LocalReadout C f ∧
          ∀ w : Law n p,
            let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
            let M := meanFraction p * n * b
            let Ξ := V + p*M - R.mean w R.loss + 246*n
            8*(n : ℝ) ≤ Ξ ∧ 9*Δ ≤ 50*17090328*Ξ ∧
              p*M - (6*17090328+21)*Ξ ≤ R.mean w (R.info C) ∧
              p*M - (18*17090328+132)*Ξ ≤ R.mean w (fun t S => C.exposed p (R.input t S)) := by
  intro d e
  obtain ⟨A,act,blocks,main⟩ := C.raw_hash_array p valid hp small even n
  refine ⟨A,act,blocks,?_⟩
  intro v hv up ρ Δ f
  obtain ⟨B,fb,db,side,realize⟩ := C.physical_side p valid hp (small.trans (by norm_num)) A act ρ
  obtain ⟨E,R,read,q,width,same,common,est⟩ := main v hv up (Word b) B side
  have link : R.LocalReadout C f := realize E R read same common
  exact ⟨B,fb,db,E,R,read,q,width,common,link,fun w => est w link⟩

end Noncomputability.Layout
end

/- Noncomputability.ArrayMarginals -/
section
/-! # A common entropy deficit for the two measured arrays -/

namespace Noncomputability.Layout.Ports
open Graph Control Finset Nonadditivity Channels FlagEntropy

/-- Each measured marginal has deficit bounded by that of its quantum
input. Purity makes these two input deficits equal. -/
theorem array_marginals {b n : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
    (read : C.Reads (toState (pureState v hv)) E) :
    let ρ := toState (pureState v hv)
    let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
    let q := fun a : Survival.Rows b n × Survival.Rows b n => C.arrayLaw E a.1 a.2
    (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω) = 1 ∧
    (n : ℝ)*b - bits (law q Prod.fst) ≤ Δ ∧
    (n : ℝ)*b - bits (law q Prod.snd) ≤ Δ := by
  intro ρ Δ q
  obtain ⟨pos,one,left,right⟩ := C.joint_arrays p valid ρ E read
  have fst : law q Prod.fst = C.outcomes ρ.marginalA := by
    funext x
    rw [law, Fintype.sum_prod_type, sum_comm]
    simpa [q] using left x
  have snd : law q Prod.snd = C.outcomes ρ.marginalB := by
    funext y
    rw [law, Fintype.sum_prod_type]
    simpa [q] using right y
  have entropy : ρ.marginalB.vonNeumann = ρ.marginalA.vonNeumann := Mask.pure_sides v hv
  refine ⟨fun a => pos a.1 a.2, (Fintype.sum_prod_type q).trans one, ?_, ?_⟩
  · rw [fst, mul_comm]
    exact C.outcomes_deficit p valid ρ.marginalA
  · rw [snd, mul_comm]
    unfold Δ
    rw [← entropy]
    exact C.outcomes_deficit p valid ρ.marginalB

end Noncomputability.Layout.Ports
end

/- Noncomputability.ProductTests -/
section
/-! # Recovering the entire distribution from products of one-site tests -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical

/-- A product formula for one-site observables suffices even for scores
that depend jointly on every observation in the string. -/
theorem product_tests {I X A B : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype A] [Fintype B]
    (q : A → ℝ) (w : B → ℝ) (z : A → B → I → X) (r : X → ℝ)
    (test : ∀ f : I → X → ℝ,
      (∑ a, q a * ∑ b, w b * ∏ i, f i (z a b i)) = ∏ i, ∑ x, r x * f i x)
    (h : (I → X) → ℝ) :
    (∑ a, q a * ∑ b, w b * h (z a b)) = ∑ y : I → X, (∏ i, r (y i)) * h y := by
  have atom (y : I → X) :
      (∑ a, q a * ∑ b, w b * (if z a b = y then (1:ℝ) else 0)) = ∏ i, r (y i) := by
    simpa only [Fintype.prod_boole, ← funext_iff, mul_ite, mul_one, mul_zero,
      Fintype.sum_ite_eq'] using test (fun i x => if x = y i then 1 else 0)
  simp_rw [← atom, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp [ite_mul, mul_ite]

end Noncomputability.Sampling
end

/- Noncomputability.DrawProduct -/
section
/-! # Independent observations from the public assignment and activation flags -/
noncomputable section
namespace Noncomputability.Sampling
open Graph Switching Finset

variable {b n : ℕ}

/-- Fair sites, upgrade bit, report type, hash and activation bit at one port. -/
private abbrev Trial (b : ℕ) := (Finset Site × Bool × Bool × Hash b) × Bool

private def result (z : Trial b) : Draw b :=
  (if z.2 = true ∧ z.1.2.1 = false ∧ z.1.1 = ∅ then some z.1.2.2.1 else none,
    z.1.2.2.2)

private def mass (p : ℝ) (z : Trial b) : ℝ :=
  (if z.1.2.1 then (3:ℝ)/5 else 1-3/5) / Fintype.card (Finset Site) /
    2 / Fintype.card (Hash b) * (if z.2 then p else 1-p)

/-- At a fixed hash, only the empty fair mask changes the no-report value.
Its contribution is divided equally between the raw and hashed reports. -/
private theorem single_draw (p : ℝ) (f : Draw b → ℝ) :
    let u := p * (2:ℝ)^(-60 : ℤ) / 5
    (∑ z : Trial b, mass p z * f (result z)) = ∑ z : Draw b, drawMass u u z * f z := by
  intro u
  let e : (Hash b × Finset Site × Bool × Bool × Bool) ≃ Trial b :=
    ⟨fun ⟨h,T,c,a,s⟩ => ((T,c,a,h),s), fun ⟨⟨T,c,a,h⟩,s⟩ => (h,T,c,a,s),
      fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp]
  conv_rhs => rw [Fintype.sum_prod_type, sum_comm]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  let N := (Fintype.card (Hash b) : ℝ)
  let M := (Fintype.card (Finset Site) : ℝ)
  let base := f (none,h) / M / N
  let extra := p / 5 / M / N * (f (some true,h) + f (some false,h) - 2 * f (none,h))
  have part (T : Finset Site) :
      (∑ z : Bool × Bool × Bool, mass p (e (h,T,z)) * f (result (e (h,T,z)))) =
        base + if T = ∅ then extra else 0 := by
    by_cases ht : T = ∅ <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk, mass, result,
        base, extra, M, N, ht, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
        true_and, false_and, and_false] <;> ring
  rw [Fintype.sum_prod_type]
  simp_rw [part]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Fintype.sum_ite_eq',
    Fintype.sum_option, Fintype.sum_bool]
  have sites : Fintype.card Site = 60 := by simp [Site]
  norm_num [base, extra, M, N, u, drawMass, sites]
  ring

private def indicators (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

private def pairArrays {A B X Y : Type} (e : A ≃ (Fin n → X)) (f : B ≃ (Fin n → Y)) :
    A × B ≃ (Fin n → X × Y) :=
  (e.prodCongr f).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

private def trials (b n : ℕ) : Assignment b n × Finset (Fin n) ≃ (Fin n → Trial b) :=
  pairArrays (pairArrays (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Site) n))
    (pairArrays (indicators n) (pairArrays (Equiv.refl _) (Equiv.refl _)))) (indicators n)

private theorem trials_result (t : Assignment b n) (S : Finset (Fin n)) (i : Fin n) :
    result (trials b n (t,S) i) = draw t S i := by
  have empty : Mask.portSet t.1 i = ∅ ↔ ∀ j, (i,j) ∉ t.1 := by
    simp only [eq_empty_iff_forall_notMem, Mask.mem_portSet]
  change result ((Mask.portSet t.1 i, decide (i ∈ t.2.1), t.2.2.1 i, t.2.2.2 i),
    decide (i ∈ S)) = _
  simp only [result, draw, assigned, mem_filter, mem_univ, true_and, and_true,
    decide_eq_true_eq, decide_eq_false_iff_not, empty]

variable (p : ℝ) (up : Law n (3/5)) (w : Law n p)
  (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
  (hw : ∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p)
include hu hw

private theorem trials_mass (t : Assignment b n) (S : Finset (Fin n)) :
    (∏ i, mass p (trials b n (t,S) i)) = assignmentMass up t * w.mass S := by
  have count : Fintype.card (Finset (Fin n × Site)) = Fintype.card (Finset Site) ^ n := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Site) n)),
      Fintype.card_fun, Fintype.card_fin]
  change (∏ i, mass p ((Mask.portSet t.1 i, decide (i ∈ t.2.1), t.2.2.1 i, t.2.2.2 i),
    decide (i ∈ S))) = _
  simp only [mass, assignmentMass, hu, hw, decide_eq_true_eq, prod_mul_distrib,
    prod_div_distrib, prod_const, card_univ, count, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- Independent upgrades and activations give exactly the product law
of draws, including the unused hashes at raw and omitted ports. -/
theorem draw_product (f : Fin n → Draw b → ℝ) :
    let u := p * (2:ℝ)^(-60 : ℤ) / 5
    (∑ t : Assignment b n, assignmentMass up t * ∑ S, w.mass S * ∏ i, f i (draw t S i)) =
      ∏ i, ∑ z : Draw b, drawMass u u z * f i z := by
  intro u
  let F (i : Fin n) (z : Trial b) := mass p z * f i (result z)
  have single (i) : (∑ z : Trial b, F i z) = ∑ z : Draw b, drawMass u u z * f i z :=
    single_draw p (f i)
  simp_rw [← single]
  conv_rhs => rw [Fintype.prod_sum F, ← (trials b n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [F, prod_mul_distrib, trials_mass p up w hu hw, trials_result, mul_assoc]

end Noncomputability.Sampling
end
end

/- Noncomputability.SampleTests -/
section
/-! # The three sampling hypotheses on one measured pair of arrays -/

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 4200000

/-- With independent upgrades and activations, the raw and hashed reports
have the product law of Appendix A. The error bound is simultaneous for
the two arrays and the classical conditional entropy test. -/
theorem sampling_tests {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (small : p ≤ 1/(20*(1+17090328))) (even : 2 ∣ b) (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    let u := p * (2:ℝ)^(-60 : ℤ)/5
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1), Mask.ActsBySigns d e A ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (up : Law n (3/5)) (_ : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5),
        let ρ := toState (pureState v hv)
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
          (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
          (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n)), C.Reads ρ E ∧
          R.q = assignmentMass up ∧ R.width = (fun t i => (reportWidth t i : ℝ)) ∧ R.LocalReadout C f ∧
          ∀ (w : Law n p) (_ : ∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p),
            let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
            let Ξ := V + p*(meanFraction p * n * b) - R.mean w R.loss + 246*n
            let q := fun z : Survival.Rows b n × Survival.Rows b n => C.arrayLaw E z.1 z.2
            8*(n : ℝ) ≤ Ξ ∧ Sampling.Tests q u u p ((18*17090328+132)*Ξ) := by
  intro d e u
  obtain ⟨A,act,_,main⟩ := C.realize_readouts p valid hp small even n
  refine ⟨A,act,?_⟩
  intro v hv up hu ρ f
  obtain ⟨B,fb,db,E,R,read,mass,width,reports,link,bounds⟩ := main v hv up
  refine ⟨B,fb,db,E,R,read,mass,width,link,?_⟩
  intro w hw V Ξ q
  obtain ⟨size,ent,_,exposed⟩ := bounds w
  obtain ⟨nonneg,one,left,right⟩ := C.array_marginals p valid v hv E read
  have high : ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann ≤ (18*17090328+132)*Ξ := by
    change 8*(n : ℝ) ≤ Ξ at size
    change 9*(((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann) ≤ 50*17090328*Ξ at ent
    linarith only [size,ent,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨size,nonneg,one,left.trans high,right.trans high,?_⟩
  have eq : R.mean w (fun t S => C.exposed p (R.input t S)) =
      ∑ z : Fin n → Sampling.Draw b, (∏ i, Sampling.drawMass u u (z i)) * Sampling.score q p z := by
    refine Eq.trans ?_ (Sampling.product_tests (assignmentMass up) w.mass (Sampling.draw (b := b))
      (Sampling.drawMass u u) (Sampling.draw_product p up w hu hw) (Sampling.score q p))
    unfold Readouts.mean
    rw [mass]
    refine sum_congr rfl fun t _ => congrArg (assignmentMass up t * ·) ?_
    refine sum_congr rfl fun S _ => congrArg (w.mass S * ·) ?_
    obtain ⟨g,rep,fibers⟩ := reports t S
    exact C.report_score p valid ρ E _ read t S g rep fibers
  have fact : p*(u+u/2)*n*b = p * (meanFraction p * n * b) := by
    change p * meanFraction p * n * b = _
    ring
  rw [← eq, fact]
  exact sub_le_comm.mp exposed

end Noncomputability.Layout.Ports
end

/- Noncomputability.MeasuredArrays -/
section
/-! # Sampling tests and uniqueness of the measured arrays -/

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 4200000

theorem measured_arrays {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (small : p ≤ 1/(20*(1+17090328))) (even : 2 ∣ b) (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    let u := p * (2:ℝ)^(-60 : ℤ)/5
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1), Mask.ActsBySigns d e A ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (up : Law n (3/5)) (_ : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5),
        let ρ := toState (pureState v hv)
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
          (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
          (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n)), C.Reads ρ E ∧
          R.q = assignmentMass up ∧ R.width = (fun t i => (reportWidth t i : ℝ)) ∧ R.LocalReadout C f ∧
          ∀ (w : Law n p) (_ : ∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p),
            let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
            let Ξ := V + p*(meanFraction p * n * b) - R.mean w R.loss + 246*n
            let q := fun z : Survival.Rows b n × Survival.Rows b n => C.arrayLaw E z.1 z.2
            (∀ z, 0 ≤ q z) ∧ (∑ z, q z = 1) ∧
            8*(n : ℝ) ≤ Ξ ∧ Sampling.Tests q u u p ((18*17090328+132)*Ξ) := by
  intro d e u
  obtain ⟨A, act, main⟩ := C.sampling_tests p valid hp small even n
  refine ⟨A, act, ?_⟩
  intro v hv up hu ρ f
  obtain ⟨B, fb, db, E, R, read, mass, width, localRead, bounds⟩ := main v hv up hu
  refine ⟨B, fb, db, E, R, read, mass, width, localRead, ?_⟩
  intro w hw V Ξ q
  obtain ⟨size, tests⟩ := bounds w hw
  exact ⟨tests.1, tests.2.1, size, tests⟩

variable {b n : ℕ} (C : Ports b) (ρ : QIT.State (PortWord b n × PortWord b n))
    (E F : QIT.Ensemble (Survival.Rows b n) (PortWord b n))

/-- Every measurement realization gives the same unnormalized
conditional operators, including on labels of probability zero. -/
theorem read_unique (hE : C.Reads ρ E) (hF : C.Reads ρ F) (x : Survival.Rows b n) :
    (E.probs x : ℝ) • (E.states x).matrix = (F.probs x : ℝ) • (F.states x).matrix := by
  ext i j : 1
  let M (v : Survival.Rows b n) := coeff (ρ.reindex (Equiv.prodComm _ _)).matrix
    (RealPauli.W (payloadMap C.control C.helper n (v,0))) i j
  have fixed (L : ℂ →+ ℝ) (G : QIT.Ensemble (Survival.Rows b n) (PortWord b n)) (h : C.Reads ρ G) :
      L (((G.probs x : ℝ) • (G.states x).matrix) i j) =
        ((∑ v, sign (Survival.parity (v,x)) * (L (M v) : ℂ)) /
          (Fintype.card (Survival.Rows b n) : ℂ)).re := by
    refine payload_inversion (fun z => L (((G.probs z : ℝ) • (G.states z).matrix) i j))
      (fun v => (L (M v) : ℂ)) ?_ x
    intro v
    dsimp only [M]
    rw [C.read_moments ρ G h v, Matrix.sum_apply, map_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : Survival.parity (v,z) = 0 <;> simp [sign, hz]
  have unique (L : ℂ →+ ℝ) := (fixed L E hE).trans (fixed L F hF).symm
  exact Complex.ext (unique Complex.reAddGroupHom) (unique Complex.imAddGroupHom)

theorem array_law_unique (hE : C.Reads ρ E) (hF : C.Reads ρ F) :
    C.arrayLaw E = C.arrayLaw F := by
  funext x y
  have weight : (E.probs x : ℝ) • (E.states x).matrix =
      ∑ _ : Unit, (F.probs x : ℝ) • (F.states x).matrix := by
    simpa using C.read_unique ρ E F hE hF x
  simpa [arrayLaw] using C.outcomes_weighted (fun _ : Unit => F.states x) (E.states x)
    (fun _ => (F.probs x : ℝ)) (E.probs x : ℝ) weight y

end Noncomputability.Layout.Ports
end

/- Noncomputability.BranchSampling -/
section
/-! # Sampling at the exact excess of a provisional channel -/

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5500000

-- This is the sampling argument for a specified pair E,R. Choosing a new
-- pair here would also change the conditional entropy in the excess.
private theorem tests_of_readout {b n : ℕ} {p X : ℝ}
    (C : Ports b) (valid : C.Valid p)
    (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (up : Switching.Law n (3/5)) (act : Switching.Law n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    {B : Type} [Fintype B] [DecidableEq B]
    (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
    (R : Readouts b n (Assignment b n) (Word b) B (Survival.Rows b n))
    (read : C.Reads (toState (pureState v hv)) E) (mass : R.q = assignmentMass up)
    (reports : ∀ t S, ∃ g, Reports E (R.input t S) g ∧ Sampling.ReportFibres t S g)
    (size : 8*(n : ℝ) ≤ X)
    (ent : 9*(((total b*n : ℕ) : ℝ) -
      (toState (pureState v hv)).marginalA.vonNeumann) ≤ 50*17090328*X)
    (exposed : p*(Switching.meanFraction p * n * b) - (18*17090328+132)*X ≤
      R.mean act (fun t S => C.exposed p (R.input t S))) :
    Sampling.Tests (jointLaw C E) (rawRate p) (rawRate p) p ((18*17090328+132)*X) := by
  let ρ := toState (pureState v hv)
  let q := fun z : Survival.Rows b n × Survival.Rows b n => C.arrayLaw E z.1 z.2
  let u := p * (2:ℝ)^(-60 : ℤ)/5
  change Sampling.Tests q u u p ((18*17090328+132)*X)
  obtain ⟨nonneg,one,left,right⟩ := C.array_marginals p valid v hv E read
  have high : ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann ≤ (18*17090328+132)*X := by
    change 9*(((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann) ≤ 50*17090328*X at ent
    linarith only [size,ent,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨nonneg,one,left.trans high,right.trans high,?_⟩
  have eq : R.mean act (fun t S => C.exposed p (R.input t S)) =
      ∑ z : Fin n → Sampling.Draw b, (∏ i, Sampling.drawMass u u (z i)) * Sampling.score q p z := by
    refine Eq.trans ?_ (Sampling.product_tests (assignmentMass up) act.mass (Sampling.draw (b := b))
      (Sampling.drawMass u u) (Sampling.draw_product p up act hu ha) (Sampling.score q p))
    unfold Readouts.mean
    rw [mass]
    refine sum_congr rfl fun t _ => congrArg (assignmentMass up t * ·) ?_
    refine sum_congr rfl fun S _ => congrArg (act.mass S * ·) ?_
    obtain ⟨g,rep,fibres⟩ := reports t S
    exact C.report_score p valid ρ E _ read t S g rep fibres
  have fact : p*(u+u/2)*n*b = p * (Switching.meanFraction p * n * b) := by
    change p * Switching.meanFraction p * n * b = _
    ring
  rw [← eq, fact]
  exact sub_le_comm.mp exposed

/-- The entropy excess is computed from the provisional channel itself.
Every realization of the first measurement gives the same sampling law. -/
theorem branch_sampling {m k Δ b : ℕ} {p F : ℝ}
    (C : Ports b) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (used : r.Uses h)
    (pos : 0 < p) (small : p ≤ 1/(20*(1+17090328)))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (v : Mask.PairRows (total b*r.n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    let ρ := toState (pureState v hv)
    let X := (∑ i, (P.flags.probs i : ℝ) * ((P.branch i).applyState ρ).vonNeumann) -
      BellPlan.preliminaryTotal p b r.n + 246*r.n
    (∃ E, C.Reads ρ E) ∧ 8*(r.n : ℝ) ≤ X ∧
      ∀ E, C.Reads ρ E →
        Sampling.Tests (jointLaw C E) (rawRate p) (rawRate p) p ((18*17090328+132)*X) := by
  intro ρ X
  letI := r.fd
  have hp : p ∈ Set.Ioc (0:ℝ) (1/10) := ⟨pos,small.trans (by norm_num)⟩
  obtain ⟨A,signs,_,raw⟩ := C.raw_hash_array p valid pos.le small r.valid.even r.n
  obtain ⟨B,fb,db,side,realize⟩ :=
    branch_readouts C valid pos.le (small.trans (by norm_num)) r A signs ρ
  obtain ⟨E,R,read,mass,width,same,reports,estimate⟩ := raw v hv up (Word b) B side
  obtain ⟨localRead,step⟩ := realize E R read same reports
  obtain ⟨size,ent,_,exposed⟩ := estimate act localRead
  let f := Mask.switchProfile (widths b) r.n p C.R A ρ
  let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin r.n × Site))
  -- The two averages below use precisely the reports in the sampling estimate.
  have cost : (∑ i, (P.flags.probs i : ℝ) * ((P.branch i).applyState ρ).vonNeumann) =
      BellPlan.preliminaryTotal p b r.n + V + p*(Switching.meanFraction p * r.n * b) -
        R.mean act R.loss := by
    simp only [P.weights]
    rw [conditional_average J valid r h up act sw P used hp adm hs ρ]
    refine Eq.trans ?_ (activation_cost C r.valid.even up act A ρ R mass width)
    refine sum_congr rfl fun t _ => congrArg (assignmentMass up t * ·) ?_
    refine sum_congr rfl fun S _ => congrArg (act.mass S * ·) ?_
    exact (step P t S).symm
  have excess : X = V + p*(Switching.meanFraction p * r.n * b) -
      R.mean act R.loss + 246*r.n := by
    unfold X
    rw [cost]
    ring
  rw [excess]
  refine ⟨⟨E,read⟩,size,?_⟩
  intro E' read'
  have sameLaw : jointLaw C E' = jointLaw C E := by
    funext z
    exact congrFun (congrFun (C.array_law_unique ρ E' E read' read) z.1) z.2
  rw [sameLaw]
  exact tests_of_readout C valid v hv up act hu ha E R read mass reports size ent exposed

end Noncomputability.Layout.Ports
end


