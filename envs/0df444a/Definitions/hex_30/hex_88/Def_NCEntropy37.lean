-- Prove2me | Definitions.hex_30.hex_88.Def_NCEntropy37
-- name    : NCEntropy37
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:20:33.341343+00:00
-- url     : https://prove2.me/theorems/3088f0b9-cf0f-5847-ab02-c4cfbf822a8d
-- title:
--   Combining replacement and comparison costs in the converse
-- statement:
--   Averaging over replacement sites relates the output entropy to the mean rejection rate with a bounded error per site. For sufficiently large scale, the cost of repairing the matching and the other error terms are absorbed by the entropy excess and defect penalties. The same type graph and baseline apply to all blocklengths. The local output matrices also describe the four cases for a Bell pair.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ReplacementEntropy, Noncomputability.ReplacementBlock, Noncomputability.AbsorbCosts, Noncomputability.ReadoutLower.

import Definitions.hex_90.hex_a0.Def_NCEntropy36

/- Noncomputability.ReplacementEntropy -/
section
/-! # Replacement costs one bit of error per site after averaging -/

namespace Noncomputability.Sampling
open Sharing Finset
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem sum_sites {n : ℕ} (w : Fin n → Bool) (r : Fin n → ℝ) :
    (∑ i : ↥(selectedSites w), r i.val) = ∑ i, if w i = true then r i else 0 := by
  rw [← sum_filter]
  exact (sum_subtype (selectedSites w) (fun _ => Iff.rfl) r).symm

private theorem mean_sites {n : ℕ} (p : (Fin n → Bool) → ℝ) (ξ : ℝ)
    (marg : ∀ i, (∑ w, if w i = true then p w else 0) = ξ) (r : Fin n → ℝ) :
    (∑ w, p w * ∑ i : ↥(selectedSites w), r i.val) = ξ * ∑ i, r i := by
  simp_rw [sum_sites, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← marg i,sum_mul]
  simp only [mul_ite, ite_mul, zero_mul, mul_zero]

variable {n W : ℕ} {D Z : Type} [Fintype D] [DecidableEq D]
    [Fintype Z] [DecidableEq Z] (B : (Fin n → Bool) → Type)
    [∀ w, Fintype (B w)] [∀ w, DecidableEq (B w)]

/-- Equation (17). A public flag selects the sites to replace.
The discarded registers and the rejection events may be correlated
with all the registers that remain. The equalities for the entropies
allow reindexing and padding to a common output space. -/
theorem replacement_entropy (E : QIT.Ensemble (Fin n → Bool) Z)
    (ξ τ S₀ : ℝ) (r : Fin n → ℝ) (lo : 0 ≤ ξ) (hi : ξ ≤ 1)
    (scale : ξ * W = τ) (budget : ξ * (1 + QIT.log2 (Fintype.card D)) ≤ 1)
    (law : ∀ w, (E.probs w : ℝ) = ∏ i, if w i = true then ξ else 1 - ξ)
    (old : ∀ w, QIT.State ((↥(selectedSites w) → D) × B w))
    (side : ∀ w, QIT.Ensemble (Finset ↥(selectedSites w)) (B w))
    (new : ∀ w, QIT.State ((↥(selectedSites w) → Word W) × B w))
    (start : ∀ w, (old w).vonNeumann = S₀)
    (finish : ∀ w, (new w).vonNeumann = (E.states w).vonNeumann)
    (before : ∀ w, (side w).averageState = (old w).marginalB)
    (after : ∀ w, (new w).matrix = ∑ R, ((side w).probs R : ℝ) •
      ((freshWords R W).prod ((side w).states R)).matrix)
    (reject : ∀ w, ∀ i : ↥(selectedSites w),
      (∑ R, if i ∈ R then ((side w).probs R : ℝ) else 0) = r i.val) :
    |E.cqState.vonNeumann - S₀ - n * (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ))) -
      τ * ∑ i, r i| ≤ n := by
  let p := fun w => (E.probs w : ℝ)
  let L := 1 + QIT.log2 (Fintype.card D)
  let value := fun w => ∑ i : ↥(selectedSites w), r i.val
  have one : (∑ w, p w) = 1 := by
    simp only [p,← NNReal.coe_sum,E.weights_sum,NNReal.coe_one]
  have point (w) : |(E.states w).vonNeumann - S₀ - W * value w| ≤
      ((selectedSites w).card : ℝ) * L := by
    have count : (∑ R, ((side w).probs R : ℝ) * R.card) = value w := by
      have split (R : Finset ↥(selectedSites w)) :
          ((side w).probs R : ℝ) * R.card =
          ∑ i, if i ∈ R then ((side w).probs R : ℝ) else 0 := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
      simp_rw [split]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => reject w i
    have h := rejection_branch W (old w) (side w) (new w) (before w) (after w)
    rw [finish,start,count,Fintype.card_coe] at h
    exact h
  obtain ⟨marg,fl⟩ := replacement_flags n ξ lo hi p law
  have hits : (∑ w, p w * value w) = ξ * ∑ i, r i := mean_sites p ξ marg r
  have size : (∑ w, p w * ((selectedSites w).card : ℝ)) = ξ * n := by
    simpa only [sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,mul_one]
      using mean_sites p ξ marg (fun _ => (1:ℝ))
  have err :
      |∑ w, p w * ((E.states w).vonNeumann - S₀ - W * value w)| ≤ n := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ w, p w * (((selectedSites w).card : ℝ) * L) := by
        refine sum_le_sum fun w _ => ?_
        have nn : 0 ≤ p w := (E.probs w).property
        rw [abs_mul,abs_of_nonneg nn]
        exact mul_le_mul_of_nonneg_left (point w) nn
      _ ≤ _ := by
        simp_rw [← mul_assoc,← sum_mul,size]
        change ξ * (n:ℝ) * (1 + QIT.log2 (Fintype.card D)) ≤ _
        linarith only [mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) n)]
  have hS : (∑ w, p w * S₀) = S₀ := by rw [← sum_mul,one,one_mul]
  have hW : (∑ w, p w * (W * value w)) = τ * ∑ i, r i := by
    rw [← scale,mul_comm ξ,mul_assoc,← hits,mul_sum]
    exact sum_congr rfl fun w _ => mul_left_comm _ _ _
  simp only [mul_sub,sum_sub_distrib,hS,hW] at err
  rw [QIT.cqState_vonNeumann,fl]
  convert err using 2
  unfold p
  ring

end Noncomputability.Sampling
end

/- Noncomputability.ReplacementBlock -/
section
/-! # Entropy of the replacement block at the mean rejection rate -/

namespace Noncomputability.Sampling
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem ReplacementBlock.bound {m : ℕ} {ξ τ S₀ r S : ℝ}
    (t : ReplacementBlock m ξ τ S₀ r S) :
    |S - S₀ - (m+1:ℝ) * (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ))) -
      τ * (m+1:ℝ) * r| ≤ (m+1:ℝ) := by
  letI := t.instFD
  letI := t.instDD
  letI := t.instFZ
  letI := t.instDZ
  letI := t.instFB
  letI := t.instDB
  have h := replacement_entropy t.B t.E ξ τ S₀ t.rates t.lo t.hi t.scale t.budget t.law
    t.old t.side t.new t.start t.finish t.before t.after t.reject
  rw [← t.entropy, t.sum_rates, ← mul_assoc τ, Nat.cast_add, Nat.cast_one] at h
  exact h

end Noncomputability.Sampling
end

/- Noncomputability.AbsorbCosts -/
section
/-! # Absorption of the four error terms in the entropy estimate -/

namespace Noncomputability.Sampling.Pivot

/-- The signed terms of (20), before using smallness of p. The cycle
deficit D is per site and the missed fixed points F are counted in total. -/
theorem signed_costs (s n k Δ b p a A C J X L D F del fid u h score t w V d r S : ℝ)
    (hb : 0 ≤ b) (len : n = s*k) (width : b*p^40 = 2)
    (start : s*u + X - 246*n - d ≤ t)
    (delete : d ≤ s*b*del - (a*p^7*b/(2*k^2))*L + (2*A*p*X + 4*n))
    (out : t - w ≤ b*V + (2*Δ*p^10 + 2*p^30)*b*L + J*(n+p^6*X) +
      4*Δ*n + 4*A*p^28*X - b*p^30/12*F)
    (broken : V ≤ s*fid - s/4*p^30*D + n*Δ^4*p^40)
    (reject : b*p^31*s*(1-score) - b*p^31*(s*C*D + F) - 4*A*p^29*X ≤ b*p^31*s*r)
    (replace : |S - w - s*h - b*p^31*s*r| ≤ s) :
    s * (u + h - b*(del + fid) + b*p^31*(1-score) -
      (1 + k*(250 + 2*Δ^4 + J + 4*Δ))) +
      (1 - (2*A*p + J*p^6 + 4*A*p^28 + 4*A*p^29))*X +
      (a*p^7/(2*k^2) - (2*Δ*p^10 + 2*p^30))*b*L +
      (1/4 - C*p)*(s*b*p^30*D) + (1/12 - p)*(b*p^30*F) ≤ S := by
  have lower := (abs_le.mp replace).1
  subst n
  linear_combination start + delete + out + b*broken + reject + lower + (s*k*Δ^4)*width

/-- The cost comparisons absorb the excess, mismatches, broken cycles
and missed fixed points uniformly in the number of sites. -/
theorem absorb_costs (s n k Δ b p a A C J X L D F del fid u h score t w V d r S : ℝ)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hp : 0 < p) (hX : 0 ≤ X)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (len : n = s*k) (width : b*p^40 = 2)
    (ex : 2*A*p + J*p^6 + 4*A*p^28 + 4*A*p^29 ≤ 1)
    (mism : 2*Δ*p^10 + 2*p^30 ≤ a*p^7/(2*k^2))
    (defect : C*p ≤ 1/4) (miss : p ≤ 1/12)
    (start : s*u + X - 246*n - d ≤ t)
    (delete : d ≤ s*b*del - (a*p^7*b/(2*k^2))*L + (2*A*p*X + 4*n))
    (out : t - w ≤ b*V + (2*Δ*p^10 + 2*p^30)*b*L + J*(n+p^6*X) +
      4*Δ*n + 4*A*p^28*X - b*p^30/12*F)
    (broken : V ≤ s*fid - s/4*p^30*D + n*Δ^4*p^40)
    (reject : b*p^31*s*(1-score) - b*p^31*(s*C*D + F) - 4*A*p^29*X ≤ b*p^31*s*r)
    (replace : |S - w - s*h - b*p^31*s*r| ≤ s) :
    s * (u + h - b*(del + fid) + b*p^31*(1-score) -
      (1 + k*(250 + 2*Δ^4 + J + 4*Δ))) ≤ S := by
  refine le_trans ?_ (signed_costs s n k Δ b p a A C J X L D F del fid u h score t w V d r S
    hb len width start delete out broken reject replace)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr miss) (by positivity))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr defect) (by positivity))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg (sub_nonneg.mpr mism) hb) hL)
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ex) hX)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReadoutLower -/
section
/-! # A single repair for the entire converse -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- Exact nominations plus validity determine the local arrow rule. -/
theorem Test.local_of_exact {D : Type} [Fintype D] {b n Δ : ℕ}
    (T : Test D b n Δ) {q κ : ℝ} (v : T.Valid q κ) {G : Edges n}
    (x : T.ExactArrows G q) : T.LocalArrows := by
  refine ⟨G,fun t e => ⟨fun he => ⟨((x.rule t.2 e).mp he).1,v.executed t e he⟩,?_⟩⟩
  rintro ⟨he,hij⟩
  exact (x.rule t.2 e).mpr ⟨he,hij.2.2⟩

/-- The lower half of (21) on one input. The same repair enters the
comparison loss and the rejection test. The proof never conditions a
quantum state on a hypothetical measurement of the full arrays. -/
theorem ReadoutBlock.lower {L : PermutationTest} {m k Δ b : ℕ} {p u F ξ S : ℝ}
    (r : ReadoutBlock L m k Δ b p u F ξ S) (h : SmallCosts L k Δ p)
    (width : (b:ℝ)*p^40 = 2) :
    (m+1:ℝ) * (baseline k b p u F ξ + b*p^31*(1-L.blockScore m) - lowerError k Δ) ≤ S := by
  letI := r.fd
  letI := r.dd
  letI := r.fd₀
  letI := r.fa
  letI := r.da
  letI := r.fb
  letI := r.db
  letI := r.fi
  letI := r.di
  let μ := law r.T.base (fun d => (r.T.X d,r.T.Y d))
  let K := matchingConstant*r.X/p^2
  let V := Repair.repSet L r.reps
  have pos : ∀ z, 0 ≤ μ z := r.tests.1
  have one : ∑ z, μ z = 1 := r.tests.2.1
  have hx : 0 ≤ r.X := (show 0 ≤ 8*(r.n:ℝ) by positivity).trans r.size
  have ha : 0 ≤ matchingConstant := by unfold matchingConstant; positivity
  have cost : K*p^2 ≤ matchingConstant*r.X :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 h.pos.ne')).le
  -- Choose the matching only after fixing the array law.
  obtain ⟨matched,deficit⟩ := r.T.sample_cost r.valid.even h.pos h.sample r.size r.tests
  obtain ⟨π,σ,routes,fix,extra⟩ := reliable_repair μ pos K (4*K) matched r.e
  have positive := extra V
  have del := quantum_deletion μ pos one r.valid.even r.e p r.X h.pos h.unit π
    r.δ r.measure r.deletion routes
  -- The channel on the label register prepares the two new strings.
  obtain ⟨app⟩ := r.T.prepared r.e V r.P r.label r.live r.weights
  rw [r.kept] at app
  have out := r.T.output_bound h.pos h.localRate h.unit width ha hx r.valid
    (r.T.local_of_exact r.valid r.ordinary) r.binary π K routes cost deficit
    r.e V r.checks (meanFraction r.U.p) (meanFraction r.U.r) r.γ r.left r.right
    r.rate r.bias σ fix positive r.ρ r.Φ r.joint r.P r.coins _ app
  have broken := r.T.mean_broken r.U h.pos h.unit r.valid r.single r.R r.cycles
    r.H r.types r.outdeg r.indeg r.e r.G r.copies r.ordinary r.reference
    r.left r.right r.first h.cycles μ pos one σ
  rw [r.identity] at broken
  have reject := Repair.weighted_rejection L r.reps r.R r.covers μ pos one σ
    (agrees r.e) p h.pos b matchingConstant K r.X cost positive
  have len : (r.n:ℝ) = (m+1:ℝ)*k := by
    have eq : r.n = (m+1)*k := by
      simpa [Repair.Port,PermutationTest.Site,Fintype.card_prod] using
        (Fintype.card_congr r.e).symm
    exact_mod_cast eq
  -- The false negatives are counted over the entire block. The defect
  -- is already normalized by the number of sites.
  exact absorb_costs (m+1) r.n k Δ b p (rawRate p) matchingConstant
    (∑ i, 17 * ((L.words i).length : ℝ)) (comparisonConstant Δ matchingConstant)
    r.X (∑ z, μ z * Repair.mismatches (typedRule r.e π z))
    (∑ z, μ z * r.R.defect (σ z))
    (∑ z, μ z * (Repair.extra V (Repair.fixed (σ z)) (agrees r.e z)).card)
    (deletionMean k p) F u (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ))) (L.blockScore m)
    r.ρ.vonNeumann _ _ (quantumLoss p r.δ) _ S
    (by positivity) (Nat.cast_nonneg b) h.pos hx
    (sum_nonneg fun z _ => mul_nonneg (pos z) (Nat.cast_nonneg _))
    (sum_nonneg fun z _ => mul_nonneg (pos z) (r.R.defect_nonneg _))
    (sum_nonneg fun z _ => mul_nonneg (pos z) (Nat.cast_nonneg _))
    len width h.excess h.mismatch h.defect h.missed r.start.le del out broken reject r.final.bound

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BranchConverse -/
section
/-! # The provisional converse from the replacement branches alone -/

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open Sampling.Pivot Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5500000

private theorem cancel_excess (a b c : ℝ) : a + (b - a + c) - c ≤ b := by
  linarith

/-- The provisional channel is fixed before the input. The replacement
calculation may use any realization of the measured array law. -/
theorem branch_block {m k Δ b : ℕ} {p F : ℝ} {L : PermutationTest}
    (C : Ports b) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (used : r.Uses h)
    (G : OfferGraph k Δ) (edges : r.H = G.H) (checked : r.V = G.S)
    (pos : 0 < p) (small : p ≤ 1/(20*(1+17090328)))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (g : Fin L.generators → Fin k) (reps : Fin L.queries → Option (Fin k))
    (covers : r.R.Covers L g reps) (sites : r.V = Repair.repSet L reps)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (v : Mask.PairRows (total b*r.n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (E : QIT.Ensemble (Survival.Rows b r.n) (PortWord b r.n))
    (read : C.Reads (toState (pureState v hv)) E)
    {nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K} {one : ∑ K : Keeps r.n, keepMass p K = 1}
    {ξ S : ℝ}
    (replace : Nonempty (Sampling.ReplacementBlock m ξ (b*p^31)
      (comparisonEntropy r (P.channel.applyState (toState (pureState v hv))) nn one)
      (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) S)) :
    Nonempty (ReadoutBlock L m k Δ b p (initialValue r h up act sw) F ξ S) := by
  let ρ := toState (pureState v hv)
  let X := (∑ i, (P.flags.probs i : ℝ) * ((P.branch i).applyState ρ).vonNeumann) -
    BellPlan.preliminaryTotal p b r.n + 246*r.n
  have hp : p ∈ Set.Ioc (0:ℝ) (1/10) := ⟨pos,small.trans (by norm_num)⟩
  obtain ⟨_,size,tests⟩ :=
    C.branch_sampling valid r h used pos small adm up act sw hu ha hs J P v hv
  have post := provisional_fine J valid r h up act sw P
  have value := provisional_cost J valid r h up act sw P used hp adm
  obtain ⟨replacement⟩ := replace
  have result : Nonempty (ReportRun L r reps (jointLaw C E) X (initialValue r h up act sw) ξ S) := by
    refine run_of_gates (L := L) J r G h used edges checked reps hp adm up act sw hu ha hs
      P.flags (ReportDraw.chosen C valid) initialCoins post P.branch P.build ρ E read value ?_ ?_
    · exact cancel_excess _ _ _
    · intro nn' one'
      rw [← P.output]
      exact replacement
  obtain ⟨run⟩ := result
  exact readout_of_run (L := L) r h used hp adm g reps covers sites size (tests E read) run

/-- The lower bound applies to every joint pure input, including inputs
entangled across the uses of the channel. -/
theorem branch_converse {m k Δ b : ℕ} {p F : ℝ} {L : PermutationTest}
    (C : Ports b) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (used : r.Uses h)
    (G : OfferGraph k Δ) (edges : r.H = G.H) (checked : r.V = G.S)
    (small : SmallCosts L k Δ p) (width : (b:ℝ)*p^40 = 2)
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (g : Fin L.generators → Fin k) (reps : Fin L.queries → Option (Fin k))
    (covers : r.R.Covers L g reps) (sites : r.V = Repair.repSet L reps)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (v : Mask.PairRows (total b*r.n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (E : QIT.Ensemble (Survival.Rows b r.n) (PortWord b r.n))
    (read : C.Reads (toState (pureState v hv)) E)
    {nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K} {one : ∑ K : Keeps r.n, keepMass p K = 1}
    {ξ S : ℝ}
    (replace : Nonempty (Sampling.ReplacementBlock m ξ (b*p^31)
      (comparisonEntropy r (P.channel.applyState (toState (pureState v hv))) nn one)
      (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) S)) :
    (m+1:ℝ) * (baseline k b p (initialValue r h up act sw) F ξ +
      b*p^31*(1-L.blockScore m) - lowerError k Δ) ≤ S := by
  obtain ⟨block⟩ := C.branch_block (L := L) valid r h used G edges checked small.pos small.sample
    adm g reps covers sites up act sw hu ha hs J P v hv E read (nn := nn) (one := one) replace
  exact block.lower small width

end Noncomputability.Layout.Ports
end

/- Noncomputability.FullMassBits -/
section
/-! # The entropy lost in the compression of a full draw -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

private theorem law_total {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (f : X → Y) (hp : ∑ x, p x = 1) : ∑ y, law p f y = 1 := by
  unfold law
  rw [sum_comm]
  simpa using hp

private theorem right_total {X Y : Type} [Fintype X] [Fintype Y]
    (p : X → ℝ) (q : Y → ℝ) (hp : ∑ x, p x = 1)
    (both : ∑ z : X × Y, p z.1 * q z.2 = 1) : ∑ y, q y = 1 := by
  simpa only [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, hp, one_mul] using both

-- An independent factor carried through the record contributes equally
-- to both entropies. The two changes of coordinates may be different.
private theorem compression_bits {Ω X Y U V : Type}
    [Fintype Ω] [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
    (w : Ω → ℝ) (hw : ∑ a, w a = 1) (e : Ω ≃ X × Y)
    (p : X → ℝ) (hp : ∑ x, p x = 1) (q : Y → ℝ)
    (split : ∀ a, w a = p (e a).1 * q (e a).2)
    (f : X → U) (j : U × Y ≃ V) :
    bits w = bits (law w (fun a => j (f (e a).1, (e a).2))) +
      (bits p - bits (law p f)) := by
  have push : law w e = fun z => p z.1 * q z.2 := by
    funext z
    rw [law, sum_eq_single_of_mem (e.symm z) (mem_univ _)]
    · rw [split, e.apply_symm_apply, if_pos rfl]
    · intro a _ h
      exact if_neg (fun eq => h (e.injective (eq.trans (e.apply_symm_apply _).symm)))
  have total := law_total w e hw
  rw [push] at total
  have hq := right_total p q hp total
  have input := injective_bits w e e.injective
  rw [push, product_bits p q hp hq] at input
  have qid : law q id = q := by
    funext y
    simp [law]
  let turn := fun z : X × Y => (f z.1, id z.2)
  have output : bits (law w (fun a => j (turn (e a)))) = bits (law p f) + bits q := by
    rw [← law_then w e (fun z => j (turn z)), ← law_then (law w e) turn j,
      injective_bits _ j j.injective, push]
    unfold turn
    rw [pair_push p q f id, qid, product_bits _ q (law_total p f hp) hq]
  change bits w = bits (law w (fun a => j (turn (e a)))) + _
  rw [output, ← input]
  ring

/-- The decision arrays, second table, survival sets and check coins are
recoverable from the compressed record. The only loss comes from replacing
the original mask draw by the two mode arrays and the first hash table. -/
theorem full_mass_bits {b m k Δ : ℕ} {p F : ℝ}
    (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    bits (fullMass r h up act sw) = (m+1:ℝ) * flagCost b g p +
      (bits (BellDraw.mass up act sw : BellDraw b r.n → ℝ) -
        bits (law (BellDraw.mass up act sw)
          (fun ω : BellDraw b r.n => ((modeX ω,modeY ω),ω.1.2.2.2)))) := by
  let D := Fin r.n → Decision r.n
  let H := Fin r.n → Hash b
  let M := Fin r.n → Mode
  let Y := ((D × D) × H) × Coins m k
  let e : FullDraw m k b r.n ≃ BellDraw b r.n × Y := Equiv.prodAssoc _ _ _
  let f := fun ω : BellDraw b r.n => ((modeX ω,modeY ω),ω.1.2.2.2)
  let q (y : Y) :=
    (decisionArray (rawRate p) (p^3) r.markRate (h.rate (p^5)) y.1.1.1 *
      decisionArray p (p^3) r.markRate (fun j i => h.rate (p^5) i j) y.1.1.2) *
      (Fintype.card H : ℝ)⁻¹ * coinMass r.V r.γ y.2
  have split (a : FullDraw m k b r.n) :
      fullMass r h up act sw a = BellDraw.mass up act sw (e a).1 * q (e a).2 := by
    change _ = BellDraw.mass up act sw a.1.1 * q (a.1.2,a.2)
    simp only [fullMass, detailMass, experimentMass, unpack, q, H, mul_assoc]
  -- Regroup the two tuples of choices into rows, then separate their survival bits.
  let raw : ((M × M) × H) × Y ≃ (Parts b r.n × Parts b r.n) × Coins m k :=
    { toFun := fun w =>
        (((w.1.1.1,w.1.2,w.2.1.1.1),(w.1.1.2,w.2.1.2,w.2.1.1.2)),w.2.2)
      invFun := fun z =>
        (((z.1.1.1,z.1.2.1),z.1.1.2.1),((z.1.1.2.2,z.1.2.2.2),z.1.2.2.1),z.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let row := Equiv.ofBijective _ (formRow_bijective b r.n)
  let R := Seeds b r.n × Masks r.n
  let join : (R × R) × Coins m k ≃ Keeps r.n × Tape m k b r.n :=
    { toFun := fun z => ((z.1.1.2,z.1.2.2),z.1.1.1,z.1.2.1,z.2)
      invFun := fun w => (((w.2.1,w.1.1),(w.2.2.1,w.1.2)),w.2.2.2)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let j := (raw.trans ((row.prodCongr row).prodCongr (Equiv.refl _))).trans join
  have total := (full_probability r h uses up act sw hp adm).2
  have record : bits (fullMass r h up act sw) =
      bits (law (fullMass r h up act sw) compress) +
        (bits (BellDraw.mass up act sw : BellDraw b r.n → ℝ) -
          bits (law (BellDraw.mass up act sw) f)) :=
    compression_bits _ total e _ (BellDraw.probability up act sw b).2 q split f j
  have projected := compress_law r h up act sw hu ha hs
  have norm := law_total _ compress total
  rw [projected] at record norm
  have keep := (keep_valid r.n p ⟨hp.1.le,hp.2.trans (by norm_num)⟩).2
  have tape := right_total _ _ keep norm
  rw [product_bits _ _ keep tape, add_comm (bits (keepMass p : Keeps r.n → ℝ)),
    (one_use_flags r g h uses edges sites).2] at record
  exact record

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.DrawLoss -/
section
/-! # Entropy lost by the report tape at every blocklength -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Graph Switching BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private def indicators (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

private def zip {A B X Y : Type} {n : ℕ} (e : A ≃ (Fin n → X)) (f : B ≃ (Fin n → Y)) :
    A × B ≃ (Fin n → X × Y) :=
  (e.prodCongr f).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

private noncomputable def trials (b n : ℕ) : BellDraw b n ≃ (Fin n → PortTrial b) :=
  zip (zip (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Graph.Site) n))
    (zip (indicators n) (zip (Equiv.refl _) (Equiv.refl _))))
    (zip (indicators n) (indicators n))

private theorem trial_report {b n : ℕ} (ω : BellDraw b n) (i : Fin n) :
    portTrialReport (trials b n ω i) =
      ((modeX ω i,modeY ω i),ω.1.2.2.2 i) := by
  rcases ω with ⟨t,S,T⟩
  have empty : Mask.portSet t.1 i = ∅ ↔ ∀ j, (i,j) ∉ t.1 := by
    simp only [eq_empty_iff_forall_notMem, Mask.mem_portSet]
  change portTrialReport ((Mask.portSet t.1 i, decide (i ∈ t.2.1), t.2.2.1 i, t.2.2.2 i),
    decide (i ∈ S), decide (i ∈ T)) = _
  simp only [portTrialReport, modeX, mask, firstMask, report, modeY, secondWidth,
    initialSecond, switches, Mask.mem_portSet, draw, assigned, mem_filter, mem_univ,
    true_and, and_true, decide_eq_true_eq, decide_eq_false_iff_not, empty]
  rfl

private theorem trial_total (b : ℕ) (p : ℝ) :
    ∑ z : PortTrial b, portTrialMass p z = 1 := by
  let _ := hash_nonempty b
  simp only [portTrialMass, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
    if_true, if_false, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Only independent public choices are discarded by the tape. -/
theorem draw_loss_linear (b : ℕ) {n : ℕ} {p : ℝ}
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    bits (BellDraw.mass up act sw : BellDraw b n → ℝ) -
      bits (law (BellDraw.mass up act sw) (fun ω : BellDraw b n =>
        ((BellDraw.modeX ω,BellDraw.modeY ω),ω.1.2.2.2))) =
      (n : ℝ) * drawLoss b p := by
  let α : PortTrial b → ℝ := portTrialMass p
  let γ := law α portTrialReport
  let μ : BellDraw b n → ℝ := BellDraw.mass up act sw
  let f (ω : BellDraw b n) := ((modeX ω,modeY ω),ω.1.2.2.2)
  let E : ((Fin n → Mode) × (Fin n → Mode)) × (Fin n → Hash b) ≃
      (Fin n → (Mode × Mode) × Hash b) :=
    zip (zip (Equiv.refl _) (Equiv.refl _)) (Equiv.refl _)
  have factor (ω : BellDraw b n) : μ ω = ∏ i, α (trials b n ω i) := by
    rcases ω with ⟨t,S,T⟩
    have count : Fintype.card (Finset (Fin n × Graph.Site)) =
        Fintype.card (Finset Graph.Site) ^ n := by
      rw [Fintype.card_congr (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Graph.Site) n)),
        Fintype.card_fun, Fintype.card_fin]
    change μ (t,S,T) = ∏ i, α ((Mask.portSet t.1 i, decide (i ∈ t.2.1), t.2.2.1 i, t.2.2.2 i),
      decide (i ∈ S), decide (i ∈ T))
    simp only [μ, BellDraw.mass, assignmentMass, α, portTrialMass, hu, ha, hs, decide_eq_true_eq,
      prod_mul_distrib, prod_div_distrib, prod_const, card_univ, count, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have one : ∑ y, γ y = 1 := by
    unfold γ law
    rw [sum_comm]
    simpa using trial_total b p
  have first : bits μ = (n:ℝ) * bits α := by
    refine Eq.trans ?_ ((indexed_bits (fun _ : Fin n => α) (fun _ => trial_total b p)).trans
      (by simp))
    unfold bits
    rw [← (trials b n).sum_comp (fun z => QIT.xlog2 (∏ i, α (z i)))]
    simp only [factor]
  have second : bits (law μ f) = (n:ℝ) * bits γ := by
    have lawE : law μ (fun ω => E (f ω)) = fun y => ∏ i, γ (y i) := by
      rw [← array_push (fun _ : Fin n => α) (fun _ => portTrialReport)]
      funext y
      unfold law
      rw [← (trials b n).sum_comp (fun z =>
        if (fun i => portTrialReport (z i)) = y then ∏ i, α (z i) else 0)]
      exact sum_congr rfl fun ω _ => by simp only [factor, trial_report]; rfl
    rw [← injective_bits (law μ f) E E.injective, law_then, lawE]
    exact (indexed_bits (fun _ : Fin n => γ) (fun _ => one)).trans (by simp)
  change bits μ - bits (law μ f) = (n:ℝ) * (bits α - bits γ)
  rw [first, second, mul_sub]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.StageValue -/
section
/-! # One initial entropy value for every blocklength -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Switching Finset PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

/-- The entire cost per use, including the choices forgotten by the tape,
depends only on the single-use graph, the width and the probability. -/
theorem stage_value {b m k Δ : ℕ} {p F : ℝ}
    (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    initialValue r h up act sw = stageValue b g p := by
  have length : r.n = (m+1)*k := by
    simpa [Repair.Port, Site] using (Fintype.card_congr r.e).symm
  rw [initialValue, full_mass_bits r g h uses edges sites hp adm up act sw hu ha hs,
    draw_loss_linear b up act sw hu ha hs, stageValue, extra_bits, extra_bits]
  rw [div_eq_iff (by positivity : (m+1:ℝ) ≠ 0)]
  simp only [BellPlan.preliminaryTotal, length, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ProvisionalStages -/
section
/-! # A single type graph and baseline for the provisional converse -/

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 7500000

/-- Choose the type graph before the width and switch probability, and
both entropy parameters before the length or permutation assignment.
The provisional implementation is chosen before the joint input. -/
theorem provisional_stages (L : PermutationTest) :
    ∃ (k : ℕ) (G : OfferGraph k k) (reps : Fin L.queries → Option (Fin k)),
      0 < k ∧ G.S = Repair.repSet L reps ∧
      G.S.card = (Repair.repSet L (Canonical.representatives L)).card ∧
      ∀ (b : ℕ) (p : ℝ), 2 ∣ b → 0 < p → p ≤ 1/(20*(1+17090328)) →
        (k:ℝ) * p^5 ≤ rawRate p / 2 →
      ∃ F : ℝ, ∀ (C : Ports b) (valid : C.Valid p), ∃ J : Gates C,
      ∀ (m : ℕ) (σ : Canonical.Vertex L → Perm m),
        (Canonical.network L).D₂ σ = 0 → (Canonical.network L).D₃ σ = 0 →
      ∃ (r : BellPlan m k k b p F) (h : OfferGraph r.n k)
        (up : Switching.Law r.n (3/5)) (act : Switching.Law r.n p)
        (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K)
        (one : ∑ K : Keeps r.n, keepMass p K = 1),
        r.Uses h ∧ r.H = G.H ∧ r.V = G.S ∧
        (∀ d, Repair.pairRejection L reps r.σ d =
          Repair.pairRejection L (Canonical.representatives L) σ d) ∧
        (∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5) ∧
        (∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
        initialValue r h up act act = stageValue b G p ∧
        Nonempty (Provisional J valid r h up act act) ∧
        ∀ (P : Provisional J valid r h up act act)
          (v : Mask.PairRows (total b*r.n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
          let ρ := toState (pureState v hv)
          (∃ E, C.Reads ρ E) ∧
          ∀ E, C.Reads ρ E → ∀ ξ S : ℝ,
          Nonempty (Sampling.ReplacementBlock m ξ (b*p^31)
            (comparisonEntropy r (P.channel.applyState ρ) nn one)
            (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) S) →
          Nonempty (ReadoutBlock L m k k b p (stageValue b G p) F ξ S) := by
  obtain ⟨k,f,g,hk,_,_,_,covers,cycles,card,compat⟩ := Canonical.numbered_types L
  let R := (Canonical.network L).relabel f
  let reps := Option.map f ∘ Canonical.representatives L
  let H : Finset (Fin k × Fin k) := univ.filter fun z => R.Arrow z.1 z.2
  have types (i j) : (i,j) ∈ H ↔ R.Arrow i j := by simp [H]
  let G : OfferGraph k k :=
    { H := H, S := Repair.repSet L reps
      apart := fun i _ e => cycles.loopless i ((types i i).mp e)
      outdeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le
      indeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le }
  refine ⟨k,G,reps,hk,rfl,card,?_⟩
  intro b p even pos small adm
  have hp : p ∈ Set.Ioc (0:ℝ) (1/10) := ⟨pos,small.trans (by norm_num)⟩
  have unit : p ≤ 1 := hp.2.trans (by norm_num)
  obtain ⟨F,plan⟩ := plans_from_graph G R cycles types even hp adm
  refine ⟨F,?_⟩
  intro C valid
  obtain ⟨J⟩ := gates_exist C even
  refine ⟨J,?_⟩
  intro m σ pair triple
  obtain ⟨r,h,rel,edges,sites,perm,used⟩ := plan m (σ ∘ g)
    ((compat m σ 1).1.trans pair) ((compat m σ 1).2.1.trans triple)
  obtain ⟨up,hu⟩ := independent_law r.n (3/5) (by norm_num) (by norm_num)
  obtain ⟨act,ha⟩ := independent_law r.n p pos.le unit
  obtain ⟨nn,one⟩ := keep_valid r.n p ⟨pos.le,unit⟩
  have value := stage_value r G h used edges sites hp adm up act act hu ha ha
  refine ⟨r,h,up,act,nn,one,used,edges,sites,?_,hu,ha,value,
    provisional_exists J valid r h up act act used hp adm,?_⟩
  · intro d
    rw [perm]
    exact (compat m σ d).2.2
  intro P v hv ρ
  refine ⟨(C.branch_sampling valid r h used pos small adm up act act hu ha ha J P v hv).1,?_⟩
  intro E read ξ S replace
  rw [← value]
  exact C.branch_block valid r h used G edges sites pos small adm (f ∘ Canonical.generator L)
    reps (by rw [rel]; exact covers) sites up act act hu ha ha J P v hv E read
    (nn := nn) (one := one) replace

end Noncomputability.Layout.Ports
end

/- Noncomputability.ResampleRowsModel -/
section
/-! # Resampling a chosen set of rows -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Survival Finset

variable {n b : ℕ} (I : Masks n)

/-- Pull out the selected coordinates in the order used by the sampling experiment. -/
abbrev pickRows (x : Rows b n) : Rows b I.card := tuple I x

/-- Replace the selected coordinates, leaving the other rows unchanged. -/
def fillRows (x : Rows b n) (u : Rows b I.card) : Rows b n :=
  fun i => if hi : i ∈ I then u (I.equivFin ⟨i,hi⟩) else x i

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.PortObservationModel -/
section
/-! # Separating actual classical observations from auxiliary Bell labels -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b Δ : ℕ} {p F : ℝ}

namespace BellChoice

/-- The classical record entering the comparison channel. A retained
first payload stays in the quantum register and has no classical entry. -/
def observed (a : BellChoice b n) (π : Equiv.Perm (Fin n)) (x : Rows b n) :=
  copyReports π (BellDraw.report a.draw) (BellDraw.secondWidth a.draw) a.table x

def passive (a : BellChoice b n) (x : Rows b n) : Rows b n :=
  fun i => if .inr () ∈ BellDraw.mask a.draw i then x i else 0

def carries (a : BellChoice b n) (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  .inr () ∈ BellDraw.mask a.draw i ∧ π i ∈ BellDraw.switches a.draw

/-- At a switch the residual state itself records the full word. -/
def sector (a : BellChoice b n) (π : Equiv.Perm (Fin n)) (x : Rows b n) : Rows b n :=
  fun i => if a.carries π i then x i else 0

end BellChoice

namespace PortRule

/-- Move the selected full words to a separate register. Keep the
original padding and half-word entries. -/
def splitRecord (I : Masks n) (z : FinalRecord b n) : FinalRecord b n × Rows b I.card :=
  ((z.1, (fun i => (if i ∈ I then 0 else (z.2.1 i).1, (z.2.1 i).2)), z.2.2),
   pickRows I (full z.2).1)

def exportLabel (I : Masks n) (s : Rows b n) (z : FinalRecord b n) :=
  splitRecord I (shiftOut s z)

end PortRule

def BellPlan.physicalRecord (r : BellPlan m k Δ b p F) (a : BellChoice b r.n)
    (c : Coins m k) (x : Rows b r.n) :=
  (r.rule a.flag c).finish (a.observed r.π x)

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ProcessedModel -/
section
/-! # Raw observations and retained registers before comparison -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open scoped Matrix Kronecker

abbrev BellMemory (b n : ℕ) := Fin n → Mask.PairRows (Graph.total b) 1

/-- The input blocks of the comparison channel, together with the embedding
of its output in the register shared by all public branches. There is no
constraint on off-diagonal blocks or on the dependence of R on isolated
words beyond its prescribed marginal. -/
def BellPlan.BeforeComparison {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (a : BellChoice b r.n) (c : Coins m k) (D : Residual b r.n)
    {Z : Type} [Fintype Z] [DecidableEq Z] (ω : QIT.State Z) : Prop :=
  let C := BellDraw.Side r.π a.draw
  let B := BellMemory b r.n
  ∃ (ρ : QIT.State (PortReports b r.n × C × B)) (R : Rows b r.n → QIT.State (C × B))
    (M : Matrix Z (Strings m k b × FinalRecord b r.n × C × B) ℂ),
    (∀ x, (R x).marginalB = D x) ∧
    (∀ i, ReferencePurity.block ρ.matrix i i =
      ∑ x, if a.observed r.π x = i then (Fintype.card (Rows b r.n) : ℝ)⁻¹ • (R x).matrix else 0) ∧
    Mᴴ * M = 1 ∧ ω.matrix = M * ((r.rule a.flag c).run ρ).matrix * Mᴴ


end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.SideProductModel -/
section
/-! # Coordinates of ordinary spectator outputs -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Finset

/-- The selected coordinates are numbered by the same equivalence used for row samples. -/
def sideAt {n : ℕ} {A : Type} [Zero A] (I : Masks n) (u : Fin I.card → A) (t : Fin n) : A :=
  if ht : t ∈ I then u (I.equivFin ⟨t,ht⟩) else 0

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.PairEntryModel -/
section
/-! # Entries of the four local Bell outputs -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw


variable {b : ℕ} (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Bool → QIT.Channel (Rows (total b) 1) (PortData b))
    (χ : QIT.State (Rows (total b) 1))
    (S : Finset Site) (R : Mask.Flag (widths b)) (r : Option Bool) (s : Bool)

/-- The diagonal blocks of the local classical reports. The ordinary
activated partner occupies one spectator coordinate. Unused residual
registers contain χ. No auxiliary word is present in these entries. -/
def pairEntry (a c : PortData b) (u v : Word (total b)) (i j : Mask.PairRows (total b) 1) : ℂ :=
  let X := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) S) (Mask.erase (widths b) R)
  let Y := Mask.maskedBell (widths b) U V' (Mask.forget (widths b) univ) (Mask.erase (widths b) R)
  match r, s with
  | none, false => if (a,c) = (0,0) then X.matrix i j else 0
  | none, true =>
    let σ := ((Φ.prod (QIT.Channel.idChannel _)).applyState X).reindex
      (Equiv.prodAssoc (Word b) (Rows (total b) 1) (Rows (total b) 1))
    if a = 0 ∧ c.2 = 0 then σ.matrix (c.1,i) (c.1,j) else 0
  | some t, false =>
    if c = 0 then (singleOutcome (Ψ t) Y).matrix (a,fun _ => u) (a,fun _ => v) *
      (χ.prod χ).matrix i j else 0
  | some t, true =>
    if c.2 = 0 then (jointOutcome Φ (Ψ t) Y).matrix ((a,c.1),i.1) ((a,c.1),j.1) *
      χ.matrix i.2 j.2 else 0


end Noncomputability.Graph
end
end

/- Noncomputability.TensorBranchModel -/
section
/-! # The comparison channel on a tensor of local Bell outputs -/

noncomputable section
namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw

variable {b : ℕ}
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

/-- Entrywise tensor identity in the original port order. It involves only
the local operations, the comparison channel and output padding. -/
def TensorBranch (a : BellChoice b r.n) (c : Coins m k)
    {Z : Type} [Fintype Z] [DecidableEq Z] (ω : QIT.State Z) : Prop :=
  let I := BellDraw.spectators r.π a.draw
  let C := BellDraw.Side r.π a.draw
  let B := BellMemory b r.n
  ∃ (ρ : QIT.State (PortReports b r.n × C × B))
    (M : Matrix Z (Strings m k b × FinalRecord b r.n × C × B) ℂ),
    (∀ (z : PortReports b r.n) (u v : C × B), ρ.matrix (z,u) (z,v) =
      ∏ t, pairEntry U V' Φ (Ψ (a.table.1 t)) χ
        (BellDraw.mask a.draw t) (a.second (r.π t)) (BellDraw.report a.draw t)
        (decide (r.π t ∈ BellDraw.switches a.draw)) (z.1 t) (z.2 (r.π t))
        (sideAt I u.1 t) (sideAt I v.1 t) (u.2 t) (v.2 t)) ∧
    Mᴴ * M = 1 ∧ ω.matrix = M * ((r.rule a.flag c).run ρ).matrix * Mᴴ


end Noncomputability.Graph
end
end

/- Noncomputability.SpectatorPackingModel -/
section
/-! # Residual entries in the two original port registers -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b n : ℕ} {p F : ℝ} {C : Ports b}

/-- Order the residuals as second output, first output. For an activated
first port with an ordinary partner, the former carries the unobserved
spectator and the latter holds the pure padding state. -/
def rawPairEntry (U V : Signs b)
    (Φ : QIT.Channel (Atom b) (Word b × Atom b))
    (Ψ : Bool → QIT.Channel (Atom b) (PortData b)) (χ : QIT.State (Atom b))
    (S : Finset Site) (R : Mask.Flag (widths b)) (r : Option Bool) (s : Bool)
    (a c : PortData b) (x y : Pair b) : ℂ :=
  match r, s with
  | some t, false =>
    let B := Mask.maskedBell (widths b) U V (Mask.forget (widths b) univ) (Mask.erase (widths b) R)
    if c = 0 then (singleOutcome (Ψ t) B).matrix (a,x.1) (a,y.1) * χ.matrix x.2 y.2 else 0
  | _, _ => pairEntry U V Φ Ψ χ S R r s a c 0 0 x y

/-- Pair the original registers only when describing the state of the output. -/
def rawPairs (π : Equiv.Perm (Fin n)) (x : Fin n → Pair b) (i : Fin n) : Pair b :=
  ((x (π i)).2,(x i).1)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.SideProduct -/
section
/-! # The ordinary spectators in selected port order -/

namespace Noncomputability.Sampling.Pivot
open Finset

/-- The spectator register is a product over the selected ports and
can be traced out without disturbing the residual state. -/
theorem side_product {n : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype B] [DecidableEq B] (I : Masks n) (S : Fin n → QIT.State A) (D : QIT.State B) :
    ∃ R : QIT.State ((Fin I.card → A) × B), R.marginalB = D ∧
      ∀ u v, R.matrix u v = (∏ t : Fin n, if t ∈ I then
        (S t).matrix (sideAt I u.1 t) (sideAt I v.1 t) else 1) * D.matrix u.2 v.2 := by
  obtain ⟨τ, entries, _⟩ := Smoothing.product_state
    (fun j : Fin I.card => Purity.density (S (I.equivFin.symm j)))
  let σ := Nonadditivity.FlagEntropy.toState τ
  refine ⟨σ.prod D, ?_, ?_⟩
  · exact QIT.State.ext (QIT.State.partialTraceA_prod σ D)
  · intro u v
    change τ.matrix u.1 v.1 * D.matrix u.2 v.2 = _
    rw [entries, ← prod_filter, filter_mem_eq_inter, univ_inter, ← prod_coe_sort I]
    apply congrArg (fun a : ℂ => a * D.matrix u.2 v.2)
    apply Fintype.prod_equiv I.equivFin.symm
    intro j
    simp only [Purity.density, sideAt, dif_pos (I.equivFin.symm j).property,
      Subtype.coe_eta, Equiv.apply_symm_apply]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.SpectatorPacking -/
section
/-! # Moving ordinary spectators into a separate register -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b n : ℕ} {p F : ℝ} {C : Ports b}

private def rePair (b : ℕ) (π : Equiv.Perm (Fin n)) :
    (Fin n → Pair b) ≃ BellMemory b n where
  toFun := rawPairs π
  invFun y i := ((y i).2,(y (π.symm i)).1)
  left_inv x := by funext i; simp [rawPairs]
  right_inv y := by funext i; simp [rawPairs]

private noncomputable def transferSide (b : ℕ) (I : Masks n) :
    (BellMemory b n × (Fin I.card → Atom b)) ≃ (Rows (Graph.total b) I.card × BellMemory b n) where
  toFun x :=
    ((fun j => (x.1 (I.equivFin.symm j)).1 0),
      fun t => (if t ∈ I then sideAt I x.2 t else (x.1 t).1,(x.1 t).2))
  invFun y :=
    ((fun t => (if t ∈ I then (fun _ => sideAt I y.1 t) else (y.2 t).1,(y.2 t).2)),
      fun j => (y.2 (I.equivFin.symm j)).1)
  left_inv x := by
    apply Prod.ext
    · funext t
      refine Prod.ext ?_ rfl
      by_cases ht : t ∈ I
      · funext j
        simp [sideAt,ht,Fin.eq_zero j]
      · simp [ht]
    · funext j
      simp [sideAt,(I.equivFin.symm j).property]
  right_inv y := by
    apply Prod.ext
    · funext j
      simp [sideAt,(I.equivFin.symm j).property]
    · funext t
      refine Prod.ext ?_ rfl
      by_cases ht : t ∈ I <;> simp [sideAt,ht]

private theorem pad_state (I : Masks n) (χ : QIT.State (Atom b)) (pure : χ.vonNeumann = 0) :
    ∃ τ : QIT.State (Fin I.card → Atom b), τ.vonNeumann = 0 ∧
    ∀ u v, τ.matrix u v = ∏ t : Fin n, if t ∈ I then χ.matrix (sideAt I u t) (sideAt I v t) else 1 := by
  obtain ⟨τ,entries,ent⟩ := Smoothing.product_state (fun _ : Fin I.card => Purity.density χ)
  refine ⟨Nonadditivity.FlagEntropy.toState τ, ?_, ?_⟩
  · apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
    rw [Nonadditivity.FlagEntropy.toState_entropy, ent, zero_mul]
    refine sum_eq_zero fun j _ => ?_
    refine (Nonadditivity.FlagEntropy.toState_entropy (Purity.density χ)).symm.trans ?_
    change χ.vonNeumann * Real.log 2 = 0
    rw [pure,zero_mul]
  intro u v
  change τ.matrix u v = _
  rw [entries, ← prod_filter, filter_mem_eq_inter, univ_inter, ← prod_coe_sort I]
  apply Fintype.prod_equiv I.equivFin.symm
  intro j
  simp only [Purity.density, sideAt, dif_pos (I.equivFin.symm j).property,
    Subtype.coe_eta, Equiv.apply_symm_apply]

private def appendAt {X T B : Type} (A : Type) (e : X × T ≃ B) : (A × X) × T ≃ A × B :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr e)

private theorem run_pad {X T B : Type} [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    (d : PortRule m k n) (ρ : QIT.State (PortReports b n × X))
    (τ : QIT.State T) (pure : τ.vonNeumann = 0) (e : X × T ≃ B) :
    (d.run ((ρ.prod τ).reindex (appendAt _ e))).vonNeumann = (d.run ρ).vonNeumann := by
  let W := fun z : PortReports b n =>
    (freshWords (d.active (PortRule.full z)) b).prod (QIT.Classical.basisState (d.finish z))
  have eq :
      (((d.channel b).prod (QIT.Channel.idChannel B)).applyState
        ((ρ.prod τ).reindex (appendAt _ e))) =
        (((((d.channel b).prod (QIT.Channel.idChannel X)).applyState ρ).prod τ).reindex
          (appendAt _ e)) := by
    apply QIT.State.ext
    unfold PortRule.channel
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    rw [prepare_blocks, Matrix.sum_apply]
    change _ = ((((QIT.Channel.prepare W).prod (QIT.Channel.idChannel X)).applyState ρ).matrix
      (i,(e.symm x).1) (j,(e.symm y).1)) * τ.matrix (e.symm x).2 (e.symm y).2
    rw [prepare_blocks, Matrix.sum_apply, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    exact (mul_assoc ((W a).matrix i j) (ρ.matrix (a,(e.symm x).1) (a,(e.symm y).1))
      (τ.matrix (e.symm x).2 (e.symm y).2)).symm
  unfold PortRule.run
  rw [eq]
  simp only [QIT.State.vonNeumann_reindex, QIT.State.vonNeumann_prod, pure, add_zero]

private theorem entry_pad (U V : Signs b) (Φ : QIT.Channel (Atom b) (Word b × Atom b))
    (Ψ : Bool → QIT.Channel (Atom b) (PortData b)) (χ : QIT.State (Atom b))
    (S : Finset Site) (R : Mask.Flag (widths b)) (r : Option Bool) (s : Bool)
    (a c : PortData b) (u v : Word (Graph.total b)) (x y : Pair b)
    (h : Prop) [Decidable h] (iff : h ↔ s = false ∧ r.isSome = true) :
    rawPairEntry U V Φ Ψ χ S R r s a c
      (if h then (fun _ => u) else x.1, x.2)
      (if h then (fun _ => v) else y.1, y.2) *
      (if h then χ.matrix x.1 y.1 else 1) =
      pairEntry U V Φ Ψ χ S R r s a c u v x y := by
  cases r with
  | none => cases s <;> simp [iff,rawPairEntry,pairEntry]
  | some t =>
    cases s with
    | true => simp [iff,rawPairEntry,pairEntry]
    | false =>
      have state : (χ.prod χ).matrix x y = χ.matrix x.1 y.1 * χ.matrix x.2 y.2 := rfl
      by_cases hc : c = 0
      · simp only [rawPairEntry,pairEntry,iff,Option.isSome_some, and_self, if_true, hc, state]
        ring
      · simp [rawPairEntry,pairEntry,iff,hc]

/-- The product law is required only on the diagonal blocks indexed by reports.
Reordering and adjoining independent pure states preserves the entropy after
every comparison. -/
theorem pack_spectators (J : Gates C) (π : Equiv.Perm (Fin n)) (a : BellChoice b n)
    (ρ : QIT.State (PortReports b n × (Fin n → Pair b)))
    (entry : ∀ (z : PortReports b n) (x y : Fin n → Pair b),
      ρ.matrix (z,x) (z,y) =
        ∏ t, rawPairEntry J.U J.V J.Φ (J.Ψ (a.table.1 t)) J.χ
          (BellDraw.mask a.draw t) (a.second (π t)) (BellDraw.report a.draw t)
          (decide (π t ∈ BellDraw.switches a.draw)) (z.1 t) (z.2 (π t))
          (rawPairs π x t) (rawPairs π y t)) :
    let I := BellDraw.spectators π a.draw
    let D := BellDraw.Side π a.draw
    let B := BellMemory b n
    ∃ σ : QIT.State (PortReports b n × D × B),
      (∀ (z : PortReports b n) (u v : D × B), σ.matrix (z,u) (z,v) =
        ∏ t, pairEntry J.U J.V J.Φ (J.Ψ (a.table.1 t)) J.χ
          (BellDraw.mask a.draw t) (a.second (π t)) (BellDraw.report a.draw t)
          (decide (π t ∈ BellDraw.switches a.draw)) (z.1 t) (z.2 (π t))
          (sideAt I u.1 t) (sideAt I v.1 t) (u.2 t) (v.2 t)) ∧
      ∀ {m k : ℕ} (d : PortRule m k n), (d.run σ).vonNeumann = (d.run ρ).vonNeumann := by
  intro I D B
  let S := transferSide b I
  let e := (((rePair b π).prodCongr (Equiv.refl (Fin I.card → Atom b))).trans S)
  obtain ⟨τ,pure,mat⟩ := pad_state I J.χ J.pure
  refine ⟨(ρ.prod τ).reindex (appendAt _ e), ?_, ?_⟩
  · intro z u v
    change ρ.matrix (z,(rePair b π).symm (S.symm u).1) (z,(rePair b π).symm (S.symm v).1) *
      τ.matrix (S.symm u).2 (S.symm v).2 = _
    have undo (x : B) : rawPairs π ((rePair b π).symm x) = x :=
      (rePair b π).apply_symm_apply x
    rw [entry, undo, undo, mat, ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    have pad : (if t ∈ I then
        J.χ.matrix (sideAt I (S.symm u).2 t) (sideAt I (S.symm v).2 t) else 1) =
        if t ∈ I then J.χ.matrix (u.2 t).1 (v.2 t).1 else 1 := by
      by_cases h : t ∈ I <;> simp [h,S,transferSide,sideAt]
    rw [pad]
    exact entry_pad J.U J.V J.Φ (J.Ψ (a.table.1 t)) J.χ (BellDraw.mask a.draw t)
      (a.second (π t)) (BellDraw.report a.draw t) (decide (π t ∈ BellDraw.switches a.draw))
      (z.1 t) (z.2 (π t)) (sideAt I u.1 t) (sideAt I v.1 t) (u.2 t) (v.2 t) (t ∈ I)
      (by simp [I,BellDraw.spectators])
  · intro m k d
    exact run_pad d ρ τ pure e

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ConditionalFlagsModel -/
section
/-! # Two independent public labels and branch-dependent states -/

noncomputable section
namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

def jointEnsemble {K I D Z : Type} [Fintype K] [Fintype I]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    (p : K → ℝ) (nn : ∀ k, 0 ≤ p k) (one : ∑ k, p k = 1)
    (E : QIT.Ensemble I D) (ω : K × I → QIT.State Z) : QIT.Ensemble (K × I) Z where
  probs := fun z => ⟨p z.1 * (E.probs z.2 : ℝ), mul_nonneg (nn z.1) (NNReal.coe_nonneg (E.probs z.2))⟩
  weights_sum := by
    apply NNReal.eq
    erw [NNReal.coe_sum, NNReal.coe_one]
    change (∑ z : K × I, p z.1 * (E.probs z.2 : ℝ)) = 1
    simp only [Fintype.sum_prod_type, ← mul_sum, ← NNReal.coe_sum,
      E.weights_sum, NNReal.coe_one, mul_one, one]
  states := ω

end Noncomputability.Sampling
end
end

/- Noncomputability.ConditionalFlags -/
section
/-! # Retaining all public flags through a conditional preparation -/

namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {K I A B D X Y R F L : Type}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R]
    [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]

private def tag {T : Type} [DecidableEq T] (t i j : T) (w : ℂ) : ℂ :=
  if t = i ∧ t = j then w else 0

private theorem paired_tag {S T : Type} [DecidableEq S] [DecidableEq T]
    (s i j : S) (t u v : T) (w : ℂ) :
    tag t u v (tag s i j w) = tag (s,t) (i,u) (j,v) w := by
  simp only [tag, Prod.mk.injEq]
  split_ifs <;> tauto

private noncomputable def testEntry (ρ : QIT.State (A × B)) (x y : B) (w : A → ℂ) : ℂ :=
  ∑ a, w a * ρ.matrix (a,x) (a,y)

private theorem prepare_entry (ρ : QIT.State (A × B)) (f : A → R)
    (W : A → QIT.State F) (u v : F) (i j : R) (x y : B) :
    (prepareOutput id f W ρ).matrix (u,i,x) (v,j,y) =
    testEntry ρ x y (fun a => tag (f a) i j ((W a).matrix u v)) := by
  rw [prepareOutput, QIT.State.reindex_matrix, prepare_blocks, Matrix.submatrix_apply, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  change ((W a).matrix u v * (QIT.Classical.basisState (f a)).matrix i j) *
    ρ.matrix (a,x) (a,y) = _
  by_cases h : f a = i ∧ f a = j <;>
    simp [QIT.Classical.basisState_matrix, Matrix.single_apply, tag, h]

private theorem encode_entry (ρ : QIT.State (A × B)) (f : A → R)
    (i j : R) (x y : B) :
    (encodeRecord f ρ).matrix (i,x) (j,y) =
      testEntry ρ x y (fun a => tag (f a) i j 1) := by
  rw [encodeRecord, prepare_blocks, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  change (QIT.Classical.basisState (f a)).matrix i j * ρ.matrix (a,x) (a,y) = _
  rw [QIT.Classical.basisState_matrix, Matrix.single_apply]
  rfl

private theorem split_entry (ρ : QIT.State (A × B)) (v : A → X) (k : A → Y)
    (i j : Y) (x y : B) (w : X → ℂ) :
    testEntry (splitOutput v k ρ) (i,x) (j,y) w =
      testEntry ρ x y (fun a => tag (k a) i j (w (v a))) := by
  change (∑ t, w t * (encodeRecord (fun a => (v a,k a)) ρ).matrix ((t,i),x) ((t,j),y)) = _
  simp_rw [encode_entry, testEntry, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (v a) (mem_univ _)]
  · simp [tag, mul_ite, ite_mul]
  · intro t _ ht
    simp [tag, Ne.symm ht]

private theorem map_entry (ρ : QIT.State (A × B)) (f : A → R) (x y : B) (w : R → ℂ) :
    testEntry (encodeRecord f ρ) x y w = testEntry ρ x y (fun a => w (f a)) := by
  unfold testEntry
  simp_rw [encode_entry, testEntry, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (f a) (mem_univ _)]
  · simp [tag]
  · intro t _ ht
    simp [tag, Ne.symm ht]

private theorem flag_entry (E : QIT.Ensemble I (A × B))
    (x y : B) (w : I × A → ℂ) :
    testEntry (flaggedOutput E) x y w =
      ∑ i, ((E.probs i : ℝ) : ℂ) * testEntry (E.states i) x y (fun a => w (i,a)) := by
  unfold testEntry
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change w (i,a) * block (flaggedOutput E).matrix (i,a) (i,a) x y =
    _ * (w (i,a) * block (E.states i).matrix a a x y)
  rw [flagged_blocks, if_pos rfl, Matrix.smul_apply, Complex.real_smul]
  ring

private theorem collect_labels (ρ : QIT.State (A × B)) (x y : B)
    (g : A → L) (w : A → ℂ) (q : L → ℂ) (c : ℂ) :
    (∑ l, q l * (c * testEntry ρ x y (fun a => tag (g a) l l (w a)))) =
      c * testEntry ρ x y (fun a => q (g a) * w a) := by
  simp only [testEntry, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem (g a) (mem_univ _)]
  · simp [tag, mul_assoc]
    ring
  · intro l _ ne
    simp [tag, Ne.symm ne]

private def compactEquiv (K I L F B : Type) :
    ((K × I) × F × L × B) ≃ (((K × I) × L) × F × B) where
  toFun x := ((x.1,x.2.2.1),x.2.1,x.2.2.2)
  invFun y := (y.1.1,y.2.1,y.1.2,y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def outputEquiv (R Y I F B : Type) :
    (F × R × Y × I × B) ≃ ((R × Y × I) × F × B) where
  toFun x := ((x.2.1,x.2.2.1,x.2.2.2.1),x.1,x.2.2.2.2)
  invFun y := (y.2.1,y.1.1,y.1.2.1,y.1.2.2,y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Compress the public output into two flag labels and a conditional record.
The quantum memory is arbitrary. Only the final retained record needs
an injective encoding. No positivity of individual flag weights is needed. -/
theorem conditional_flags_entropy
    (p : K → ℝ) (nn : ∀ k, 0 ≤ p k) (one : ∑ k, p k = 1)
    (E : QIT.Ensemble I (A × B)) (f : I × A → D) (save : K → D → D)
    (post : K × D → X) (side : K × D → Y) (keep : X → R) (prep : X → QIT.State F)
    (g : K × I → A → L) (W : K × I → A → QIT.State F)
    (e : ((K × I) × L) → R × Y × I) (inj : Function.Injective e)
    (action : ∀ k i a,
      let d := (k,save k (f (i,a)))
      (keep (post d),side d,i) = e ((k,i),g (k,i) a) ∧ prep (post d) = W (k,i) a) :
    let σ := splitOutput f Prod.fst (flaggedOutput E)
    let τ := splitOutput post side (choiceOutput p nn one save σ)
    let ω := fun z : K × I => prepareOutput id (g z) (W z) (E.states z.2)
    (prepareOutput id keep prep τ).vonNeumann = (jointEnsemble p nn one E ω).cqState.vonNeumann := by
  intro σ τ ω
  let out := (prepareOutput id keep prep τ).reindex (outputEquiv R Y I F B)
  let D₀ := jointEnsemble p nn one E ω
  let M := D₀.cqState.reindex (compactEquiv K I L F B)
  have entry (z z' : K × I) (l l' : L) (u v : F) (x y : B) :
      M.matrix ((z,l),u,x) ((z',l'),v,y) =
        if z = z' then ((p z.1 : ℂ) * ((E.probs z.2 : ℝ) : ℂ)) *
          testEntry (E.states z.2) x y
            (fun a => tag (g z a) l l' ((W z a).matrix u v)) else 0 := by
    change QIT.Classical.block D₀.cqState.matrix z z' (u,l,x) (v,l',y) = _
    by_cases h : z = z'
    · subst z'
      rw [QIT.Classical.cqState_block_self, Matrix.smul_apply, smul_eq_mul, if_pos rfl]
      change ((p z.1 * (E.probs z.2 : ℝ) : ℝ) : ℂ) *
        (prepareOutput id (g z) (W z) (E.states z.2)).matrix (u,l,x) (v,l',y) = _
      rw [Complex.ofReal_mul, prepare_entry]
    · rw [QIT.Classical.cqState_block_ne D₀ h, Matrix.zero_apply, if_neg h]
  have diagonal : ∀ i j, i ≠ j → block M.matrix i j = 0 := by
    rintro ⟨z,l⟩ ⟨z',l'⟩ ne
    ext ⟨u,x⟩ ⟨v,y⟩ : 1
    change M.matrix ((z,l),u,x) ((z',l'),v,y) = 0
    rw [entry]
    by_cases h : z = z'
    · subst z'
      have diff : l ≠ l' := fun h => ne (Prod.ext rfl h)
      have miss (a : A) : ¬ (g z a = l ∧ g z a = l') :=
        fun eq => diff (eq.1.symm.trans eq.2)
      simp [testEntry, tag, miss]
    · exact if_neg h
  have finalEntry (r s : R × Y × I) (u v : F) (x y : B) :
      out.matrix (r,u,x) (s,v,y) =
        ∑ k, (p k : ℂ) * ∑ i, ((E.probs i : ℝ) : ℂ) *
          testEntry (E.states i) x y (fun a =>
            tag (e ((k,i),g (k,i) a)) r s ((W (k,i) a).matrix u v)) := by
    change (prepareOutput id keep prep τ).matrix (u,r.1,r.2.1,r.2.2,x) (v,s.1,s.2.1,s.2.2,y) = _
    unfold τ choiceOutput
    rw [prepare_entry, split_entry, flag_entry]
    refine sum_congr rfl fun k _ => ?_
    simp only [choiceEnsemble]
    refine congrArg ((p k : ℂ) * ·) ?_
    unfold σ
    rw [map_entry, split_entry, flag_entry]
    refine sum_congr rfl fun i _ => congrArg (((E.probs i : ℝ) : ℂ) * ·) ?_
    refine congrArg (testEntry (E.states i) x y) ?_
    funext a
    rw [paired_tag, paired_tag, (action k i a).1, (action k i a).2]
  have eq : out = encodeRecord e M := by
    apply QIT.State.ext
    ext ⟨r,u,x⟩ ⟨s,v,y⟩ : 1
    rw [finalEntry, encode_entry]
    conv_rhs =>
      unfold testEntry
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [entry, if_true]
    rw [collect_labels, ← mul_assoc]
    simp only [tag, ite_mul, one_mul, zero_mul]
  have same := (congrArg QIT.State.vonNeumann eq).trans (encode_entropy e M inj diagonal)
  simpa only [out, M, QIT.State.vonNeumann_reindex] using same

end Noncomputability.Sampling
end

/- Noncomputability.ComparisonFlags -/
section
/-! # Conditioning the provisional channel on every public choice -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b n : ℕ} {p F : ℝ} {C : Ports b}

private theorem dropped_offer (s : Seeds b n) (K : Masks n) (i : Fin n)
    (h : i ∈ (markPlan (marks s)).2 \ K) : offers s K i = .inl none := by
  obtain ⟨hit,miss⟩ := mem_sdiff.mp h
  have mark := (mem_filter.mp hit).2
  rcases mode : (s i).1 with (_ | (_ | _)) | ⟨⟩ <;>
    cases bit : (s i).2.2.1 <;>
    simp [marks, isMarked, seedMark, offers, seedPort, decision, mode, bit, miss] at mark ⊢

private theorem clear_outside (d : PortRule m k n) (I J : Masks n)
    (left : ∀ i ∈ I, d.w.1 i = .inl none) (right : ∀ j ∈ J, d.w.2 j = .inl none)
    (z : PortReports b n) :
    let w := (clear I z.1,clear J z.2)
    d.finish w = d.finish z ∧ d.active (PortRule.full w) = d.active (PortRule.full z) := by
  intro w
  have x (i j) (h : d.w.1 i = .inr j) : w.1 i = z.1 i := by
    have ok : i ∉ I := fun bad => Sum.inl_ne_inr ((left i bad).symm.trans h)
    simp [w,clear,ok]
  have y (j i) (h : d.w.2 j = .inr i) : w.2 j = z.2 j := by
    have ok : j ∉ J := fun bad => Sum.inl_ne_inr ((right j bad).symm.trans h)
    simp [w,clear,ok]
  constructor
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext e
      by_cases hit : e ∈ d.edges
      · obtain ⟨_,l,r⟩ := mem_filter.mp hit
        simp only [PortRule.finish, diffs, if_pos hit, PortRule.full,
          x e.1 e.2 l, y e.2 e.1 r]
      · simp [PortRule.finish, diffs, hit]
    · funext i
      by_cases hi : i ∈ I
      · have blank : d.first i = none := by
          simp [PortRule.first, post, left i hi, Noncomputability.Sampling.Nomination.width]
        simp only [PortRule.finish, PortRule.keep, blank, if_true]
      · simp [PortRule.finish, PortRule.keep,w,clear,hi]
    · funext i
      by_cases hi : i ∈ J
      · have blank : d.second i = none := by
          simp [PortRule.second, post, right i hi, Noncomputability.Sampling.Nomination.width]
        simp only [PortRule.finish, PortRule.keep, blank, if_true]
      · simp [PortRule.finish, PortRule.keep,w,clear,hi]
  · ext e
    by_cases hit : d.e e.1 ∈ d.checked
    · obtain ⟨_,l,r⟩ := mem_filter.mp hit
      rw [PortRule.active, PortRule.active, mem_filter, mem_filter]
      simp only [agrees, PortRule.full, x _ _ l, y _ _ r]
      rfl
    · simp [PortRule.active, hit]

private theorem surviving_flags (K : Keeps n) (a : BellChoice b n) (c : Coins m k) :
    (offers (tapeOf a c).1 K.1, offers (tapeOf a c).2.1 K.2) = (withKeeps K a).flag := by
  have hk : (compress (fine (withKeeps K a) c)).1 = K := by
    have recover (I : Masks n) (x : Fin n → Decision n) (h : ∀ j, (x j).2.1 = decide (j ∈ I)) :
        BellDraw.kept x = I := by
      ext j
      rw [BellDraw.kept, mem_filter, h]
      simp
    exact Prod.ext
      (recover K.1 (withKeeps K a).coarse.2.1 (fun _ => rfl))
      (recover K.2 (withKeeps K a).coarse.2.2 (fun _ => rfl))
  have eq := (fine_flags (withKeeps K a) c).1
  rw [hk] at eq
  exact eq

/-- The comparison output has the entropy of the ensemble of branchwise
comparisons with both flag labels. This holds for every joint input. -/
theorem provisional_comparison {valid : C.Valid p}
    {r : BellPlan m k Δ b p F} {h : OfferGraph r.n Δ} {J : Gates C}
    {up : Switching.Law r.n (3/5)} {act sw : Switching.Law r.n p}
    (P : Provisional J valid r h up act sw)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K) (one : ∑ K : Keeps r.n, keepMass p K = 1) :
    let a := fun z : Keeps r.n × Initial m k b r.n => withKeeps z.1 (chosen C valid z.2)
    let ω := fun z => (r.rule (a z).flag (initialCoins z.2)).run ((P.branch z.2).applyState ρ)
    comparisonEntropy r (P.channel.applyState ρ) nn one =
      (jointEnsemble (keepMass p) nn one P.flags ω).cqState.vonNeumann := by
  intro a ω
  let I := Initial m k b r.n
  let z := fun i : I => chosen C valid i
  let t := fun i : I => tapeOf (z i) (initialCoins i)
  let d := fun u : Keeps r.n × I => r.rule (a u).flag (initialCoins u.2)
  let e : ((Keeps r.n × I) × FinalRecord b r.n) →
      (Differences b r.n × PublicReport m k b r.n) × (Keeps r.n × Tape m k b r.n) × I :=
    fun u => ((u.2.1, posted u.1.1 (t u.1.2,u.2.2)),(u.1.1,t u.1.2),u.1.2)
  have inj : Function.Injective e := by
    intro u v h
    exact Prod.ext (Prod.ext (congrArg (fun y => y.2.1.1) h) (congrArg (fun y => y.2.2) h))
      (Prod.ext (congrArg (fun y => y.1.1) h) (congrArg (fun y => y.1.2.2.2.2) h))
  rw [P.output]
  refine conditional_flags_entropy (keepMass p) nn one (portEnsemble P.flags P.branch ρ)
    (recordOf z initialCoins) saved publicPart sidePart (PublicReport.kept r.e r.V r.G)
    (fun x => freshWords (PublicReport.slots r.e r.V r.G x) b)
    (fun u => (d u).finish) (fun u x => freshWords ((d u).active (PortRule.full x)) b) e inj ?_
  intro K i x y
  let s := t i
  let U := (markPlan (marks s.1)).2 \ K.1
  let V := (markPlan (marks s.2.1)).2 \ K.2
  let q := publicPart y
  let D := PublicReport.rule r.e r.V r.G q
  have rule : D = d (K,i) := by
    change r.rule (offers s.1 K.1,offers s.2.1 K.2) (initialCoins i) = _
    rw [show (offers s.1 K.1,offers s.2.1 K.2) = (a (K,i)).flag from
      surviving_flags K (z i) (initialCoins i)]
  have same : D.finish q.2.2.2 = D.finish x ∧
      D.active (PortRule.full q.2.2.2) = D.active (PortRule.full x) :=
    clear_outside D U V (dropped_offer s.1 K.1) (dropped_offer s.2.1 K.2) x
  constructor
  · change (((D.finish q.2.2.2).1,q.1,q.2.1,q.2.2.1,(D.finish q.2.2.2).2),sidePart y,i) =
      e ((K,i),(d (K,i)).finish x)
    rw [same.1, rule]
    rfl
  · change freshWords (D.active (PortRule.full q.2.2.2)) b =
      freshWords ((d (K,i)).active (PortRule.full x)) b
    rw [same.2,rule]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.OrdinarySpectator -/
section
/-! # Conditional states of an ordinary spectator -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {X Y C : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype C] [DecidableEq C] [Nonempty C]

/-- The spectator can be conditioned on the reported label, even if many
underlying words give the same label. No assumption on off-diagonal blocks
of the joint state is needed. -/
theorem report_spectator (q : X → ℝ) (g : X → Y) (ρ : QIT.State (Y × C))
    (h : ρ.marginalA.matrix = Matrix.diagonal (fun i => (law q g i : ℂ))) :
    ∃ R : Y → QIT.State C, ∀ i, ReferencePurity.block ρ.matrix i i =
      ∑ x, if g x = i then q x • (R (g x)).matrix else 0 := by
  obtain ⟨E, _, weights, blocks⟩ := coarse_blocks ρ id
  refine ⟨E.states, fun i => ?_⟩
  have mass : (E.probs i : ℝ) = law q g i := by
    simpa only [id_eq, Fintype.sum_ite_eq', h, Matrix.diagonal_apply_eq, Complex.ofReal_re]
      using weights i
  have split : (E.probs i : ℝ) • (E.states i).matrix = ReferencePurity.block ρ.matrix i i := by
    rw [blocks i, sum_eq_single_of_mem i (mem_univ i)]
    · simp
    · intro j _ ne
      simp [ne]
  rw [← split, mass, law, sum_smul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hit : g x = i <;> simp [hit]

/-- The activated first port reveals a function of a uniform word. Its
ordinary partner supplies the corresponding conditional state. -/
theorem ordinary_spectator (g : X → Y) (ρ : QIT.State (Y × C))
    (h : ρ.marginalA.matrix =
      Matrix.diagonal (fun i => (law (fun _ : X => (Fintype.card X : ℝ)⁻¹) g i : ℂ))) :
    ∃ R : Y → QIT.State C, ∀ i, ReferencePurity.block ρ.matrix i i =
      ∑ x, if g x = i then (Fintype.card X : ℝ)⁻¹ • (R (g x)).matrix else 0 := by
  exact report_spectator (fun _ : X => (Fintype.card X : ℝ)⁻¹) g ρ h

end Noncomputability.Sampling
end

/- Noncomputability.OrdinaryEntries -/
section
/-! # Entries of the conditional ordinary spectator -/

namespace Noncomputability.Sampling
open Control Sharing Survival Finset
open scoped Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Read the sole row as one word and keep the entry of an arbitrary
additional tensor factor through the conditional decomposition. -/
theorem ordinary_entries {b k : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (g : Word b → Y) (ρ : QIT.State (Y × Rows k 1))
    (h : ρ.marginalA.matrix = Matrix.diagonal
      (fun i => (law (fun _ : Word b => (Fintype.card (Word b) : ℝ)⁻¹) g i : ℂ))) :
    ∃ S : Word b → QIT.State (Word k), ∀ i (u v : Word k) (z : ℂ),
      ρ.matrix (i,fun _ => u) (i,fun _ => v) * z =
        ∑ x, if g x = i then (Fintype.card (Word b) : ℝ)⁻¹ • ((S x).matrix u v * z) else 0 := by
  obtain ⟨R, blocks⟩ := ordinary_spectator g ρ h
  refine ⟨fun x => (R (g x)).reindex (rowWord k), ?_⟩
  intro i u v z
  change ReferencePurity.block ρ.matrix i i (fun _ => u) (fun _ => v) * z = _
  rw [blocks, Matrix.sum_apply, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  split
  · rw [Matrix.smul_apply, smul_mul_assoc]
    rfl
  · simp

end Noncomputability.Sampling
end

/- Noncomputability.PairEntry -/
section
/-! # The four diagonal Bell entries, including the ordinary spectator -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw


variable {b : ℕ} (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Bool → QIT.Channel (Rows (total b) 1) (PortData b))
    (χ : QIT.State (Rows (total b) 1))
    (S : Finset Site) (R : Mask.Flag (widths b)) (r : Option Bool) (s : Bool)

variable (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

private theorem uniform_scalar (d : ℕ) (z : ℂ) :
    (∑ _ : Word d, (Fintype.card (Word d) : ℝ)⁻¹ • z) = z := by
  rw [sum_const, card_univ, nsmul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_inv_cancel_left₀ (by positivity)]

/-- A switched report fixes the word. On an ordinary activated pair
the conditional state is determined by the first report alone. -/
theorem pair_entry (h k : Hash b) (T : Word b → QIT.State (Mask.PairRows (total b) 1))
    (state : PairResidual L w U V' Φ Ψ χ h S R r s T) :
    ∃ A : Word b → QIT.State (Word (total b)), ∀ a c u v i j,
      pairEntry U V' Φ Ψ χ S R r s a c u v i j =
        ∑ x, if (readWord r h x, readWord (if s then some true else none) k x) = (a,c) then
          (Fintype.card (Word b) : ℝ)⁻¹ •
            ((if s = false ∧ r.isSome = true then (A x).matrix u v else 1) * (T x).matrix i j)
        else 0 := by
  have blank (l : Hash b) (x : Word b) : readWord none l x = 0 := rfl
  have full (x : Word b) : readWord (some true) k x = (x,0) := rfl
  let idle (_ : Word b) := QIT.State.maximallyMixed (Word (total b))
  cases r with
  | none =>
    cases s <;> simp only [PairResidual] at state
    · refine ⟨idle, fun a c u v i j => ?_⟩
      simp only [pairEntry, Bool.false_eq_true, if_false, blank, Option.isSome_none,
        and_false, one_mul, state]
      by_cases hit : (a,c) = (0,0)
      · rw [if_pos hit]
        simp only [if_pos hit.symm, uniform_scalar]
      · rw [if_neg hit]
        simp only [if_neg (Ne.symm hit), sum_const_zero]
    · refine ⟨idle, ?_⟩
      rintro a ⟨c,d⟩ u v i j
      simp only [pairEntry, if_true, blank, full, Bool.true_eq_false, false_and, if_false, one_mul]
      rw [sum_eq_single_of_mem c (mem_univ c)]
      · have eq := congrArg (fun M : QIT.CMatrix (Mask.PairRows (total b) 1) => M i j)
          (state.1 c c)
        simp only [if_true, ReferencePurity.block, Matrix.smul_apply] at eq
        by_cases ha : a = 0 <;> by_cases hd : d = 0 <;>
          simp [ha, hd, Ne.symm, eq]
      · intro x _ ne
        exact if_neg fun h => ne (congrArg (fun p => p.2.1) h)
  | some t =>
    cases s <;> simp only [PairResidual] at state
    · obtain ⟨A, entries⟩ := ordinary_entries (readWord (some t) h) _ state.2
      refine ⟨A, fun a c u v i j => ?_⟩
      simp only [pairEntry, Bool.false_eq_true, if_false, blank, Option.isSome_some,
        and_self, if_true, state.1, Prod.mk.injEq]
      by_cases hc : c = 0
      · subst c
        simp only [if_true, and_true]
        exact entries a u v ((χ.prod χ).matrix i j)
      · simp only [if_neg hc, Ne.symm hc, and_false, if_false, sum_const_zero]
    · obtain ⟨η, residual, out⟩ := state
      refine ⟨idle, ?_⟩
      rintro a ⟨c,d⟩ u v i j
      simp only [pairEntry, if_true, full, Bool.true_eq_false, false_and, if_false, one_mul,
        residual, Prod.mk.injEq]
      by_cases hd : d = 0
      · subst d
        have eq := congrArg (fun M : QIT.CMatrix (Rows (total b) 1) => M i.1 j.1)
          (out (a,c) (a,c))
        simp only [if_true, ReferencePurity.block, Matrix.sum_apply, Prod.mk.injEq] at eq
        simp only [if_true, and_true, eq, sum_mul]
        refine sum_congr rfl fun x _ => ?_
        split
        · rw [Matrix.smul_apply, smul_mul_assoc]
          rfl
        · simp
      · simp only [if_neg hd, Ne.symm hd, and_false, if_false, sum_const_zero]

end Noncomputability.Graph
end


