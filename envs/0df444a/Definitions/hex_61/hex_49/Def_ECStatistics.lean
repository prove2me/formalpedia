-- Prove2me | Definitions.hex_61.hex_49.Def_ECStatistics
-- name    : ECStatistics
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:23:49.102356+00:00
-- url     : https://prove2.me/theorems/614972e1-dfe9-5af7-9336-0f90ca08636c
-- title:
--   Entropy inequalities for three measurements
-- statement:
--   Write a joint law over a finite binary vector space as a mixture of its conditional laws. The entropic Marton theorem with constant $10$ assigns subspaces to these laws. Bounds for their three quotient entropies give a lower bound for the entropy of the measured sums.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.3, pp. 14–17.

import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_50.hex_2c.Def_ECGeometry
import Definitions.hex_f6.hex_cc.Def_ECBase01
import Definitions.hex_10.hex_fb.Def_ECPfr10

-- EntanglementCost.Binary.Law
/-!
# Finite classical experiments

The distribution of the first reading is p. The conditional laws q of
a second reading form a channel. Varying p leaves each row of q fixed.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy EntropyMixtures Finset
open scoped Classical

structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Law
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]

@[ext] theorem ext {p q : Law I} (e : ∀ i, p.p i = q.p i) : p = q := by
  cases p; cases q; congr; exact funext e

def H (p : Law I) := shannon p.p

def push (p : Law I) (f : I → J) : Law J where
  p j := ∑ i, if f i = j then p.p i else 0
  pos _ := sum_nonneg fun i _ => by split; exact p.pos i; exact le_rfl
  total := by rw [sum_comm]; simp [p.total]

def mix (p : Law I) (q : I → Law J) : Law J where
  p j := ∑ i, p.p i * (q i).p j
  pos _ := sum_nonneg fun i _ => mul_nonneg (p.pos _) ((q i).pos _)
  total := by rw [sum_comm]; simp [← mul_sum,Law.total]

def joint (p : Law I) (q : I → Law J) : Law (I × J) where
  p z := p.p z.1 * (q z.1).p z.2
  pos _ := mul_nonneg (p.pos _) (pos _ _)
  total := by simp [Fintype.sum_prod_type,← mul_sum,Law.total]

theorem first (p : Law I) (q : I → Law J) : (p.joint q).push Prod.fst = p := by
  ext i
  simp only [push,joint,Fintype.sum_prod_type,sum_ite_irrel,← mul_sum,Law.total,mul_one]
  simp

theorem second (p : Law I) (q : I → Law J) : (p.joint q).push Prod.snd = p.mix q := by
  ext j
  simp [push,joint,Fintype.sum_prod_type,mix]

theorem post (p : Law I) (q : I → Law J) (f : I × J → A) :
    (p.joint q).push f = p.mix (fun i => (q i).push fun j => f (i,j)) := by
  ext k
  simp [push,joint,Fintype.sum_prod_type,mix,mul_sum,mul_ite]

theorem chain (p : Law I) (q : I → Law J) :
    (p.joint q).H = p.H + ∑ i, p.p i * (q i).H :=
  shannon_joint p.p (fun i => (q i).p) (fun i => (q i).total)

theorem concave (p : Law I) (q : I → Law J) :
    ∑ i, p.p i * (q i).H ≤ (p.mix q).H :=
  shannon_mixture_concave p.p p.pos p.total (fun i => (q i).p) fun i => (q i).pos

theorem assoc (w : Law A) (p : A → Law I) (q : I → Law J) :
    w.mix (fun a => (p a).mix q) = (w.mix p).mix q := by
  ext j
  simp only [mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem integral (w : Law A) (p : A → Law I) (f : I → ℝ) :
    ∑ a, w.p a * ∑ i, (p a).p i * f i = ∑ i, (w.mix p).p i * f i := by
  simp only [mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

end Law
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Cosets
/-!
# Entropy modulo a subspace

Only one direction of the uniform-noise identity is needed. The sum
determines the coset. Conditioning on the full input instead of the
coset leaves precisely the entropy of the independent noise.

The independent-copy argument follows the proof of `ent_of_proj_le` in
the PFR project. Retaining the entropy difference gives the sharper
estimate used here.
-/
noncomputable section
namespace EntanglementCost.Binary
open MeasureTheory ProbabilityTheory Module Filter
open scoped Classical
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {b : ℕ} {X : Ω → Space b} {Y : Ω' → Space b}

abbrev coset (U : Submodule K (Space b)) := ⇑(QuotientAddGroup.mk' U.toAddSubgroup)

theorem log_size (U : Submodule K (Space b)) :
    Real.log (U : Set (Space b)).ncard = finrank K U * Real.log 2 := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=K)]
  simp [K,ZMod.card,Real.log_pow]

theorem uniform_projection (U : Submodule K (Space b)) (hX : Measurable X)
    (hY : Measurable Y) (unif : IsUniform (U : Set (Space b)) Y ν) :
    finrank K U * Real.log 2 + 2 * H[coset U ∘ X ; μ] - H[X ; μ] ≤ 2 * d[X ; μ # Y ; ν] := by
  obtain ⟨τ,A,B,hτ,ma,mb,ind,ax,by',_,_⟩ := independent_copies_finiteRange hX hY μ ν
  let π := coset U
  have mπ : Measurable π := .of_discrete
  have uni : IsUniform (U : Set (Space b)) B τ := unif.of_identDistrib by'.symm .of_discrete
  have y : H[B ; τ] = finrank K U * Real.log 2 :=
    (uni.entropy_eq' (Set.toFinite _) mb).trans (log_size U)
  have : Countable (HasQuotient.Quotient (Space b) U.toAddSubgroup) := Quotient.countable
  have : MeasurableSingletonClass (HasQuotient.Quotient (Space b) U.toAddSubgroup) :=
    ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  have ge : H[B ; τ] ≤ H[A-B | π ∘ A ; τ] := calc
    _ = H[B | A ; τ] := (ind.symm.condEntropy_eq_entropy mb ma).symm
    _ = H[A-B | A ; τ] := (condEntropy_sub_left mb ma).symm
    _ ≤ _ := condEntropy_comp_ge τ ma (ma.sub mb) π
  have same : (fun a => (A a - B a,π (A a - B a))) =ᵐ[τ] (fun a => (A a - B a,π (A a))) := by
    filter_upwards [uni.ae_mem] with a ha
    have hz : QuotientAddGroup.mk' U.toAddSubgroup (B a) = 0 :=
      by simpa using (show B a ∈ U.toAddSubgroup from ha)
    simp only [π,coset,map_sub,hz,sub_zero]
  have e : H[A-B ; τ] = H[π ∘ A ; τ] + H[A-B | π ∘ A ; τ] :=
    (entropy_prod_comp (ma.sub mb) τ π).symm.trans
      ((entropy_congr same).trans (chain_rule τ (ma.sub mb) (mπ.comp ma)))
  rw [← ax.rdist_congr by',ind.rdist_eq ma mb,← ax.entropy_congr,← (ax.comp mπ).entropy_congr]
  linarith only [e,ge,y]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Distribution
/-! Passing between finite probability tables and the entropy API in PFR. -/
noncomputable section
namespace EntanglementCost.Binary.Law
open Nonadditivity Entropy EntropyMixtures Finset MeasureTheory ProbabilityTheory
open scoped Classical

variable {I J Ω : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace Ω]

def measure (p : Law I) : Measure I :=
  (PMF.ofFintype (fun i => ENNReal.ofReal (p.p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.pos i),p.total,ENNReal.ofReal_one])).toMeasure

instance prob (p : Law I) : IsProbabilityMeasure p.measure := by unfold measure; infer_instance

theorem point (p : Law I) (i : I) : p.measure.real {i} = p.p i := by
  rw [measureReal_def,measure,PMF.toMeasure_apply_singleton _ i (.singleton i),
    PMF.ofFintype_apply,ENNReal.toReal_ofReal (p.pos i)]

def distribution (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → I) (hx : Measurable X) :
    Law I where
  p i := μ.real (X ⁻¹' {i})
  pos _ := measureReal_nonneg
  total := by
    rw [sum_measureReal_preimage_singleton _ (fun i _ => hx (.singleton i))]
    simp

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem push_p (p : Law I) (f : I → J) (j : J) :
    (p.push f).p j = p.measure.real (f ⁻¹' {j}) := by
  change (∑ i, if f i = j then p.p i else 0) = _
  simp only [← p.point,← sum_filter,sum_measureReal_singleton]
  congr 1
  ext i
  simp

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem distributed (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → I} (hx : Measurable X)
    (f : I → J) (j : J) :
    ((distribution μ X hx).push f).p j = μ.real ((f ∘ X) ⁻¹' {j}) := by
  change (∑ i, if f i = j then μ.real (X ⁻¹' {i}) else 0) = _
  rw [← sum_filter,sum_measureReal_preimage_singleton _ (fun i _ => hx (.singleton i))]
  congr 1
  ext i
  simp

theorem ent_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → I}
    (hx : Measurable X) {p : Law I} (he : ∀ x, p.p x = μ.real (X ⁻¹' {x})) :
    H[X ; μ] = p.H := by
  rw [entropy_eq_sum,tsum_fintype,Law.H,shannon_eq_sum_negMulLog]
  refine sum_congr rfl fun i _ => ?_
  rw [map_measureReal_apply hx (.singleton i),he]

theorem ent (p : Law I) (f : I → J) : H[f ; p.measure] = (p.push f).H :=
  ent_eq _ (.of_discrete) (p.push_p f)

theorem ent_id (p : Law I) : H[id ; p.measure] = p.H := ent_eq _ measurable_id fun i => (p.point i).symm

end EntanglementCost.Binary.Law

end

-- EntanglementCost.Binary.Disintegrate
/-!
# Classical conditioning

We fill zero-mass rows with the original marginal. Every row then
remains a probability law, with no effect on the weighted identities.
-/
noncomputable section
namespace EntanglementCost.Binary.Law
open Finset MeasureTheory ProbabilityTheory
open scoped Classical
variable {I J Ω : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → I} {W : Ω → J}

theorem disintegrate (hx : Measurable X) (hw : Measurable W) :
    ∃ a : J → Law I,
      (distribution μ W hw).mix a = distribution μ X hx ∧
      (∑ w, (distribution μ W hw).p w * (a w).H) = H[X | W ; μ] ∧
      ∀ w, μ.real (W ⁻¹' {w}) ≠ 0 → ∀ x, (a w).p x = (μ[|W ⁻¹' {w}]).real (X ⁻¹' {x}) := by
  let m := distribution μ W hw
  let ν (w : J) := μ[|W ⁻¹' {w}]
  have ex (w : J) : ∃ r : Law I, m.p w ≠ 0 → ∀ x, r.p x = (ν w).real (X ⁻¹' {x}) := by
    by_cases h : m.p w = 0
    · exact ⟨distribution μ X hx,fun hn => (hn h).elim⟩
    have : IsProbabilityMeasure (ν w) := cond_isProbabilityMeasure_of_real h
    exact ⟨distribution (ν w) X hx,fun _ _ => rfl⟩
  choose a eq using ex
  refine ⟨a,?_,?_,eq⟩
  · ext x
    let s := X ⁻¹' {x}
    have each (w : J) : m.p w * (a w).p x = (μ.restrict s).real (W ⁻¹' {w}) := by
      have h : MeasurableSet (W ⁻¹' {w}) := hw (.singleton w)
      have e : m.p w * (a w).p x = m.p w * (ν w).real s := by
        by_cases hz : m.p w = 0
        · rw [hz,zero_mul,zero_mul]
        rw [eq w hz]
      rw [e,mul_comm]
      change (ν w).real s * μ.real (W ⁻¹' {w}) = _
      simp only [measureReal_def,← ENNReal.toReal_mul,ν,cond_mul_eq_inter h,
        Measure.restrict_apply h]
    change (∑ w, m.p w * (a w).p x) = μ.real s
    rw [sum_congr rfl (fun w _ => each w),
      sum_measureReal_preimage_singleton _ (fun w _ => hw (.singleton w))]
    simp [measureReal_def]
  · rw [condEntropy_eq_sum_fintype _ _ _ hw]
    refine sum_congr rfl fun w _ => ?_
    change m.p w * (a w).H = m.p w * H[X ; ν w]
    by_cases h : m.p w = 0
    · rw [h,zero_mul,zero_mul]
    have : IsProbabilityMeasure (ν w) := cond_isProbabilityMeasure_of_real h
    rw [ent_eq (ν w) hx (eq w h)]

end EntanglementCost.Binary.Law

end

-- EntanglementCost.Binary.Score
/-! The sum entropy plus mutual information is concave in the input law. -/
noncomputable section
namespace EntanglementCost.Binary.Law
open Finset
open scoped Classical
variable {b : ℕ} {A : Type} [Fintype A]
  (p : Law (Space b)) (q : Space b → Law (Space b))

def shift : Law (Space b) := (p.joint q).push (Prod.fst + Prod.snd)

def info := p.H + (p.mix q).H - (p.joint q).H

def score := (p.shift q).H + p.info q

theorem info_nonneg : 0 ≤ p.info q := by
  rw [info,chain]
  linarith only [p.concave q]

theorem mean_score (w : Law A) (a : A → Law (Space b)) (q : Space b → Law (Space b)) :
    ∑ i, w.p i * (a i).score q ≤ (w.mix a).score q := by
  let r (x : Space b) := (q x).push fun t => x + t
  have step (u : Law (Space b)) : u.score q =
      (u.mix r).H + (u.mix q).H - ∑ x, u.p x * (q x).H := by
    rw [score,shift,post,info,chain]
    change (u.mix r).H + _ = _
    ring
  simp only [step,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  rw [w.integral a (fun x => (q x).H)]
  have h := w.concave fun i => (a i).mix r
  have k := w.concave fun i => (a i).mix q
  rw [assoc] at h k
  exact sub_le_sub (add_le_add h k) le_rfl
end EntanglementCost.Binary.Law

end

-- EntanglementCost.Binary.Quotient
/-! The conditional quotient comparison in Appendix A.3, on one fibre. -/
noncomputable section
namespace EntanglementCost.Binary
open MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {b : ℕ} {X T : Ω → Space b}

theorem quotient_le (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Measurable X)
    (ht : Measurable T) (U : Submodule K (Space b)) :
    H[coset U ∘ T ; μ] - H[coset U ∘ X ; μ] ≤
      H[X+T ; μ] - H[X ; μ] + I[X : T ; μ] := by
  let π := QuotientAddGroup.mk' U.toAddSubgroup
  have : Countable (HasQuotient.Quotient (Space b) U.toAddSubgroup) := Quotient.countable
  have : MeasurableSingletonClass (HasQuotient.Quotient (Space b) U.toAddSubgroup) :=
    ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩
  have mp : Measurable π := .of_discrete
  have hw : Measurable (X+T) := hx.add ht
  have diff : π ∘ T = fun ω => π ((X+T) ω) - (π ∘ X) ω := by
    funext ω
    simp [map_add]
  have cond : H[π ∘ T | X+T ; μ] = H[π ∘ X | X+T ; μ] := by
    rw [diff]
    exact condEntropy_of_injective μ (mp.comp hx) hw
      (fun w q => π w - q) (fun _ => sub_right_injective)
  have dpi := mutual_comp_le μ ht hw π
  rw [mutualInfo_eq_entropy_sub_condEntropy (mp.comp ht) hw,cond,
    mutualInfo_eq_entropy_sub_condEntropy' ht hw,condEntropy_add_right hx ht] at dpi
  have nn := mutualInfo_nonneg (mp.comp hx) hw μ
  rw [mutualInfo_eq_entropy_sub_condEntropy (mp.comp hx) hw] at nn
  rw [mutualInfo_eq_entropy_sub_condEntropy hx ht]
  change H[π ∘ T ; μ] - H[π ∘ X ; μ] ≤ _
  linarith only [dpi,nn]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Marton
/-!
# A subspace for a binary probability law

The entropy of the quotient is measured in nats, so a dimension costs
one natural logarithm of two. We apply the improved entropic PFR theorem
to two copies of the same law.
-/
noncomputable section
namespace EntanglementCost.Binary
open MeasureTheory ProbabilityTheory Module
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {b : ℕ}

theorem marton (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → Space b}
    (hX : Measurable X) :
    ∃ U : Submodule K (Space b), finrank K U * Real.log 2 +
      2 * H[coset U ∘ X ; μ] - H[X ; μ] ≤ 10 * d[X ; μ # X ; μ] := by
  let : MeasureSpace Ω := ⟨μ⟩
  have : IsProbabilityMeasure (volume : Measure Ω) := inferInstanceAs (IsProbabilityMeasure μ)
  let p : refPackage Ω Ω (Space b) := ⟨X,X,hX,hX,1/8,by norm_num,by norm_num⟩
  obtain ⟨U,Ω',m,Y,hν,hY,hu,le⟩ := entropic_PFR_conjecture_improv p rfl
  refine ⟨U,(uniform_projection U hX hY hu).trans ?_⟩
  rw [two_mul]
  exact le

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Conditional
/-!
# Subspaces after observing a displacement

On each positive-mass fibre of the sum the second coordinate is a
translate of the first. Thus the conditional distance in entropic BSG is
the doubling entropy to which the single-law Marton estimate applies.
-/
noncomputable section
namespace EntanglementCost.Binary
open MeasureTheory ProbabilityTheory Module Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {b : ℕ} {X T : Ω → Space b}

theorem after_sum (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hx : Measurable X) (ht : Measurable T) :
    ∃ U : Space b → Submodule K (Space b),
      (∑ w, μ.real ((X+T) ⁻¹' {w}) * (finrank K (U w) * Real.log 2 +
        2 * H[coset (U w) ∘ X ; μ[|(X+T) ⁻¹' {w}]])) ≤
        H[X | X+T ; μ] + 10 * (3*I[X : T ; μ] + 2*H[X+T ; μ] - H[X ; μ] - H[T ; μ]) := by
  let W := X+T
  have hw : Measurable W := hx.add ht
  let mass (w : Space b) := μ.real (W ⁻¹' {w})
  let ν (w : Space b) := μ[|W ⁻¹' {w}]
  have each (w : Space b) :
      ∃ U : Submodule K (Space b),
        mass w * (finrank K U * Real.log 2 + 2 * H[coset U ∘ X ; ν w]) ≤
          mass w * H[X ; ν w] + 10 * (mass w * rdist X T (ν w) (ν w)) := by
    by_cases zero : mass w = 0
    · exact ⟨⊥,by simp [zero]⟩
    have : IsProbabilityMeasure (ν w) := cond_isProbabilityMeasure_of_real zero
    have eq : T =ᵐ[ν w] X + fun _ => w := by
      apply ae_cond_of_forall_mem (hw (measurableSet_singleton _))
      intro ω hω
      change X ω + T ω = w at hω
      change T ω = X ω + w
      rw [← hω,← add_assoc,← two_smul K,show (2:K) = 0 by decide,zero_smul,zero_add]
    have he : rdist X T (ν w) (ν w) = rdist X X (ν w) (ν w) := by
      rw [IdentDistrib.rdist_congr_right hx.aemeasurable
        (IdentDistrib.of_ae_eq ht.aemeasurable eq),rdist_add_const hx hx]
    obtain ⟨U,hu⟩ := marton (ν w) hx
    refine ⟨U,?_⟩
    rw [he]
    have pos : 0 ≤ mass w := measureReal_nonneg
    linarith only [mul_le_mul_of_nonneg_left hu pos]
  choose U hU using each
  refine ⟨U,(sum_le_sum (s:=univ) fun w _ => hU w).trans ?_⟩
  have h := ent_bsg (μ:=μ) hx ht
  rw [integral_fintype .of_finite] at h
  have mass_eq (w : Space b) : (μ.map (X+T)).real {w} = mass w :=
    map_measureReal_apply hw (measurableSet_singleton w)
  simp only [smul_eq_mul] at h
  rw [sum_add_distrib,← mul_sum,condEntropy_eq_sum_fintype X W μ hw]
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (le_trans ?_ h) (by norm_num))
  refine sum_le_sum fun w _ => le_of_eq ?_
  change mass w * _ = (μ.map (X+T)).real {w} * _
  rw [mass_eq]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Table
/-!
# Subspaces for a classical channel

The table q is the conditional law of the second outcome given the
first. We choose a posterior distribution and a subspace for each sum.
The posterior distributions average back to the input law.
-/
noncomputable section
namespace EntanglementCost.Binary.Law
open MeasureTheory ProbabilityTheory Finset Module
open scoped Classical
variable {b : ℕ} (p : Law (Space b)) (q : Space b → Law (Space b))

abbrev Quot (U : Submodule K (Space b)) := HasQuotient.Quotient (Space b) U.toAddSubgroup

scoped instance cosetFinite (U : Submodule K (Space b)) : Fintype (Quot U) :=
  Fintype.ofFinite _

scoped instance cosetSingleton (U : Submodule K (Space b)) : MeasurableSingletonClass (Quot U) :=
  ⟨fun _ => measurableSet_quotient.mpr .of_discrete⟩

def projected (U : Submodule K (Space b)) : ℝ := (p.push (coset U)).H

private theorem table :
    let μ := (p.joint q).measure
    let X : Space b × Space b → Space b := Prod.fst
    let T : Space b × Space b → Space b := Prod.snd
    H[X ; μ] = p.H ∧ H[T ; μ] = (p.mix q).H ∧
    H[X+T ; μ] = (p.shift q).H ∧ I[X : T ; μ] = p.info q ∧
    H[X | X+T ; μ] = (p.joint q).H - (p.shift q).H := by
  intro μ X T
  have x : H[X ; μ] = p.H := ((p.joint q).ent Prod.fst).trans (congrArg H (p.first q))
  have t : H[T ; μ] = (p.mix q).H := ((p.joint q).ent Prod.snd).trans (congrArg H (p.second q))
  have w : H[X+T ; μ] = (p.shift q).H := (p.joint q).ent (X+T)
  have both : H[⟨X,T⟩ ; μ] = (p.joint q).H := (p.joint q).ent_id
  refine ⟨x,t,w,?_,?_⟩
  · rw [mutualInfo_def,x,t,both]; rfl
  · have hx : Measurable X := .of_discrete
    have ht : Measurable T := .of_discrete
    let W : Space b × Space b → Space b := X + T
    have hw : Measurable W := hx.add ht
    let f (z : Space b × Space b) := (X z,W z)
    have inj : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨u,v⟩ e
      change (x,x+y) = (u,u+v) at e
      obtain ⟨rfl,h⟩ := Prod.mk.inj e
      rw [add_left_cancel h]
    have he : H[⟨X,W⟩ ; μ] = (p.joint q).H :=
      (entropy_comp_of_injective μ measurable_id f inj).trans (p.joint q).ent_id
    have : FiniteRange W := ⟨Set.toFinite _⟩
    have : FiniteRange X := ⟨Set.toFinite _⟩
    exact (chain_rule'' (S:=Space b) (T:=Space b) (Y:=W) (X:=X) μ hx hw).trans (congrArg₂ (· - ·) he w)

theorem coset_comparison (U : Submodule K (Space b)) :
    (p.mix q).projected U - p.projected U ≤ p.score q - p.H := by
  let μ := (p.joint q).measure
  let X : Space b × Space b → Space b := Prod.fst
  let T : Space b × Space b → Space b := Prod.snd
  have hx : Measurable X := .of_discrete
  have ht : Measurable T := .of_discrete
  obtain ⟨x,_,w,i,_⟩ := p.table q
  have h := quotient_le μ hx ht U
  have eq (f : Space b × Space b → Space b) (hf : Measurable f) :
      H[coset U ∘ f ; μ] = ((p.joint q).push f).projected U := by
    have e : (p.joint q).push f = distribution μ f hf := ext ((p.joint q).push_p f)
    rw [e]
    exact ent_eq _ (.of_discrete) (distributed μ hf (coset U))
  rw [eq T ht,eq X hx,p.second,p.first,x,w,i] at h
  unfold score
  linarith only [h]

theorem select :
    ∃ (a : Space b → Law (Space b)) (U : Space b → Submodule K (Space b)),
      (p.shift q).mix a = p ∧
      (∑ w, (p.shift q).p w * (a w).H) = (p.joint q).H - (p.shift q).H ∧
      (∑ w, (p.shift q).p w * (finrank K (U w) * Real.log 2 +
        2 * (a w).projected (U w))) ≤
        (p.joint q).H - (p.shift q).H + 10 * (2 * p.score q - (p.joint q).H) := by
  let μ := (p.joint q).measure
  let X : Space b × Space b → Space b := Prod.fst
  let T : Space b × Space b → Space b := Prod.snd
  have hx : Measurable X := .of_discrete
  have ht : Measurable T := .of_discrete
  have hw : Measurable (X+T) := hx.add ht
  obtain ⟨x,t,w,i,j⟩ := p.table q
  obtain ⟨U,hu⟩ := after_sum μ hx ht
  obtain ⟨a,mix,avg,points⟩ := disintegrate μ hx hw
  have ex : distribution μ X hx = p := (ext ((p.joint q).push_p X)).symm.trans (p.first q)
  have ew : distribution μ (X+T) hw = p.shift q := (ext ((p.joint q).push_p (X+T))).symm
  rw [ew,ex] at mix
  rw [ew,j] at avg
  refine ⟨a,U,mix,avg,le_trans ?_ (hu.trans ?_)⟩
  · refine sum_le_sum fun v _ => le_of_eq ?_
    rw [← ew]
    let m := μ.real ((X+T) ⁻¹' {v})
    let ν := μ[|(X+T) ⁻¹' {v}]
    change m * _ = m * _
    by_cases hz : m = 0
    · rw [hz,zero_mul,zero_mul]
    have : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_real hz
    have he : a v = distribution ν X hx := ext (points v hz)
    rw [he,projected,ent_eq ν ((show Measurable (coset (U v)) from .of_discrete).comp hx)
      (distributed ν hx (coset (U v)))]
  · rw [x,t,w,i,j]
    unfold score info
    exact le_of_eq (by ring)

end EntanglementCost.Binary.Law

end

-- EntanglementCost.Binary.Simulation
/-!
# Using all three axes on one posterior law

Fix the first basis. The rows of the three channels are measured on
the same conditional states. We can therefore average the rank bound
row by row. The posterior law for X changes with the simulated sum,
but the rows stay fixed, and concavity recovers the original law.
-/
noncomputable section
namespace EntanglementCost.Binary.Law
open Module Finset
open scoped Classical
variable {b : ℕ}
  (q : Fin 3 → Space b → Law (Space b))

theorem project_mix (a : Law (Space b)) (r : Space b → Law (Space b))
    (U : Submodule K (Space b)) :
    ∑ i, a.p i * (r i).projected U ≤ (a.mix r).projected U := by
  let f := coset U
  have e : (a.mix r).push f = a.mix (fun i => (r i).push f) := by
    ext x
    simp only [push,mix,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp [sum_ite_irrel]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i = x <;> simp [hi]
  unfold projected
  rw [e]
  exact a.concave _

def ThreeAxes : Prop :=
  ∀ (x : Space b) (U : Submodule K (Space b)),
    5 * b * Real.log 2 ≤ 9 * (finrank K U * Real.log 2) +
      6 * ∑ l, (q l x).projected U

theorem fixed_space (rank : ThreeAxes q) (a : Law (Space b)) (U : Submodule K (Space b)) :
    5 * b * Real.log 2 ≤ 9 * (finrank K U * Real.log 2 + 2 * a.projected U) +
      6 * (∑ l, a.score (q l)) - 18 * a.H := by
  have h := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (rank x U) (a.pos x)
  rw [← sum_mul,a.total,one_mul] at h
  simp only [mul_add,sum_add_distrib,← sum_mul,a.total,one_mul,
    mul_left_comm (a.p _) (6:ℝ)] at h
  have step (l : Fin 3) : (∑ x, a.p x * (q l x).projected U) ≤
      a.score (q l) + (a.projected U - a.H) := by
    linarith only [a.project_mix (q l) U,a.coset_comparison (q l) U]
  have k := sum_le_sum (s:=univ) fun l _ => step l
  rw [sum_comm,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  push_cast at k
  have dist (x : Space b) : a.p x * (∑ l, (q l x).projected U) =
      ∑ l, a.p x * (q l x).projected U := mul_sum _ _ _
  simp only [dist] at h
  rw [← mul_sum] at h
  linarith only [h,k]

theorem simulate (rank : ThreeAxes q) (p : Law (Space b)) (k : Fin 3) :
    5 * b * Real.log 2 ≤ 189 * p.score (q k) - 99 * (p.joint (q k)).H +
      6 * ∑ l, p.score (q l) := by
  let m := p.shift (q k)
  obtain ⟨a,U,back,avg,sel⟩ := p.select (q k)
  have each (w : Space b) : 5 * b * Real.log 2 ≤
      9 * (finrank K (U w) * Real.log 2 + 2 * (a w).projected (U w)) +
      6 * (∑ l, (a w).score (q l)) - 18 * (a w).H := fixed_space q rank _ _
  have s := sum_le_sum (s:=univ) fun w _ => mul_le_mul_of_nonneg_left (each w) (m.pos w)
  have e (l : Fin 3) : ∑ w, m.p w * (a w).score (q l) ≤ p.score (q l) := by
    have t := mean_score m a (q l)
    change m.mix a = p at back
    rw [back] at t
    exact t
  have r := sum_le_sum (s:=univ) fun l _ => e l
  rw [sum_comm] at r
  let D (w : Space b) := finrank K (U w) * Real.log 2 + 2 * (a w).projected (U w)
  have alg (w : Space b) :
      m.p w * (9 * D w + 6 * (∑ l, (a w).score (q l)) - 18 * (a w).H) =
      9 * (m.p w * D w) + 6 * (∑ l, m.p w * (a w).score (q l)) -
        18 * (m.p w * (a w).H) := by rw [← mul_sum]; ring
  change (∑ w, m.p w * (5 * b * Real.log 2)) ≤
    ∑ w, m.p w * (9 * D w + 6 * (∑ l, (a w).score (q l)) - 18 * (a w).H) at s
  rw [← sum_mul,m.total,one_mul,sum_congr rfl (fun w _ => alg w),sum_sub_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at s
  have w : (p.shift (q k)).H ≤ p.score (q k) :=
    le_add_of_nonneg_right (info_nonneg _ _)
  unfold D m at s
  unfold m at r
  linarith only [s,r,w,sel,avg]

theorem three_score (rank : ThreeAxes q) (p : Law (Space b)) :
    5 * b * Real.log 2 + 33 * (∑ l, (p.joint (q l)).H) ≤ 69 * ∑ l, p.score (q l) := by
  have h := sum_le_sum (s:=univ) fun k _ => simulate q rank p k
  rw [sum_const,sum_add_distrib,sum_const,sum_sub_distrib,← mul_sum,← mul_sum,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  push_cast at h
  linarith only [h]

end EntanglementCost.Binary.Law

end


