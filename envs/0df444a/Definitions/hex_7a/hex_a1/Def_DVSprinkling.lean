-- Prove2me | Definitions.hex_7a.hex_a1.Def_DVSprinkling
-- name    : DVSprinkling
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:50:00.951023+00:00
-- url     : https://prove2.me/theorems/7aa138a2-0a93-5739-ba32-538e5cdfeb6e
-- title:
--   Random enlargement and the geometry of masks
-- statement:
--   Coordinates are added to a mask by independent inclusion. The exposure counts and entropy increments control the enlarged mask. Regular masks carry a decomposition into coordinates that permit simultaneous queries.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.Contact, CapacityGap.ExteriorTwirl, CapacityGap.MaskChains, CapacityGap.MaskCounts.

import Definitions.hex_70.hex_7d.Def_DVCollision
import Definitions.hex_51.hex_fd.Def_DVForms
import Definitions.hex_17.hex_3c.Def_DVFourier
import Definitions.hex_b8.hex_e7.Def_DVLaw
import Definitions.hex_0a.hex_36.Def_DVWidths
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Trace
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

section

/- CapacityGap.Contact -/
namespace Nonadditivity.Contact

/-- The normalized Bernoulli divergence in nats. -/
noncomputable def binaryKL (v w : ℝ) : ℝ :=
  v * Real.log (v / w) + (1-v) * Real.log ((1-v)/(1-w))

/-- At the optimum the two individual ceiling terms add exactly to the Bell
rate per coordinate. A strict gap requires extra information on an individual
channel. -/
theorem bellContact (k u : ℝ) (hk : 0 ≤ k) (hu : 0 < u) (hu' : u < 1) :
    let v := u*(1+k*u)/(1+k*u^2)
    binaryKL v u + Real.log (1+k*u^2)/2 + Real.log (1+k*u^2)/2 = v * Real.log (1+k*u) := by
  let v := u*(1+k*u)/(1+k*u^2)
  change binaryKL v u + _ + _ = v * _
  have hD : 0 < 1+k*u^2 := by positivity
  have hK : 0 < 1+k*u := by positivity
  have ha : v/u = (1+k*u)/(1+k*u^2) := by dsimp [v]; field_simp
  have hb : (1-v)/(1-u) = 1/(1+k*u^2) := by
    dsimp [v]
    field_simp [(sub_pos.mpr hu').ne']
    ring
  rw [binaryKL, ha, hb, Real.log_div hK.ne' hD.ne', Real.log_div one_ne_zero hD.ne', Real.log_one]
  ring

end Nonadditivity.Contact

end

section

/- CapacityGap.ExteriorTwirl -/
noncomputable section
namespace Nonadditivity.ExteriorTwirl
open Channels
open scoped Matrix
variable {m r p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

def extend (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (x : Fin r → ZMod p) :
    Fin m → ZMod p := fun i => if hi : i ∈ S then 0 else x (e.symm ⟨i,hi⟩)

def liftMask (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (b : Fin r → Bool) :
    Fin m → Bool := fun i => if hi : i ∈ S then true else b (e.symm ⟨i,hi⟩)

omit [NeZero p] in
theorem extend_add (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S}) (x y : Fin r → ZMod p) :
    extend S e (x+y) = extend S e x + extend S e y := by
  funext i; by_cases h : i ∈ S <;> simp [extend,h]

theorem uniform_pullback {G K T : Type*} [Fintype G] [Fintype K] [Fintype T]
    [Nonempty G] [Nonempty K] [Nonempty T] (e : G ≃ K × T)
    (u : T → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) :
    (KrausChannel.uniformUnitary (fun g => u (e g).2)).map X =
      (KrausChannel.uniformUnitary u).map X := by
  let h (x : T) := (u x : Matrix d d ℂ) * X * (u x : Matrix d d ℂ)ᴴ
  have hc : Fintype.card G = Fintype.card K * Fintype.card T := by
    simpa using! Fintype.card_congr e
  have gm : (∑ g, h (e g).2) = (Fintype.card K) • ∑ t, h t := by
    rw [e.sum_comp (fun kt => h kt.2),Fintype.sum_prod_type]
    simp
  simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, ← Finset.smul_sum]
  change _ • (∑ g, h (e g).2) = _ • ∑ t, h t
  rw [gm,hc]
  rw [← Nat.cast_smul_eq_nsmul ℂ _ _, smul_smul]
  congr 1
  push_cast
  field_simp [Fintype.card_ne_zero]

theorem conditional_map (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (b : Fin r → Bool) (X : Matrix d d ℂ) :
    (MaskAction.conditionalChannel (liftMask S e b) U).map X =
      (MaskAction.conditionalChannel b (fun x => U (extend S e x))).map X := by
  classical
  let split := (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => ZMod p)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl (ZMod p))))
  have out (y : Fin m → ZMod p) (j : Fin r) : (split y).2 j = y (e j).1 := rfl
  have maps (y : Fin m → ZMod p) : MaskAction.erase (liftMask S e b) y =
      extend S e (MaskAction.erase b (split y).2) := by
    funext i
    by_cases h : i ∈ S
    · simp [MaskAction.erase,liftMask,extend,h]
    · simp [MaskAction.erase,liftMask,extend,h,out]
  let u (x : Fin r → ZMod p) := U (extend S e (MaskAction.erase b x))
  have same : (fun y => U (MaskAction.erase (liftMask S e b) y)) = fun y => u (split y).2 :=
    funext fun y => congrArg U (maps y)
  change (KrausChannel.uniformUnitary _).map X = (KrausChannel.uniformUnitary u).map X
  rw [same]
  exact uniform_pullback split u X

end Nonadditivity.ExteriorTwirl

end
end

section

/- CapacityGap.MaskChains -/
noncomputable section
namespace Nonadditivity.MaskChains
variable {I : Type*} [DecidableEq I]
open Finset

theorem nested_cost (f : Finset I → ℝ) (C : ℝ) (step : ∀ (a : Finset I) i, i ∉ a →
    0 ≤ f (insert i a)-f a ∧ f (insert i a)-f a ≤ C)
    (s t : Finset I) (sub : s ⊆ t) :
    0 ≤ f t - f s ∧ f t - f s ≤ ((t.card-s.card : ℕ):ℝ)*C := by
  induction t using Finset.strongInductionOn
  rename_i t ih
  by_cases eq : s=t
  · simp [eq]
  obtain ⟨i,hi,sub'⟩ := ssubset_iff_exists_subset_erase.mp (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  have first := ih _ (erase_ssubset hi) sub'
  have next := step (t.erase i) i (notMem_erase _ _)
  rw [insert_erase hi] at next
  have hcard := card_erase_add_one hi
  have hsub := card_le_card sub'
  have shift : ((t.card-s.card:ℕ):ℝ)=(((t.erase i).card-s.card:ℕ):ℝ)+1 := by
    exact_mod_cast (by omega : t.card-s.card=(t.erase i).card-s.card+1)
  rw [shift,add_mul,one_mul]
  constructor <;> linarith only [first.1,first.2,next.1,next.2]

end Nonadditivity.MaskChains

end
end

section

/- CapacityGap.MaskCounts -/
noncomputable section
namespace Nonadditivity.MaskCounts
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def indicator (i : Fin m) (b : Mask) : ℝ := if b i then 1 else 0
def count (b : Mask) : ℝ := ∑ i, indicator i b

theorem count_eq_card (b : Mask) : count b = (univ.filter (fun i => b i=true)).card := by
  simp [count,indicator]

theorem one (v : ℝ) (i : Fin m) : mean (indicator i) v = v := by
  simpa [mean,bit,indicator] using! Tilt.supportSurvival v ({i}:Finset (Fin m))

theorem two (v : ℝ) (i j : Fin m) (h : i ≠ j) :
    mean (fun b => indicator i b*indicator j b) v = v^2 := by
  have q := Tilt.supportSurvival v ({i,j}:Finset (Fin m))
  rw [Finset.card_pair h] at q
  rw [← q]
  apply sum_congr rfl
  intro b _
  cases hi : b i <;> cases hj : b j <;> simp [indicator,hi,hj,bit]

theorem normalized (v : ℝ) : (∑ b : Mask, ∏ i, bit v (b i)) = 1 := by
  simpa [bit] using! Tilt.supportSurvival v (∅:Finset (Fin m))

theorem first (v : ℝ) : mean (count (m:=m)) v = m*v := by
  simp only [mean,count,Finset.mul_sum]
  rw [sum_comm]
  change (∑ i : Fin m, mean (indicator i) v) = _
  simp [one]

theorem variance (v : ℝ) : mean (fun b : Mask => (count b-(m:ℝ)*v)^2) v = m*v*(1-v) := by
  have centered (b : Mask) : count b-(m:ℝ)*v = ∑ i, (indicator i b-v) := by
    simp [count,sum_sub_distrib]
  have cross (i j : Fin m) : mean (fun b => (indicator i b-v)*(indicator j b-v)) v =
      if i=j then v*(1-v) else 0 := by
    have expand (b : Mask) : (indicator i b-v)*(indicator j b-v) =
        indicator i b*indicator j b-indicator i b*v-indicator j b*v+v^2 := by ring
    simp only [mean,expand,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← mul_assoc,← Finset.sum_mul,normalized,one_mul]
    have a := one v i
    have c := one v j
    unfold mean at a c
    by_cases eq : i=j
    · subst j
      have idem (b : Mask) : (∏ t,bit v (b t))*indicator i b*indicator i b =
          (∏ t,bit v (b t))*indicator i b := by cases hi : b i <;> simp [indicator,hi]
      simp only [idem,a,if_true]; ring
    · have pair := two v i j eq
      unfold mean at pair
      simp only [← mul_assoc] at pair
      rw [if_neg eq,pair,a,c]
      ring
  have expand (b : Mask) : (count b-(m:ℝ)*v)^2 =
      ∑ i, ∑ j, (indicator i b-v)*(indicator j b-v) := by
    rw [centered,pow_two,Finset.sum_mul]
    simp only [Finset.mul_sum]
  unfold mean
  simp only [expand,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f := fun b j =>
    (∏ i,bit v (b i))*((indicator _ b-v)*(indicator j b-v)))]
  change (∑ i : Fin m, ∑ j, mean (fun b => (indicator i b-v)*(indicator j b-v)) v) = _
  simp [cross,mul_assoc]

theorem tail {v a : ℝ} (hv : v∈Set.Icc 0 1) (ha : 0<a) :
    a^2 * mean (fun b : Mask => if a ≤ |count b-(m:ℝ)*v| then 1 else 0) v ≤ m*v*(1-v) := by
  rw [← variance v]
  unfold mean
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  have w : 0 ≤ ∏ i, bit v (b i) := prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2]
  dsimp only
  by_cases large : a ≤ |count b-(m:ℝ)*v|
  · rw [if_pos large,mul_one,mul_comm]
    apply mul_le_mul_of_nonneg_left _ w
    have pow := pow_le_pow_left₀ ha.le large 2
    simpa using! pow
  · simp [large,mul_nonneg w (sq_nonneg _)]

end Nonadditivity.MaskCounts

end
end

section

/- CapacityGap.MaskedPurity -/
noncomputable section
namespace Nonadditivity.MaskedPurity

open Entropy
open scoped Matrix ComplexConjugate ComplexOrder

variable {d V : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
  [Fintype V] [Nonempty V] [DecidableEq V]

/-- A family of actual conditional density matrices with the Weyl mask
action has its mean entropy deficit bounded by the radial moment. -/
theorem entropyFromMaskedCoefficients {m : ℕ} (W : V → Matrix d d ℂ)
    (hcard : Fintype.card V = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (ρ : DensityMatrix d) (σ : (Fin m → Bool) → DensityMatrix d)
    (support : V → Finset (Fin m))
    (hmask : ∀ b i, ((σ b).matrix * W i).trace =
      if ∀ j ∈ support i, b j = true then (ρ.matrix * W i).trace else 0)
    {v w R : ℝ} (hv : 0 < v) (hv' : v < 1) (hw : 0 < w) (hw' : w < 1)
    (hmoment : (∑ i, w ^ (support i).card * Complex.normSq (ρ.matrix * W i).trace) ≤ Real.exp R) :
    (∑ b, Tilt.maskMass v b * (Real.log (Fintype.card d) - (σ b).vonNeumann)) ≤
      (m:ℝ) * (v * Real.log (v/w) + (1-v) * Real.log ((1-v)/(1-w))) + R := by
  let a := fun i => Complex.normSq (ρ.matrix * W i).trace
  have hpurity (b : Fin m → Bool) :
      (∑ i, (if ∀ j ∈ support i, b j = true then (1:ℝ) else 0) * a i) =
      (Fintype.card d : ℝ) * (σ b).purity := by
    rw [parseval W hcard horth]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmask]
    split_ifs <;> simp [a]
  have hd : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  apply Tilt.entropyDeficitFromMoment support a _ hv hv' hw hw' _ _ hmoment
  · intro b
    rw [hpurity]
    exact mul_pos hd (σ b).purity_pos
  · intro b
    rw [hpurity, Real.log_mul hd.ne' (σ b).purity_pos.ne']
    linarith only [(σ b).vonNeumann_ge_neg_log_purity]

open scoped Kronecker Matrix.Norms.L2Operator

end Nonadditivity.MaskedPurity

end
end

section

/- CapacityGap.MaskIncrement -/
noncomputable section
namespace Nonadditivity.MaskIncrement
open Entropy Channels Affinity
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem log_cfc (b : DensityMatrix d) : logState b = cfc Real.log b.matrix := by
  rw [b.positive.isHermitian.cfc_eq]
  rfl

theorem entropy_of_erase {G : Type*} [Fintype G] [Nonempty G]
    (U : G → unitary (Matrix d d ℂ)) (a b : DensityMatrix d)
    (hb : (KrausChannel.uniformUnitary U).map a.matrix = b.matrix)
    (hf : ∀ y, Collision.translate U y b.matrix = b.matrix) :
    relativeEntropy a b = b.vonNeumann - a.vonNeumann := by
  have each (y : G) : (Collision.translate U y a.matrix * logState b).trace =
      (a.matrix * logState b).trace := by
    let V : Matrix d d ℂ := U y
    have unit : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
    have cb : Commute b.matrix V := by
      have hh := congrArg (· * V) (hf y)
      change V * b.matrix * Vᴴ * V = b.matrix * V at hh
      simp only [Matrix.mul_assoc, unit, Matrix.mul_one] at hh
      exact hh.symm
    have cm : Commute (logState b) V := (log_cfc b) ▸ cb.cfc_real Real.log
    change (V * a.matrix * Vᴴ * logState b).trace = _
    calc
      _ = (V * (a.matrix * (Vᴴ * logState b))).trace := by simp only [Matrix.mul_assoc]
      _ = (a.matrix * (Vᴴ * (logState b * V))).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [cm.eq, ← Matrix.mul_assoc (Vᴴ), unit, Matrix.one_mul]
  have htrace : (b.matrix * logState b).trace = (a.matrix * logState b).trace := by
    rw [← hb, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    change (∑ y, ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
      (Collision.translate U y a.matrix * logState b).trace) = _
    simp only [each, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    simp [Fintype.card_ne_zero]
  rw [relativeEntropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← htrace, same_log, same_log]
  simp only [DensityMatrix.vonNeumann, shannon]
  ring

/-- The divergence of the two actual flagged-channel branches equals their
entropy increment, for every mask, coordinate, and input density. -/
theorem adjacent_entropy [Nonempty d] {p m : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ * W j).trace = if i = j then (Fintype.card d : ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • W v)
    (hmul : ∀ y z, ∃ c : ℂ, Complex.normSq c = 1 ∧
      (U y : Matrix d d ℂ) * U z = c • (U (y+z) : Matrix d d ℂ))
    (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let s := fun (r : Bool) => (MaskAction.conditionalChannel (Function.update b i r) U).output ρ
    relativeEntropy (s true) (s false) = (s false).vonNeumann - (s true).vonNeumann := by
  let e (k : Fin m) := decide (k ≠ i)
  let u (y : Fin m → ZMod p) := U (MaskAction.erase e y)
  let s (r : Bool) := (MaskAction.conditionalChannel (Function.update b i r) U).output ρ
  have comp : (fun k => e k && Function.update b i true k) = Function.update b i false := by
    funext k
    by_cases h : k = i
    · subst k; simp [e]
    · simp [e,h,Function.update_of_ne]
  have hd := MaskIntersection.compose U W hcard horth hconj e (Function.update b i true) ρ
  rw [comp] at hd
  have hm : (KrausChannel.uniformUnitary u).map (s true).matrix = (s false).matrix :=
    congrArg DensityMatrix.matrix hd
  apply entropy_of_erase u _ _ hm
  intro y
  rw [← hm]
  apply Collision.conjugate_average u
  intro x z X
  change Collision.translate U _ (Collision.translate U _ _) = Collision.translate U _ _
  rw [Collision.translate_add U hmul]
  congr 1
  funext k
  cases h : e k <;> simp [MaskAction.erase,h]

end Nonadditivity.MaskIncrement

end
end

section

/- CapacityGap.MaskLipschitz -/
noncomputable section
namespace Nonadditivity.MaskLipschitz
open Channels Entropy
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem adjacent {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (b : Fin m → Bool) (i : Fin m) (ρ : DensityMatrix d) :
    let s := fun (v : Bool) => ((MaskAction.conditionalChannel (Function.update b i v) U).output ρ).vonNeumann
    0 ≤ s false - s true ∧ s false - s true ≤ Real.log p := by
  let a (j : Fin m) := decide (j ≠ i)
  let s (v : Bool) := (MaskAction.conditionalChannel (Function.update b i v) U).output ρ
  let u (t : ZMod p) := U (Pi.single i t)
  let split := (Equiv.funSplitAt i (ZMod p)).trans (Equiv.prodComm _ _)
  have pi (y : Fin m → ZMod p) : MaskAction.erase a y = Pi.single i (split y).2 := by
    funext j
    by_cases h : j=i
    · subst j; simp [MaskAction.erase,a,split,Equiv.funSplitAt,Equiv.piSplitAt]
    · simp [MaskAction.erase,a,h]
  have same : (fun y => U (MaskAction.erase a y)) = fun y => u (split y).2 :=
    funext fun y => congrArg U (pi y)
  have comp : (fun j => a j && Function.update b i true j) = Function.update b i false := by
    funext j; by_cases hj : j=i
    · subst j; simp [a]
    · simp [a,hj,Function.update_of_ne]
  have eq := MaskIntersection.compose U W hcard horth hconj a (Function.update b i true) ρ
  rw [comp] at eq
  have matrixEq := congrArg DensityMatrix.matrix eq
  change (KrausChannel.uniformUnitary _).map (s true).matrix = (s false).matrix at matrixEq
  rw [same,ExteriorTwirl.uniform_pullback] at matrixEq
  have eq' : (KrausChannel.uniformUnitary u).output (s true) = s false := DensityMatrix.ext matrixEq
  have bound := uniform_cost u (s true)
  dsimp only at bound
  rw [eq',ZMod.card] at bound
  change 0 ≤ (s false).vonNeumann - (s true).vonNeumann ∧ _
  constructor <;> linarith only [bound.1,bound.2]

theorem nested {m p : ℕ} [NeZero p]
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (W : (Fin m → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ i j, ((W i)ᴴ*W j).trace = if i=j then (Fintype.card d:ℂ) else 0)
    (hconj : ∀ y v, (U y : Matrix d d ℂ)ᴴ * W v * (U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (ρ : DensityMatrix d)
    (s t : Finset (Fin m)) (hst : s ⊆ t) :
    let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
    0 ≤ S s-S t ∧ S s-S t ≤ ((t.card-s.card : ℕ):ℝ)*Real.log p := by
  let S := fun a : Finset (Fin m) => ((MaskAction.conditionalChannel (fun i => decide (i∈a)) U).output ρ).vonNeumann
  have step (a : Finset (Fin m)) (i : Fin m) (hi : i∉a) :
      0 ≤ -S (insert i a)-(-S a) ∧ -S (insert i a)-(-S a) ≤ Real.log p := by
    let b (j : Fin m) := decide (j∈a)
    have on : Function.update b i true = fun j => decide (j∈insert i a) := by
      funext j; by_cases eq : j=i
      · subst j; simp
      · simp [b,eq,Function.update_of_ne]
    have off : Function.update b i false = b := by
      have h : b i=false := by simp [b,hi]
      rw [← h,Function.update_eq_self]
    have h := adjacent U W hcard horth hconj b i ρ
    dsimp only at h
    rw [on,off] at h
    change 0 ≤ S a-S (insert i a) ∧ _ ≤ _ at h
    constructor <;> linarith only [h.1,h.2]
  have h := MaskChains.nested_cost (fun a => -S a) (Real.log p) step s t hst
  change 0 ≤ S s-S t ∧ S s-S t ≤ _
  constructor <;> linarith only [h.1,h.2]

end Nonadditivity.MaskLipschitz

end
end

section

/- CapacityGap.SprinkledMask -/
noncomputable section
namespace Nonadditivity.SprinkledMask
open MaskDerivative Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def joinMask (b c : Mask) : Mask := fun i => b i || c i

theorem join_update (b c : Mask) (i : Fin m) (v : Bool) :
    joinMask b (Function.update c i v) = Function.update (joinMask b c) i (b i || v) := by
  funext j
  by_cases h : j=i
  · subst j; simp [joinMask]
  · simp [joinMask,h,Function.update_of_ne]

theorem anchor_increment (f : Mask → ℝ) (b c : Mask) (i : Fin m) :
    increment (fun z => f (joinMask b z)) i c =
      if b i then 0 else increment f i (joinMask b c) := by
  unfold increment
  simp only [join_update]
  cases h : b i <;> simp

theorem anchor_convex (f : Mask → ℝ) (h : ∀ i j c, i ≠ j → 0 ≤ increment (increment f i) j c)
    (b : Mask) : ConvexOn ℝ (Set.Icc 0 1) (mean (fun c => f (joinMask b c))) := by
  apply mean_convex
  intro i j c hij
  change 0 ≤ increment (fun z => increment (fun a => f (joinMask b a)) i z) j c
  simp_rw [anchor_increment]
  cases b i <;> simp only [Bool.false_eq_true,if_false,if_true]
  · rw [anchor_increment]
    cases hj : b j <;> simp [h i j _ hij]
  · simp [increment]

def sprinkled (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :=
  mean (fun b => mean (fun c => f (joinMask (core b) c)) s) l

private theorem mass_nonneg {v : ℝ} (hv : v∈Set.Icc 0 1) (b : Mask) :
    0 ≤ ∏ i, bit v (b i) := prod_nonneg fun i _ => by cases b i <;> simp [bit,hv.1,sub_nonneg.mpr hv.2]

theorem convex (f : Mask → ℝ) (core : Mask → Mask) (l : ℝ) (hl : l∈Set.Icc 0 1)
    (h : ∀ i j c, i≠j → 0 ≤ increment (increment f i) j c) :
    ConvexOn ℝ (Set.Icc 0 1) (sprinkled f core l) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  let F (c : Mask) (s : ℝ) := mean (fun z => f (joinMask (core c) z)) s
  let w (c : Mask) := ∏ i, bit l (c i)
  change (∑ c, w c*F c (a*x+b*y)) ≤ a*(∑ c, w c*F c x)+b*(∑ c, w c*F c y)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have point : F c (a*x+b*y) ≤ a*F c x+b*F c y := (anchor_convex f h (core c)).2 hx hy ha hb hab
  calc
    _ ≤ w c*(a*F c x+b*F c y) := mul_le_mul_of_nonneg_left point (mass_nonneg hl c)
    _ = _ := by ring

end Nonadditivity.SprinkledMask

end
end

section

/- CapacityGap.PhysicalSprinkling -/
noncomputable section
namespace Nonadditivity.PhysicalSprinkling
open Entropy Channels Finset MaskDerivative SprinkledMask Contact
open scoped Matrix
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool
local notation "V" => Fin m → ZMod p

def sites (b : Mask) := univ.filter fun i => b i=true
def bits (s : Finset (Fin m)) : Mask := fun i => decide (i∈s)

theorem bits_sites (b : Mask) : bits (sites b) = b := by funext i; simp [bits,sites]
theorem sites_bits (a : Finset (Fin m)) : sites (bits a)=a := by ext i; simp [bits,sites]
theorem sites_join (a b : Mask) : sites (joinMask a b) = sites a ∪ sites b := by ext i; simp [sites,joinMask]

structure System (p m : ℕ) (d : Type*) [NeZero p] [Fintype d] [DecidableEq d] where
  U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)
  W : (Fin m → ZMod p) → Matrix d d ℂ
  card : Fintype.card (Fin m → ZMod p) = Fintype.card d ^ 2
  orth : ∀ v w, ((W v)ᴴ*W w).trace = if v=w then (Fintype.card d:ℂ) else 0
  conj : ∀ y v, (U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ) =
    ZMod.stdAddChar (∑ i, y i*v i) • W v
  mul : ∀ y z, ∃ c : ℂ, Complex.normSq c=1 ∧ (U y : Matrix d d ℂ)*U z=c • (U (y+z):Matrix d d ℂ)

variable (P : System p m d) (ρ : DensityMatrix d)
def state (b : Mask) := (MaskAction.conditionalChannel b P.U).output ρ
def deficit (b : Mask) := Real.log (Fintype.card d)-(state P ρ b).vonNeumann

theorem cost (core : Mask → Finset (Fin m)) (hcore : ∀ b, sites b ⊆ core b)
    (r : ℕ) (hr : ∀ b, (core b).card-(sites b).card ≤ r) (b c : Mask) :
    let gap := deficit P ρ (joinMask (bits (core b)) c)-deficit P ρ (joinMask b c)
    0 ≤ gap ∧ gap ≤ (r:ℝ)*Real.log p := by
  let a := joinMask b c
  let z := joinMask (bits (core b)) c
  have incl : sites a ⊆ sites z := by
    simp only [a,z,sites_join,sites_bits]
    exact Finset.union_subset_union (hcore b) (Subset.rfl)
  have diff : sites z \ sites a ⊆ core b \ sites b := by
    simp only [a,z,sites_join,sites_bits]
    intro x hx
    simp only [mem_sdiff,mem_union,not_or] at hx ⊢
    exact ⟨hx.1.resolve_right hx.2.2,hx.2.1⟩
  have cnt := card_le_card diff
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset (hcore b)] at cnt
  have limit : (((sites z).card-(sites a).card:ℕ):ℝ) ≤ r := by exact_mod_cast cnt.trans (hr b)
  have bound := MaskLipschitz.nested P.U P.W P.card P.orth P.conj ρ _ _ incl
  let A := fun x => (state P ρ (bits x)).vonNeumann
  change 0 ≤ A (sites a)-A (sites z) ∧ A (sites a)-A (sites z) ≤ _ at bound
  dsimp only [A] at bound
  simp only [bits_sites] at bound
  have logpos := Real.log_natCast_nonneg p
  change 0 ≤ deficit P ρ z-deficit P ρ a ∧ deficit P ρ z-deficit P ρ a ≤ _
  unfold deficit
  constructor <;> linarith only [bound.1,bound.2,mul_le_mul_of_nonneg_right limit logpos]

theorem radial_upper (k u v η : ℝ) (hv : 0<v) (hv' : v<1) (hu : 0<u) (hu' : u<1)
    (radial : (∑ w : V, u^(univ.filter (fun i => w i≠0)).card*Complex.normSq (ρ.matrix*P.W w).trace) ≤
      Real.exp ((m:ℝ)*(Real.log (1+k*u^2)/2+η))) :
    mean (deficit P ρ) v ≤ (m:ℝ)*(binaryKL v u+Real.log (1+k*u^2)/2+η) := by
  let sup (w : V) := univ.filter fun i => w i≠0
  have mask (b : Mask) (w : V) : ((state P ρ b).matrix*P.W w).trace =
      if ∀ i ∈ sup w, b i=true then (ρ.matrix*P.W w).trace else 0 := by
    simpa [state,sup] using! MaskAction.conditional_coefficient P.U P.W P.conj b ρ.matrix w
  have h := MaskedPurity.entropyFromMaskedCoefficients P.W P.card P.orth ρ (state P ρ) sup mask hv hv' hu hu' radial
  change mean (deficit P ρ) v ≤ (m:ℝ)*binaryKL v u + (m:ℝ)*(Real.log (1+k*u^2)/2+η) at h
  linarith only [h]

theorem eligible_identity (b : Mask) (i : Fin m) (hi : b i=false) :
    Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ b) =
      deficit P ρ (Function.update b i true)-deficit P ρ b := by
  have h := MaskIncrement.adjacent_entropy P.U P.W P.card P.orth P.conj P.mul b i ρ
  change Affinity.relativeEntropy (state P ρ (Function.update b i true)) (state P ρ (Function.update b i false)) =
    (state P ρ (Function.update b i false)).vonNeumann-(state P ρ (Function.update b i true)).vonNeumann at h
  rw [← hi,Function.update_eq_self] at h
  unfold deficit
  linarith only [h]

end Nonadditivity.PhysicalSprinkling

end
end

section

/- CapacityGap.RegularMasks -/
noncomputable section
namespace Nonadditivity.RegularMasks
open MaskDerivative MaskCounts PhysicalSprinkling SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

def flip (b : Mask) : Mask := fun i => !(b i)
def query (b c : Mask) := flip (joinMask b c)
def added (b c : Mask) := flip (joinMask b (flip c))

theorem complement (f : Mask → ℝ) (v : ℝ) : mean (fun b => f (flip b)) v = mean f (1-v) := by
  let E : Mask ≃ Mask := ⟨flip,flip,fun b => by funext i; simp [flip],fun b => by funext i; simp [flip]⟩
  unfold mean
  rw [← E.sum_comp (fun b => (∏ i,bit v (b i))*f (flip b))]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ i,bit v (!(b i))) * f (flip (flip b)) = _
  rw [show flip (flip b)=b by funext i; simp [flip]]
  congr 1
  apply prod_congr rfl
  intro i _
  cases h : b i <;> simp [bit]

theorem query_law (f : Mask → ℝ) (l t : ℝ) :
    mean (fun b => mean (fun c => f (query b c)) t) l = mean f ((1-l)*(1-t)) := by
  change mean (fun b => mean (fun c => (fun z => f (flip z)) (fun i => b i || c i)) t) l = _
  rw [mean_union (fun z => f (flip z)) l t,complement]
  congr 1
  ring

theorem added_law (f : Mask → ℝ) (l t : ℝ) :
    mean (fun b => mean (fun c => f (added b c)) t) l = mean f ((1-l)*t) := by
  have inner (b : Mask) : mean (fun c => f (added b c)) t = mean (fun c => f (query b c)) (1-t) :=
    complement (fun c => f (query b c)) t
  simp_rw [inner]
  rw [query_law]
  congr 1
  ring

def color (b c : Mask) : Fin m → Fin 4 := fun i => if b i then 0 else if c i then 1 else 2

theorem positions_query (b c : Mask) : SchurRectangle.positions (color b c) 2 = sites (query b c) := by
  ext i
  rw [SchurRectangle.positions, sites, Finset.mem_filter, Finset.mem_filter]
  cases h : b i <;> cases hc : c i <;> simp [color,query,flip,joinMask,h,hc]

theorem positions_added (b c : Mask) : SchurRectangle.positions (color b c) 1 = sites (added b c) := by
  ext i
  rw [SchurRectangle.positions, sites, Finset.mem_filter, Finset.mem_filter]
  cases h : b i <;> cases hc : c i <;> simp [color,added,flip,joinMask,h,hc]

theorem counts (b c : Mask) (C : Finset (Fin m)) (sub : sites b ⊆ C) :
    count (query b c)-((C.card-(sites b).card:ℕ):ℝ) ≤ count (query (bits C) c) ∧
      count (added (bits C) c) ≤ count (added b c) := by
  have incl : sites (query (bits C) c) ⊆ sites (query b c) := by
    intro i hi
    simp [query,sites,flip,joinMask,bits] at hi ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hi.1 (sub (by simp [sites,hb]))),hi.2⟩
  have lost : sites (query b c) \ sites (query (bits C) c) ⊆ C \ sites b := by
    intro i hi
    simp [query,sites,flip,joinMask,bits] at hi ⊢
    grind
  have inc : sites (added (bits C) c) ⊆ sites (added b c) := by
    intro i hi
    simp [added,sites,flip,joinMask,bits] at hi ⊢
    exact ⟨Bool.eq_false_iff.mpr (fun hb => hi.1 (sub (by simp [sites,hb]))),hi.2⟩
  have h := card_le_card lost
  rw [card_sdiff_of_subset incl,card_sdiff_of_subset sub] at h
  simp only [count_eq_card]
  change ((sites (query b c)).card:ℝ)-_ ≤ (sites (query (bits C) c)).card ∧
    ((sites (added (bits C) c)).card:ℝ) ≤ (sites (added b c)).card
  constructor
  · have h' : (sites (query b c)).card ≤ (sites (query (bits C) c)).card+(C.card-(sites b).card) := by omega
    have real : ((sites (query b c)).card:ℝ) ≤ (sites (query (bits C) c)).card+((C.card-(sites b).card:ℕ):ℝ) := by exact_mod_cast h'
    linarith only [real]
  · exact_mod_cast card_le_card inc

def joint (l t : ℝ) (f : Mask → Mask → ℝ) := mean (fun b => mean (f b) t) l

end Nonadditivity.RegularMasks

end
end

section

/- CapacityGap.BlockAveraging -/
noncomputable section
namespace Nonadditivity.BlockAveraging
open Finset MaskDerivative RegularMasks
variable {n m : ℕ}

def rows {A : Type*} (n m : ℕ) : (Fin (n*m) → A) ≃ (Fin n → Fin m → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry (Fin n) (Fin m) A)

theorem product_rows (v : ℝ) (b : Fin (n*m) → Bool) :
    (∏ i,bit v (b i)) = ∏ j,∏ i,bit v (rows n m b j i) := by
  calc
    _ = ∏ x : Fin n × Fin m, bit v (b (finProdFinEquiv x)) := (finProdFinEquiv.prod_comp _).symm
    _ = _ := Fintype.prod_prod_type _

theorem one_factor {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (j : I) (w : A → ℝ) (hw : ∑ a,w a=1) (f : A → ℝ) :
    (∑ x : I → A,(∏ i,w (x i))*f (x j)) = ∑ a,w a*f a := by
  let g (i : I) (a : A) := w a*(if i=j then f a else 1)
  have eq (x : I → A) : (∏ i,w (x i))*f (x j) = ∏ i,g i (x i) := by
    simp only [g,Finset.prod_mul_distrib]
    simp
  simp_rw [eq]
  rw [← Fintype.prod_sum]
  have other (i : I) (h : i≠j) : ∑ a,g i a = 1 := by simp [g,h,hw]
  rw [Finset.prod_eq_single j (fun i _ h => other i h) (by simp)]
  simp [g]

theorem marginal (f : (Fin m → Bool) → ℝ) (j : Fin n) (v : ℝ) :
    mean (fun b => f (rows n m b j)) v=mean f v := by
  change (∑ b,(∏ i,bit v (b i))*f (rows n m b j))=_
  simp_rw [product_rows (n:=n) (m:=m)]
  let w (a : Fin m → Bool) := ∏ i,bit v (a i)
  change (∑ b,(∏ i,w (rows n m b i))*f (rows n m b j))=_
  rw [(rows n m).sum_comp (fun x => (∏ i,w (x i))*f (x j))]
  exact one_factor j w (MaskCounts.normalized v) f

theorem joint_marginal (f : (Fin m → Bool) → (Fin m → Bool) → ℝ) (j : Fin n) (l t : ℝ) :
    joint l t (fun b c => f (rows n m b j) (rows n m c j)) = joint l t f := by
  have inner (b : Fin (n*m) → Bool) := marginal (f (rows n m b j)) j t
  unfold joint
  simp_rw [inner]
  exact marginal (fun b => mean (f b) t) j l

end Nonadditivity.BlockAveraging

end
end

section

/- CapacityGap.BlockWeyl -/
noncomputable section
namespace Nonadditivity.BlockWeyl
open Finset CoreTensor
open scoped Classical Matrix

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {p : ℕ} [Fact p.Prime] {E d : Type*} [AddCommGroup E] [Module (ZMod p) E]
  [DecidableEq E] [Fintype d] [DecidableEq d]

omit [AddCommGroup E] [DecidableEq E] [DecidableEq d] in
theorem cardinality [Fintype E] (n : ℕ) (h : Fintype.card E=Fintype.card d*Fintype.card d) :
    Fintype.card (Fin n → E) = Fintype.card (Fin n → d)*Fintype.card (Fin n → d) := by
  simp [h,mul_pow]

end Nonadditivity.BlockWeyl

end
end

section

/- CapacityGap.BlockCoordinates -/
noncomputable section
namespace Nonadditivity.BlockCoordinates
open CoreTensor
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- Flatten block number followed by coordinate number using the canonical finite product. -/
def blocks (n m : ℕ) : (Fin (n*m) → ZMod p) ≃ₗ[ZMod p] (Fin n → Fin m → ZMod p) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x k := x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := funext (fun k => congrArg x (finProdFinEquiv.apply_symm_apply k))
  right_inv x := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq d] in
theorem cardinality (n : ℕ) (hd : Fintype.card (Fin m → ZMod p)=Fintype.card d*Fintype.card d) :
    Fintype.card (Fin (n*m) → ZMod p) = Fintype.card (Fin n → d)*Fintype.card (Fin n → d) :=
  (Fintype.card_congr (blocks (p:=p) n m).toEquiv).trans (BlockWeyl.cardinality n hd)

end Nonadditivity.BlockCoordinates

end
end

section

/- CapacityGap.DualMask -/
noncomputable section
namespace Nonadditivity.DualMask
open Finset CoreTensor Channels
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {I d : Type*} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => I → ZMod p

/-- Convert a coordinate character to its symplectic representing vector. -/
def dual (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate) : E ≃ₗ[ZMod p] E :=
  (dotProductEquiv (ZMod p) I).trans (B.toDual hn).symm

theorem pairing (B : LinearMap.BilinForm (ZMod p) E) (hn : B.Nondegenerate) (y v : E) :
    B (dual B hn y) v = ∑ i, y i * v i := by
  exact LinearMap.congr_fun ((B.toDual hn).apply_symm_apply ((dotProductEquiv (ZMod p) I) y)) v

/-- The negative sign gives the positive coordinate character in U* W(v) U. -/
def displacement (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (X : Representation B d) (y : E) : unitary (Matrix d d ℂ) :=
  ⟨X.W (-dual B hn y), WeylBasis.unitary B X.W ha X.mul X.adjoint X.zero _⟩

omit [Nonempty d] in
theorem conjugation (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (h₂ : (2:ZMod p)≠0) (X : Representation B d) (y v : E) :
    (displacement B ha hn X y : Matrix d d ℂ)ᴴ * X.W v * (displacement B ha hn X y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i * v i) • X.W v := by
  change (X.W (-dual B hn y))ᴴ * X.W v * X.W (-dual B hn y) = _
  simpa only [X.adjoint,Matrix.conjTranspose_conjTranspose,pairing B hn] using!
    ChartFourier.conjugate B X ha h₂ (dual B hn y) v

/-- Retained coordinate labels span the reported mask. -/
def retained (mask : I → Bool) : Submodule (ZMod p) E :=
  CoreCompletion.maskSpan (Pi.basisFun (ZMod p) I) (univ.filter fun i => mask i=true)

/-- The dual displacements supported on erased coordinates are exactly the
annihilator of the retained Weyl-label subspace. -/
theorem annihilator (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (mask : I → Bool) (y : E) :
    -dual B hn y ∈ B.orthogonal (retained mask) ↔ ∀ i, mask i=true → y i=0 := by
  have pa (i : I) : B ((Pi.basisFun (ZMod p) I) i) (-dual B hn y)=y i := by
    rw [←ha.neg_eq,map_neg,LinearMap.neg_apply,neg_neg,pairing]
    simp [Pi.basisFun_apply,Pi.single_apply,mul_ite]
  constructor
  · intro h i hi
    have hm : (Pi.basisFun (ZMod p) I) i ∈ retained mask :=
      Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (pa i).symm.trans (h _ hm)
  · intro h
    have hs : retained mask ≤ LinearMap.ker (B.flip (-dual B hn y)) := by
      apply Submodule.span_le.mpr
      rintro z ⟨i,hi,rfl⟩
      exact (pa i).trans (h i (mem_filter.mp hi).2)
    exact fun z hz => LinearMap.mem_ker.mp (hs hz)

def erase (mask : I → Bool) : E →ₗ[ZMod p] E where
  toFun y i := if mask i then 0 else y i
  map_add' y z := by ext i; cases hi : mask i <;> simp [hi]
  map_smul' c y := by ext i; cases hi : mask i <;> simp [hi]

def sample (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (mask : I → Bool) :
    E →ₗ[ZMod p] (B.orthogonal (retained mask)) where
  toFun y := ⟨-dual B hn (erase mask y), (annihilator B ha hn mask _).mpr (fun i hi => by simp [erase,hi])⟩
  map_add' y z := by ext1; simp [neg_add_rev,add_comm]
  map_smul' c y := by ext1; simp

theorem sample_onto (B : LinearMap.BilinForm (ZMod p) E) (ha : B.IsAlt) (hn : B.Nondegenerate) (mask : I → Bool) :
    Function.Surjective (sample B ha hn mask) := by
  intro z
  let y := (dual B hn).symm (-z.val)
  have hy : -dual B hn y=z.val := by simp [y]
  have hz : ∀ i, mask i=true → y i=0 := (annihilator B ha hn mask y).mp (hy ▸ z.property)
  have he : erase mask y=y := by
    funext i
    cases hi : mask i <;> simp [erase,hi,hz i]
  refine ⟨y,Subtype.ext ?_⟩
  change -dual B hn (erase mask y)=z.val
  rw [he,hy]

/-- Uniform averaging over redundant coordinate masks is exactly uniform
on the image, including the trivial group. -/
theorem uniform_onto {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (s : G →+ H) (hs : Function.Surjective s) (F : H → ℂ) :
    (∑ g, F (s g))/(Fintype.card G : ℂ) = (∑ h, F h)/(Fintype.card H : ℂ) := by
  classical
  let c := (univ.filter (fun g : G => s g=0)).card
  have hf (h : H) : (univ.filter (fun g : G => s g=h)).card=c :=
    AddMonoidHom.card_fiber_eq_of_mem_range s (hs h) (hs 0)
  have sum' (f : H → ℂ) : (∑ g, f (s g)) = (c:ℂ)*(∑ h, f h) := by
    calc
      _ = ∑ g, ∑ h, if s g=h then f h else 0 := by simp
      _ = ∑ h, ∑ g, if s g=h then f h else 0 := sum_comm
      _ = ∑ h, (c:ℂ)*f h := by
        apply sum_congr rfl
        intro h _
        rw [←sum_filter]
        simp [hf]
      _ = _ := (Finset.mul_sum ..).symm
  have total : (Fintype.card G:ℂ) = c * Fintype.card H := by simpa using! sum' (fun _ => 1)
  rw [sum',total]
  have hc : (c:ℂ) ≠ 0 := by
    intro e
    rw [e,zero_mul] at total
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) total
  field_simp

omit [Nonempty d] in
/-- The actual conditional Kraus channel is the uniform twirl on the
symplectic annihilator of the retained coordinates. -/
theorem conditional_eq {m : ℕ} (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (X : Representation B d) (mask : Fin m → Bool)
    (b : Matrix d d ℂ) :
    (MaskAction.conditionalChannel mask (displacement B ha hn X)).map b =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ • ∑ z : B.orthogonal (retained mask),
      X.W z.val * b * (X.W z.val)ᴴ := by
  classical
  ext i j
  let F (z : B.orthogonal (retained mask)) := (X.W z.val*b*(X.W z.val)ᴴ) i j
  let s := sample B ha hn mask
  have h := uniform_onto s.toAddMonoidHom (sample_onto B ha hn mask) F
  simp only [MaskAction.conditionalChannel,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  change (∑ y, (1/(Fintype.card (Fin m → ZMod p):ℂ))*F (s y)) =
    (Fintype.card (B.orthogonal (retained mask)):ℂ)⁻¹ * ∑ z, F z
  rw [←Finset.mul_sum]
  simpa only [one_div,div_eq_inv_mul,mul_one] using! h

end Nonadditivity.DualMask

end
end

section

/- CapacityGap.BlockGeometry -/
noncomputable section
namespace Nonadditivity.BlockGeometry
open Finset BlockCoordinates
open scoped Classical Matrix
variable {p n m : ℕ} [Fact p.Prime]
local notation "E" => Fin m → ZMod p
local notation "F" => Fin (n*m) → ZMod p

def lift (S : Fin n → Submodule (ZMod p) E) : Submodule (ZMod p) F :=
  (Submodule.pi Set.univ S).comap (blocks (p:=p) n m).toLinearMap

theorem mem_lift (S : Fin n → Submodule (ZMod p) E) (x : F) :
    x ∈ lift S ↔ ∀ j, blocks n m x j ∈ S j := by simp [lift,Submodule.mem_pi]

def single (j : Fin n) (v : E) : F := (blocks n m).symm (Pi.single j v)

theorem single_mem (S : Fin n → Submodule (ZMod p) E) (j : Fin n) {v : E} (hv : v ∈ S j) :
    single j v ∈ lift S := by
  apply (mem_lift _ _).mpr
  intro i
  by_cases h : i=j
  · subst i; simpa [single] using! hv
  · simp [single,h]

theorem sup_lift (S T : Fin n → Submodule (ZMod p) E) :
    lift S ⊔ lift T = lift (fun i => S i ⊔ T i) := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    apply (mem_lift _ _).mpr
    intro i
    exact Submodule.mem_sup.mpr ⟨_,(mem_lift S _).mp hy i,_,(mem_lift T _).mp hz i,rfl⟩
  · intro h
    have hh (i : Fin n) := Submodule.mem_sup.mp ((mem_lift _ _).mp h i)
    choose y hy z hz hsum using hh
    refine Submodule.mem_sup.mpr ⟨(blocks n m).symm y,(mem_lift _ _).mpr (by simpa using! hy),
      (blocks n m).symm z,(mem_lift _ _).mpr (by simpa using! hz),?_⟩
    apply (blocks (p:=p) n m).injective
    simpa [map_add] using! funext hsum

theorem mem_retained {I : Type*} [Fintype I] [DecidableEq I] (b : I → Bool) (v : I → ZMod p) :
    v ∈ DualMask.retained b ↔ ∀ i, b i=false → v i=0 := by
  constructor
  · intro h i hi
    have le : DualMask.retained (p:=p) b ≤ LinearMap.ker (LinearMap.proj i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hne : i≠j := fun e => by have hh := (mem_filter.mp hj).2; simp_all
      simp [LinearMap.mem_ker,Pi.basisFun_apply,hne]
    exact le h
  · intro h
    rw [←(Pi.basisFun (ZMod p) I).sum_repr v]
    apply Submodule.sum_mem
    intro i _
    cases hi : b i with
    | false => simp [h i hi]
    | true => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)

def join (b : Fin n → Fin m → Bool) (k : Fin (n*m)) : Bool :=
  b (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem retained (b : Fin n → Fin m → Bool) :
    DualMask.retained (p:=p) (join b) = lift (fun j => DualMask.retained (b j)) := by
  ext x
  rw [mem_lift,mem_retained]
  simp_rw [mem_retained]
  constructor
  · intro h j i hi
    exact h (finProdFinEquiv (j,i)) (by simpa [join] using! hi)
  · intro h k hk
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective k
    exact h j i (by simpa [join] using! hk)

end Nonadditivity.BlockGeometry

end
end

section

/- CapacityGap.ChartTransport -/
noncomputable section
namespace Nonadditivity.ChartTransport
open Entropy
open scoped Matrix Classical MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ)

omit [DecidableEq e] in
theorem positive {a : Matrix d d ℂ} (h : a.PosSemidef) : (g a).PosSemidef := by
  obtain ⟨z,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [map_mul,map_star]
  exact Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg (g z))

omit [DecidableEq e] in
theorem order {a b : Matrix d d ℂ} (h : a ≤ b) : g a ≤ g b := by
  have z := positive g (Matrix.le_iff.mp h)
  rwa [map_sub,←Matrix.le_iff] at z

theorem trace (a : Matrix d d ℂ) : (g a).trace=a.trace := Matrix.trace_map g.toAlgEquiv a

include g in
theorem size : Fintype.card e=Fintype.card d := by
  have h := trace g (1:Matrix d d ℂ)
  rw [map_one,Matrix.trace_one,Matrix.trace_one] at h
  exact_mod_cast h

def state (a : DensityMatrix d) : DensityMatrix e :=
  ⟨g a.matrix,positive g a.positive,(trace g _).trans a.normalized⟩

theorem map_cfc (f : ℝ → ℝ) (a : Matrix d d ℂ) (ha : a.IsHermitian) :
    g (cfc f a) = cfc f (g a) := by
  refine StarAlgHomClass.map_cfc (S:=ℂ) g f a ?_ ?_ ?_ ?_
  · rw [ha.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  · exact g.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  · exact ha.isSelfAdjoint
  · exact ha.isSelfAdjoint.map g

private theorem entropy_trace (a : DensityMatrix d) :
    a.vonNeumann = -(cfc (fun x : ℝ => x*Real.log x) a.matrix).trace.re := by
  rw [Matrix.IsHermitian.cfc_eq (𝕜:=ℂ) a.positive.isHermitian]
  unfold Matrix.IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simp [DensityMatrix.vonNeumann,shannon,DensityMatrix.weights]

/-- All entropies use the original density-matrix normalization and natural logarithm. -/
theorem entropy (a : DensityMatrix d) : (state g a).vonNeumann = a.vonNeumann := by
  rw [entropy_trace,entropy_trace]
  change -(cfc _ (g a.matrix)).trace.re=_
  rw [←map_cfc g _ _ a.positive.isHermitian,trace]

end Nonadditivity.ChartTransport

end
end

section

/- CapacityGap.BlockCompletion -/
noncomputable section
namespace Nonadditivity.BlockCompletion
open Finset BlockGeometry BlockCoordinates PhysicalSprinkling
open scoped Classical Matrix
variable {p m n : ℕ} [Fact p.Prime]

/-- The retained Weyl-label cardinal is p raised to the actual number of retained sites. -/
theorem cardinality (b : Fin m → Bool) :
    Fintype.card (DualMask.retained (p:=p) b)=p^(sites b).card := by
  let e : DualMask.retained (p:=p) b ≃ ((sites b) → ZMod p) :=
    { toFun := fun x i => x.val i.val
      invFun := fun f => ⟨fun i => if h : i∈sites b then f ⟨i,h⟩ else 0,
        (mem_retained _ _).mpr (by intro i hi; simp [sites,hi])⟩
      left_inv := by
        intro x
        apply Subtype.ext; funext i
        by_cases h : i∈sites b
        · simp [h]
        · have hi : b i=false := by simpa [sites] using! h
          simp [h,(mem_retained _ _).mp x.property i hi]
      right_inv := by intro f; funext i; simp [i.property] }
  simpa using! Fintype.card_congr e

/-- The two-copy memory allowance in the physical Fourier record is exactly the completed
core rank times log p less twice its entropy deficit. -/
theorem memory {d r s : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] [Nonempty r] [Nonempty s]
    (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix (r×s) (r×s) ℂ) (b : Fin m → Bool)
    (hc : Fintype.card (DualMask.retained (p:=p) b)=Fintype.card r*Fintype.card r) (entropy : ℝ) :
    2*(entropy-Real.log (Fintype.card s)) =
      (sites b).card * Real.log (p:ℝ) - 2*(Real.log (Fintype.card d)-entropy) := by
  have cr := (cardinality (p:=p) b).symm.trans hc
  have cd := ChartTransport.size g
  rw [Fintype.card_prod] at cd
  have h : (p:ℝ)^(sites b).card = (Fintype.card r:ℝ)*Fintype.card r := by exact_mod_cast cr
  have h' := congrArg Real.log h
  have rr : (Fintype.card r:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ss : (Fintype.card s:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Real.log_pow,Real.log_mul rr rr] at h'
  rw [←cd,Nat.cast_mul,Real.log_mul rr ss]
  linarith

end Nonadditivity.BlockCompletion

end
end


