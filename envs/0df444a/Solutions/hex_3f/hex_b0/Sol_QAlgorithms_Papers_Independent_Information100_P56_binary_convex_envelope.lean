-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P56.binary_convex_envelope
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T19:40:29.520304+00:00
-- url     : https://prove2.me/submissions/aa528559-1334-469e-ab13-d36395c6a190

import Definitions.hex_da.hex_b1.Def_QAlgorithms_Papers_Independent_Information100_P56
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Information100.P56
open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] Classical.propDecidable

namespace WireProof
open Matrix
variable {G X Y B E : Type*} [Group G] [Fintype G] [Fintype X] [Fintype Y]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
def laws (X : Type*) [Fintype X] : Set (X → ℝ) := {p | IsLaw p}
lemma compactLaws (X : Type*) [Fintype X] : IsCompact (laws X) := by
  exact isCompact_stdSimplex ℝ X
lemma uni [Nonempty X] : IsLaw (uniform (X:=X)) := by
  refine ⟨fun x => by unfold uniform; positivity,?_⟩
  simp [uniform, nsmul_eq_mul, Fintype.card_ne_zero]
lemma nonemptyLaws (X : Type*) [Fintype X] [Nonempty X] : (laws X).Nonempty := ⟨_,uni⟩

def mix (p : Y → ℝ) (q : Y → X → ℝ) : X → ℝ := fun x => ∑ y, p y * q y x
lemma mixLaw {p : Y → ℝ} {q : Y → X → ℝ} (hp : IsLaw p) (hq : ∀ y, IsLaw (q y)) :
    IsLaw (mix p q) := by
  refine ⟨fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) ((hq y).1 x),?_⟩
  unfold mix
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,show ∀ y, ∑ x, q y x = 1 from fun y => (hq y).2,mul_one]
  exact hp.2
lemma mixAvg (W : X → Matrix B B ℂ) (p : Y → ℝ) (q : Y → X → ℝ) :
    average (fun y => average W (q y)) p = average W (mix p q) := by
  simp only [average,mix,Finset.smul_sum,smul_smul,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
  rw [Finset.sum_comm]
variable (W : X → Matrix B B ℂ) (Z : X → Matrix E E ℂ)
lemma enc (A : Encoder X) : encoderValue W Z A =
    delta W Z (mix A.outer A.conditional) - ∑ i, A.outer i * delta W Z (A.conditional i) := by
  simp only [encoderValue,holevo,delta,mixAvg,mul_sub,Finset.sum_sub_distrib]
  ring

lemma hermAvg (h : ∀ x, IsDensityMatrix (W x)) (p : X → ℝ) :
    IsSelfAdjoint (average W p) := by
  change (average W p)ᴴ = average W p
  simp only [average,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    show ∀ x, (W x)ᴴ = W x from fun x => (h x).1.1]

lemma contEnt (h : ∀ x, IsDensityMatrix (W x)) :
    Continuous (fun p => entropy (average W p)) := by
  have a : Continuous (average W) := by unfold average; fun_prop
  have c := ContinuousOn.cfc_of_mem_nhdsSet (s:=Set.univ) (fun x : ℝ => x * Real.log x)
    (by simp) (a.continuousOn (s:=Set.univ)) (fun x _ => hermAvg W h x)
    Real.continuous_mul_log.continuousOn
  have tr : Continuous (Matrix.trace (n:=B) (R:=ℂ)) :=
    (Matrix.traceLinearMap B ℂ ℂ).continuous_of_finiteDimensional
  exact (Complex.continuous_re.comp (tr.comp (continuousOn_univ.mp c))).neg
lemma contD (h : IsWiretap W Z) : Continuous (delta W Z) :=
  (contEnt W h.1).sub (contEnt Z h.2)

lemma meanLB {p : Y → ℝ} (hp : IsLaw p) (f : Y → ℝ) (a : ℝ) (ha : ∀ y, a ≤ f y) :
    a ≤ ∑ y, p y * f y := by
  calc
    a = ∑ y, p y * a := by rw [← Finset.sum_mul,hp.2,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp.1 i)
lemma encUB (lo hi : ℝ) (hl : ∀ p, IsLaw p → lo ≤ delta W Z p)
    (hh : ∀ p, IsLaw p → delta W Z p ≤ hi) (A : Encoder X) :
    encoderValue W Z A ≤ hi-lo := by
  rw [enc]
  exact sub_le_sub (hh _ (mixLaw A.outer_law A.conditional_law))
    (meanLB A.outer_law _ _ fun i => hl _ (A.conditional_law i))
lemma encLe [Nonempty X] (h : IsWiretap W Z) (A : Encoder X) :
    encoderValue W Z A ≤ privateInfo W Z := by
  obtain ⟨l,_,hl⟩ := (compactLaws X).exists_isMinOn (nonemptyLaws X) (contD W Z h).continuousOn
  obtain ⟨u,_,hu⟩ := (compactLaws X).exists_isMaxOn (nonemptyLaws X) (contD W Z h).continuousOn
  apply le_csSup _ (Set.mem_range_self A)
  refine ⟨delta W Z u - delta W Z l,?_⟩
  rintro _ ⟨D,rfl⟩
  exact encUB W Z _ _ (fun _ hp => hl hp) (fun _ hp => hu hp) D

abbrev seg := Set.Icc (0:ℝ) 1
abbrev Triple := ↥seg × ↥seg × ↥seg
def line (f : ℝ → ℝ) (t : Triple) : ℝ := t.2.2.val * f t.1.val + (1-t.2.2.val) * f t.2.1.val
def mid (t : Triple) : ℝ := line id t
lemma inside (t : Triple) : mid t ∈ seg :=
  convex_Icc (0:ℝ) 1 t.1.property t.2.1.property t.2.2.property.1
    (sub_nonneg.mpr t.2.2.property.2) (by ring)
lemma lc (f : ℝ → ℝ) (h : Continuous f) : Continuous (line f) := by unfold line; fun_prop
lemma mc : Continuous mid := lc id continuous_id

lemma forced {x : ℝ} (A : IntervalDecomposition x)
    (h : (∀ i, x ≤ A.point i) ∨ (∀ i, A.point i ≤ x)) (i : Fin A.size) (hi : A.weight i ≠ 0) :
    A.point i = x := by
  have e : ∑ i, A.weight i * (A.point i - x) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,A.mean,← Finset.sum_mul,A.weight_law.2,one_mul,sub_self]
  have z : A.weight i * (A.point i - x) = 0 := by
    rcases h with h|h
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (A.weight_law.1 j)
        (sub_nonneg.mpr (h j)))).mp e i (Finset.mem_univ _)
    · exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos
        (A.weight_law.1 j) (sub_nonpos.mpr (h j)))).mp e i (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hi)

lemma supportLine (f : ℝ → ℝ) (x m : ℝ) (hx : x ∈ seg) (hp : 0 < x) (hl : x < 1)
    (h : ∀ t : Triple, mid t = x → m ≤ line f t) :
    ∃ s : ℝ, ∀ y ∈ seg, m + s*(y-x) ≤ f y := by
  let S := {s : ℝ | ∃ a ∈ seg, a < x ∧ s = (m-f a)/(x-a)}
  have ne : S.Nonempty := ⟨_,0,⟨le_rfl,zero_le_one⟩,hp,rfl⟩
  have ub (b : ℝ) (hb : b ∈ seg) (hb' : x < b) : (f b-m)/(b-x) ∈ upperBounds S := by
    rintro _ ⟨a,ha,hax,rfl⟩
    have hab : 0 < b-a := by linarith
    let w := (b-x)/(b-a)
    have hw : w ∈ seg := ⟨div_nonneg (by linarith) hab.le,(div_le_one hab).mpr (by linarith)⟩
    have e := h (⟨a,ha⟩,⟨b,hb⟩,⟨w,hw⟩) (by
      change w*a+(1-w)*b=x
      unfold w; field_simp; ring)
    change m ≤ w*f a+(1-w)*f b at e
    have g := mul_le_mul_of_nonneg_right e hab.le
    unfold w at g
    field_simp at g
    rw [div_le_div_iff₀ (by linarith : 0 < x-a) (by linarith : 0 < b-x)]
    nlinarith
  refine ⟨sSup S,fun y hy => ?_⟩
  rcases lt_trichotomy y x with h₁|h₁|h₁
  · have hb : BddAbove S := ⟨_,ub 1 ⟨zero_le_one,le_rfl⟩ hl⟩
    have d := (div_le_iff₀ (sub_pos.mpr h₁)).mp
      (le_csSup hb (show (m-f y)/(x-y) ∈ S from ⟨y,hy,h₁,rfl⟩))
    nlinarith
  · subst y
    have d := h (⟨x,hx⟩,⟨x,hx⟩,⟨0,le_rfl,zero_le_one⟩) (by simp [mid,line])
    simpa [line] using d
  · have d := (le_div_iff₀ (sub_pos.mpr h₁)).mp (csSup_le ne (ub y hy h₁))
    linarith

lemma chordLB (f : ℝ → ℝ) (x m : ℝ) (hx : x ∈ seg)
    (h : ∀ t : Triple, mid t = x → m ≤ line f t) (A : IntervalDecomposition x) :
    m ≤ ∑ i, A.weight i * f (A.point i) := by
  by_cases hi : 0 < x ∧ x < 1
  · obtain ⟨s,hs⟩ := supportLine f x m hx hi.1 hi.2 h
    calc
      m = ∑ i, A.weight i * (m + s*(A.point i-x)) := by
        have e (i : Fin A.size) : A.weight i * (m+s*(A.point i-x)) =
            A.weight i * (m-s*x) + s*(A.weight i*A.point i) := by ring
        simp_rw [e,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,A.mean,A.weight_law.2]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hs _ (A.point_mem i)) (A.weight_law.1 i)
  · have e : (∀ i, x ≤ A.point i) ∨ (∀ i, A.point i ≤ x) := by
      by_cases h0 : 0 < x
      · exact Or.inr fun i => (A.point_mem i).2.trans (le_of_not_gt fun h' => hi ⟨h0,h'⟩)
      · exact Or.inl fun i => (le_of_not_gt h0).trans (A.point_mem i).1
    have hfx : m ≤ f x := by
      simpa [line] using h (⟨x,hx⟩,⟨x,hx⟩,⟨0,le_rfl,zero_le_one⟩) (by simp [mid,line])
    calc
      m ≤ f x := hfx
      _ = ∑ i, A.weight i * f x := by rw [← Finset.sum_mul,A.weight_law.2,one_mul]
      _ = _ := Finset.sum_congr rfl fun i _ => by
        by_cases hw : A.weight i = 0
        · simp [hw]
        · rw [forced A e i hw]

def pairDec (t : Triple) : IntervalDecomposition (mid t) where
  size := 2
  positive := by decide
  weight := ![t.2.2.val,1-t.2.2.val]
  weight_law := by
    constructor
    · intro i
      fin_cases i
      · exact t.2.2.property.1
      · exact sub_nonneg.mpr t.2.2.property.2
    · simp [Fin.sum_univ_two]
  point := ![t.1.val,t.2.1.val]
  point_mem := by
    intro i
    fin_cases i
    · exact t.1.property
    · exact t.2.1.property
  mean := by simp [Fin.sum_univ_two,mid,line]

lemma env (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) (hx : x ∈ seg) :
    ∃ t : Triple, mid t = x ∧ convexEnvelope f x = line f t ∧
      ∀ A : IntervalDecomposition x, line f t ≤ ∑ i, A.weight i * f (A.point i) := by
  let C := {t : Triple | mid t = x}
  have hc : IsCompact C := (isClosed_eq mc continuous_const).isCompact
  have hne : C.Nonempty := ⟨(⟨x,hx⟩,⟨x,hx⟩,⟨0,le_rfl,zero_le_one⟩),by simp [C,mid,line]⟩
  obtain ⟨t,ht,hl⟩ := hc.exists_isMinOn hne (lc f hf).continuousOn
  have h := chordLB f x _ hx (fun z hz => hl (show z ∈ C from hz))
  change mid t = x at ht
  refine ⟨t,ht,?_,h⟩
  subst x
  let V := fun A : IntervalDecomposition (mid t) => ∑ i, A.weight i * f (A.point i)
  have mem : line f t ∈ Set.range V := ⟨pairDec t,by simp [V,pairDec,Fin.sum_univ_two,line]⟩
  have lb : line f t ∈ lowerBounds (Set.range V) := by
    rintro _ ⟨A,rfl⟩
    exact h A
  exact le_antisymm (csInf_le ⟨_,lb⟩ mem) (le_csInf ⟨_,mem⟩ lb)

lemma valBit {p : Bool → ℝ} (hp : IsLaw p) : p true ∈ seg ∧ QAlgorithms.Papers.Independent.Information100.P56.bernoulli (p true) = p := by
  have h := hp.2
  simp [Fintype.sum_bool] at h
  refine ⟨⟨hp.1 _,by linarith [hp.1 false]⟩,?_⟩
  funext b
  cases b <;> simp [QAlgorithms.Papers.Independent.Information100.P56.bernoulli] <;> linarith
lemma bitLaw {x : ℝ} (hx : x ∈ seg) : IsLaw (QAlgorithms.Papers.Independent.Information100.P56.bernoulli x) := by
  constructor
  · intro i
    cases i
    · exact sub_nonneg.mpr hx.2
    · exact hx.1
  · simp [Fintype.sum_bool,QAlgorithms.Papers.Independent.Information100.P56.bernoulli]
def toEnc {x : ℝ} (A : IntervalDecomposition x) : Encoder Bool where
  size := A.size
  positive := A.positive
  outer := A.weight
  outer_law := A.weight_law
  conditional i := QAlgorithms.Papers.Independent.Information100.P56.bernoulli (A.point i)
  conditional_law i := bitLaw (A.point_mem i)

def toDec (A : Encoder Bool) : IntervalDecomposition (mix A.outer A.conditional true) where
  size := A.size
  positive := A.positive
  weight := A.outer
  weight_law := A.outer_law
  point i := A.conditional i true
  point_mem i := (valBit (A.conditional_law i)).1
  mean := rfl

variable (L : Bool → Matrix B B ℂ) (K : Bool → Matrix E E ℂ)
lemma asGap (A : Encoder Bool) : encoderValue L K A =
    binaryDelta L K (mix A.outer A.conditional true) -
      ∑ i, (toDec A).weight i * binaryDelta L K ((toDec A).point i) := by
  rw [enc]
  unfold binaryDelta
  rw [(valBit (mixLaw A.outer_law A.conditional_law)).2]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ = A.outer i * delta L K (QAlgorithms.Papers.Independent.Information100.P56.bernoulli (A.conditional i true))
  rw [(valBit (A.conditional_law i)).2]
lemma cost {x : ℝ} (A : IntervalDecomposition x) :
    encoderValue L K (toEnc A) = binaryDelta L K x - ∑ i, A.weight i * binaryDelta L K (A.point i) := by
  have he : mix (toEnc A).outer (toEnc A).conditional true = x := by
    exact A.mean
  rw [asGap]
  apply congrArg₂ (fun a b : ℝ => a-b)
  · exact congrArg (binaryDelta L K) he
  · rfl
lemma pair_cost (t : Triple) (f : ℝ → ℝ) :
    (∑ i, (pairDec t).weight i * f ((pairDec t).point i)) = line f t := by
  change (∑ i : Fin 2, ![t.2.2.val,1-t.2.2.val] i * f (![t.1.val,t.2.1.val] i)) = _
  rw [Fin.sum_univ_two]
  rfl
lemma gapLe (h : IsWiretap L K) (t : Triple) :
    binaryDelta L K (mid t) - line (binaryDelta L K) t ≤ privateInfo L K := by
  have h' := encLe L K h (toEnc (pairDec t))
  rw [cost] at h'
  have e : (∑ i, (pairDec t).weight i * binaryDelta L K ((pairDec t).point i)) = line (binaryDelta L K) t := by
    exact pair_cost t _
  rw [e] at h'
  exact h'

lemma bitCont (h : IsWiretap L K) : Continuous (binaryDelta L K) := by
  have e : Continuous QAlgorithms.Papers.Independent.Information100.P56.bernoulli := by
    apply continuous_pi
    intro b
    cases b <;> simp [QAlgorithms.Papers.Independent.Information100.P56.bernoulli] <;> fun_prop
  exact (contD L K h).comp e

lemma privUB (h : IsWiretap L K) (c : ℝ)
    (hc : ∀ t : Triple, binaryDelta L K (mid t) - line (binaryDelta L K) t ≤ c) :
    privateInfo L K ≤ c := by
  let f := binaryDelta L K
  let A₀ : Encoder Bool := ⟨1,by decide,uniform,uni,fun _ => uniform,fun _ => uni⟩
  apply csSup_le (show (Set.range (encoderValue L K)).Nonempty from ⟨_,Set.mem_range_self A₀⟩)
  rintro _ ⟨A,rfl⟩
  let x := mix A.outer A.conditional true
  have hx : x ∈ seg := (valBit (mixLaw A.outer_law A.conditional_law)).1
  obtain ⟨t,ht,_,lb⟩ := env f (bitCont L K h) x hx
  have b := hc t
  rw [ht] at b
  rw [asGap]
  exact (sub_le_sub_left (lb (toDec A)) _).trans b

lemma zeroIff (h : IsWiretap L K) :
    privateInfo L K = 0 ↔ ConvexOn ℝ seg (binaryDelta L K) := by
  constructor
  · intro hz
    refine ⟨convex_Icc 0 1,?_⟩
    intro a ha b hb w v hw hv e
    have hw1 : w ≤ 1 := by linarith
    have m := gapLe L K h (⟨a,ha⟩,⟨b,hb⟩,⟨w,hw,hw1⟩)
    rw [hz] at m
    rw [show v=1-w by linarith]
    exact sub_nonpos.mp m
  · intro hcv
    refine le_antisymm (privUB L K h 0 fun t => sub_nonpos.mpr ?_) ?_
    · exact hcv.2 t.1.property t.2.1.property t.2.2.property.1
        (sub_nonneg.mpr t.2.2.property.2) (by ring)
    · let a : ↥seg := ⟨0,le_rfl,zero_le_one⟩
      simpa [a,mid,line] using gapLe L K h (a,a,a)
end WireProof
open WireProof

/-- Lemma III.1, p.6: binary convex-envelope formula, attained maximum and two-point
envelope attainment, and the exact zero-private-information criterion. -/
theorem solution
    {B E : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] [Nonempty E]
    (WB : Bool → Matrix B B ℂ) (WE : Bool → Matrix E E ℂ) (hW : IsWiretap WB WE) :
    let f := binaryDelta WB WE
    (∃ x ∈ Set.Icc (0 : ℝ) 1,
      privateInfo WB WE = f x - convexEnvelope f x ∧
      ∀ y ∈ Set.Icc (0 : ℝ) 1, f y - convexEnvelope f y ≤ privateInfo WB WE) ∧
    (privateInfo WB WE = 0 ↔ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ a ∈ Set.Icc (0 : ℝ) 1,
      ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Icc (0 : ℝ) 1,
        w * a + (1 - w) * b = x ∧
        convexEnvelope f x = w * f a + (1 - w) * f b) := by
  let f := binaryDelta WB WE
  have hf : Continuous f := bitCont WB WE hW
  have gap (x : ℝ) (hx : x ∈ seg) : f x - convexEnvelope f x ≤ privateInfo WB WE := by
    obtain ⟨t,ht,e,_⟩ := env f hf x hx
    rw [e,← ht]
    exact gapLe WB WE hW t
  have henv (x : ℝ) (hx : x ∈ seg) := env f hf x hx
  refine ⟨?_,zeroIff WB WE hW,?_⟩
  · let F := fun t : Triple => f (mid t) - line f t
    have cf : Continuous F := (hf.comp mc).sub (lc f hf)
    let a : ↥seg := ⟨0,le_rfl,zero_le_one⟩
    obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn ⟨(a,a,a),Set.mem_univ _⟩ cf.continuousOn
    have up := privUB WB WE hW (F t) (fun _ => ht (Set.mem_univ _))
    obtain ⟨s,hs,es,lb⟩ := henv (mid t) (inside t)
    have e : convexEnvelope f (mid t) ≤ line f t := by
      rw [es]
      have z : (∑ i, (pairDec t).weight i * f ((pairDec t).point i)) = line f t := by
        exact pair_cost t f
      exact (lb (pairDec t)).trans_eq z
    exact ⟨mid t,inside t,le_antisymm (up.trans (sub_le_sub_left e _)) (gap _ (inside t)),gap⟩
  · intro x hx
    obtain ⟨⟨a,b,w⟩,he,hv,_⟩ := henv x hx
    exact ⟨a.val,a.property,b.val,b.property,w.val,w.property,he,hv⟩

end
