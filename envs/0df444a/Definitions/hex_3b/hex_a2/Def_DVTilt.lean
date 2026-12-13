-- Prove2me | Definitions.hex_3b.hex_a2.Def_DVTilt
-- name    : DVTilt
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:55:00.646535+00:00
-- url     : https://prove2.me/theorems/3ba2af94-9545-566b-bb1c-7a5657e0f6b5
-- title:
--   The entropy budget of shifted queries
-- statement:
--   A query has an acceptance probability, a memory cost and a distribution over masks. A spectral tilt controls the changes under a shift. The resulting bound charges all queries to a common entropy budget.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.EnlargedContact, CapacityGap.MaskEffectInclusion, CapacityGap.MeanAcceptance, CapacityGap.MemoryBudget.

import Definitions.hex_52.hex_02.Def_DVTree
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv

section

/- CapacityGap.EnlargedContact -/
noncomputable section
namespace Nonadditivity.EnlargedContact
open MaskDerivative SprinkledMask Finset
variable {m : ℕ}
local notation "Mask" => Fin m → Bool

theorem derivative (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    HasDerivAt (sprinkled f core l)
      (mean (fun b => deriv (mean (fun c => f (joinMask (core b) c))) s) l) s := by
  apply HasDerivAt.fun_sum
  intro b _
  exact (mean_hasDerivAt _ s).differentiableAt.hasDerivAt.const_mul _

/-- Eligible means outside both the chosen core and the added set. -/
theorem eligible (f : Mask → ℝ) (core : Mask → Mask) (l s : ℝ) :
    mean (fun b => mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
        f (Function.update (joinMask (core b) c) i true) - f (joinMask (core b) c)) s) l =
      (1-s)*deriv (sprinkled f core l) s := by
  let F (b : Mask) (c : Mask) := f (joinMask (core b) c)
  have each (b : Mask) : mean (fun c => ∑ i, if (joinMask (core b) c) i then 0 else
      f (Function.update (joinMask (core b) c) i true)-f (joinMask (core b) c)) s =
      (1-s)*deriv (mean (F b)) s := by
    rw [← eligible_slope]
    congr 1
    funext c
    apply Finset.sum_congr rfl
    intro i _
    by_cases hb : core b i=true
    · cases hc : c i <;> simp [F,join_update,joinMask,hb,hc,
        show Function.update (joinMask (core b) c) i true = joinMask (core b) c from
          (show (joinMask (core b) c) i = true by simp [joinMask,hb]) ▸ Function.update_eq_self i _]
    · cases hc : c i <;> simp [F,join_update,joinMask,Bool.eq_false_iff.mpr hb,hc]
  rw [(derivative f core l s).deriv]
  let w (b : Mask) := ∏ i, bit l (b i)
  change (∑ b, w b*mean _ s) = (1-s)*∑ b, w b*deriv (mean (F b)) s
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [each b]
  ring

end Nonadditivity.EnlargedContact

end
end

section

/- CapacityGap.MaskEffectInclusion -/
namespace Nonadditivity.SMFiniteShift
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A physical mask test stays invariant when further coordinates are retained. -/
theorem fixed_on_larger {p M : ℕ} [NeZero p] [Nonempty d]
    (S : PhysicalSprinkling.System p M d) (T U : Fin M → Bool)
    (extendsMask : ∀ i, T i = true → U i = true) (L : Matrix d d ℂ)
    (fixed : (MaskAction.conditionalChannel T S.U).map L = L) :
    (MaskAction.conditionalChannel U S.U).map L = L := by
  apply MaskIntersection.eq_of_coefficients S.W S.card S.orth
  intro v
  rw [MaskAction.conditional_coefficient S.U S.W S.conj]
  split_ifs with kept
  · rfl
  · have absent : ¬ ∀ i, v i ≠ 0 → T i = true :=
      fun ht => kept fun i hi => extendsMask i (ht i hi)
    simpa only [fixed, if_neg absent] using!
      (MaskAction.conditional_coefficient S.U S.W S.conj T L v).symm

end Nonadditivity.SMFiniteShift

end

section

/- CapacityGap.MeanAcceptance -/
noncomputable section
namespace Nonadditivity.MeanAcceptance
open Affinity Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {I : Type*} [Fintype I]

/-- Jensen for the square-root penalty in gentle measurement, including
zero-rejection outcomes and zero-mass queries. -/
theorem sqrt_mean (w δ : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i≤1)
    (hδ : ∀ i,0 ≤ δ i) : (∑ i,w i*Real.sqrt (δ i)) ≤ Real.sqrt (∑ i,w i*δ i) := by
  let m := ∑ i,w i*Real.sqrt (δ i)
  have var := Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_nonneg (hw i) (sq_nonneg (Real.sqrt (δ i)-m))
  have terms (i : I) : w i*(Real.sqrt (δ i)-m)^2 = w i*δ i - (w i*Real.sqrt (δ i))*(2*m) + w i*m^2 := by
    rw [sub_sq',Real.sq_sqrt (hδ i)]
    ring
  simp only [terms,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul] at var
  apply Real.le_sqrt_of_sq_le
  change m^2≤_
  change 0 ≤ _ - m*(2*m) + (∑ i,w i)*m^2 at var
  linarith only [var,mul_le_mul_of_nonneg_right hs (sq_nonneg m)]

end Nonadditivity.MeanAcceptance

end
end

section

/- CapacityGap.MemoryBudget -/
noncomputable section
namespace Nonadditivity.MemoryBudget
open MaskDerivative MaskCounts PhysicalSprinkling Finset
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_le {f g : Mask → ℝ} {l : ℝ} (hl : l∈Set.Icc 0 1) (h : ∀ b, f b≤g b) :
    mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2])

end Nonadditivity.MemoryBudget

end
end

section

/- CapacityGap.QueryAccounting -/
noncomputable section
namespace Nonadditivity.QueryAccounting
open Finset MaskDerivative PhysicalSprinkling SprinkledMask MaskCounts
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin m → Bool

def average (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :=
  mean (fun b => mean (fun c => ∑ i, if joinMask (bits (C b)) c i then 0 else f b c i) t) l

theorem thinning (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Fin m → ℝ) :
    average C l t (fun b _ i => f b i) =
      (1-t)*mean (fun b => ∑ i, if i∈C b then 0 else f b i) l := by
  have old (i : Fin m) (a : ℝ) :
      mean (fun c : Mask => if c i then 0 else a) t = (1-t)*a := by
    have single := MaskCounts.one t i
    have mass := MaskCounts.normalized (m:=m) t
    let w (b : Mask) := ∏ j,bit t (b j)
    have eq (b : Mask) : w b*(if b i then 0 else a)=(w b-w b*indicator i b)*a := by
      cases h : b i <;> simp [h,indicator]
    change (∑ b,w b*(if b i then 0 else a)) = _
    simp only [eq,← Finset.sum_mul,Finset.sum_sub_distrib]
    change ((∑ b : Mask,∏ j,bit t (b j))-mean (indicator i) t)*a = _
    rw [mass,single]
  have inner (b : Mask) : mean (fun c => ∑ i, if joinMask (bits (C b)) c i then 0 else f b i) t =
      (1-t)*∑ i, if i∈C b then 0 else f b i := by
    unfold mean
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases inside : i∈C b
    · simp [bits,joinMask,inside]
    · simpa only [bits,joinMask,decide_eq_false inside,Bool.false_or,if_neg inside,mean] using! old i (f b i)
  unfold average
  simp_rw [inner]
  let G (b : Mask) : ℝ := ∑ i, if i∈C b then 0 else f b i
  change (∑ b, (∏ i, bit l (b i))*((1-t)*G b)) = (1-t)*∑ b,(∏ i, bit l (b i))*G b
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem relative_entropy (P : System p m d) (ρ : Entropy.DensityMatrix d) (C : Mask → Finset (Fin m)) (l t : ℝ) :
    let b' := fun b c => joinMask (bits (C b)) c
    average C l t (fun b c i => Affinity.relativeEntropy (state P ρ (Function.update (b' b c) i true))
      (state P ρ (b' b c))) = (1-t)*deriv (sprinkled (deficit P ρ) (fun b => bits (C b)) l) t := by
  dsimp only
  rw [← EnlargedContact.eligible]
  unfold average
  congr 1
  funext b
  congr 1
  funext c
  apply Finset.sum_congr rfl
  intro i _
  cases h : joinMask (bits (C b)) c i <;> simp [h,eligible_identity]

end Nonadditivity.QueryAccounting

end
end

section

/- CapacityGap.QueryLaw -/
noncomputable section
namespace Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool

abbrev Row (C : Mask → Finset (Fin m)) :=
  (b : Mask) × (c : Mask) × {i : Fin m // joinMask (bits (C b)) c i=false}

def weight (C : Mask → Finset (Fin m)) (l t : ℝ) (a : Row C) :=
  (∏ i,bit l (a.1 i))*(∏ i,bit t (a.2.1 i))/(m:ℝ)

theorem sum (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :
    (∑ a : Row C,weight C l t a*f a.1 a.2.1 a.2.2.val) = average C l t f/(m:ℝ) := by
  have row (b c : Mask) : (∑ i : {i : Fin m // joinMask (bits (C b)) c i=false},f b c i.val) =
      ∑ i, if joinMask (bits (C b)) c i then 0 else f b c i := by
    rw [←Finset.sum_subtype (univ.filter (fun i => joinMask (bits (C b)) c i=false)) (by simp) (f b c),sum_filter]
    apply sum_congr rfl
    intro i _
    cases joinMask (bits (C b)) c i <;> simp
  simp only [Fintype.sum_sigma,weight,average,mean,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have h := row b c
  let u := ∏ i,bit l (b i)
  let v := ∏ i,bit t (c i)
  change (∑ i : {i : Fin m // joinMask (bits (C b)) c i=false},u*v/(m:ℝ)*f b c i.val) = _
  rw [← Finset.mul_sum,h,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [u,v]
  ring

theorem weight_pos (C : Mask → Finset (Fin m)) {l t : ℝ} (hl : l∈Set.Icc 0 1) (ht : t∈Set.Icc 0 1)
    (a : Row C) : 0≤weight C l t a := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply mul_nonneg <;> apply prod_nonneg <;> intro j _
  · cases a.1 j <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]
  · cases a.2.1 j <;> simp [bit,ht.1,sub_nonneg.mpr ht.2]

end Nonadditivity.QueryLaw

end
end

section

/- CapacityGap.CatalogueSharpQuery -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy Channels PhysicalSprinkling MaskDerivative SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Averaging the two-factor bound keeps both expectations on the same law. -/
theorem sharp_query_jensen {ι : Type*} [Fintype ι]
    (w D δ err : ι → ℝ) {a q κ : ℝ} (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i=1)
    (point : ∀ i, Real.exp (-D i - a*δ i) - q ≤ κ*(1-err i)) :
    Real.exp (-(∑ i, w i*D i) - a*(∑ i, w i*δ i)) - q ≤ κ*(1-∑ i, w i*err i) := by
  have exp := convexOn_exp.map_sum_le (t:=univ) (p:=fun i => -D i - a*δ i) (w:=w)
    (fun i _ => hw i) mass (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,mul_sub,mul_neg,sum_sub_distrib,sum_neg_distrib,
    mul_left_comm (w _) a,←mul_sum] at exp
  have total := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
  simp only [mul_left_comm (w _) κ,←mul_sum,mul_sub,mul_one,sum_sub_distrib,←sum_mul,mass,one_mul] at total
  simpa only [mul_sub,mul_one] using! (sub_le_sub_right exp q).trans total

variable {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "Mask" => Fin N → Bool

omit [Nonempty d] in
/-- A fixed observable has the same expectation before and after the mask twirl. -/
theorem fixed_expectation (P : System p N d) (ρ : DensityMatrix d) (T : Mask) (E : Mat d)
    (fixed : (MaskAction.conditionalChannel T P.U).map E = E) :
    ((state P ρ T).matrix*E).trace = (ρ.matrix*E).trace := by
  let A (z : Fin N → ZMod p) := P.U (MaskAction.erase T z)
  have add (y z : Fin N → ZMod p) : MaskAction.erase T (y+z) = MaskAction.erase T y + MaskAction.erase T z := by
    ext i; cases h : T i <;> simp [MaskAction.erase,h]
  have act (y z : Fin N → ZMod p) (X : Mat d) :
      Collision.translate A y (Collision.translate A z X) = Collision.translate A (y+z) X :=
    (Collision.translate_add P.U P.mul _ _ _).trans (congrArg (fun q => Collision.translate P.U q X) (add y z).symm)
  have term (y : Fin N → ZMod p) :
      ((A y : Mat d)*ρ.matrix*(A y : Mat d)ᴴ*E).trace = (ρ.matrix*E).trace := by
    have inv := Collision.conjugate_average A act E y
    change (KrausChannel.uniformUnitary A).map E = E at fixed
    rw [fixed] at inv
    change (A y : Mat d)*E*(A y : Mat d)ᴴ = E at inv
    have unit : (A y : Mat d)ᴴ*(A y : Mat d)=1 := Unitary.coe_star_mul_self _
    have reverse : (A y : Mat d)ᴴ*E*(A y : Mat d) = E := by
      calc
        _ = (A y : Mat d)ᴴ*((A y : Mat d)*E*(A y : Mat d)ᴴ)*(A y : Mat d) := by rw [inv]
        _ = ((A y : Mat d)ᴴ*(A y : Mat d))*E*((A y : Mat d)ᴴ*(A y : Mat d)) := by noncomm_ring
        _ = _ := by rw [unit,Matrix.one_mul,Matrix.mul_one]
    calc
      _ = ((A y : Mat d)*(ρ.matrix*(A y : Mat d)ᴴ*E)).trace := by congr 1; noncomm_ring
      _ = (ρ.matrix*((A y : Mat d)ᴴ*E*(A y : Mat d))).trace := by rw [Matrix.trace_mul_comm]; congr 1; noncomm_ring
      _ = _ := by rw [reverse]
  change (((KrausChannel.uniformUnitary A).map ρ.matrix)*E).trace = _
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map, Matrix.sum_mul,Matrix.smul_mul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,term,sum_const,card_univ,nsmul_eq_mul,
    one_div,Complex.ofReal_inv,Complex.ofReal_natCast,←mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=Fin N → ZMod p)),one_mul]

/-- Thinning eligible coordinates cannot increase the original total rejection.
The left hand side uses the actual masks of the heterogeneous trial. -/
theorem sharp_omitted_subset (C : Mask → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t : ℝ} (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hn : 0<N) (hl1 : l<1)
    (o : Mask → Fin N → ℝ) (ho : ∀ b i, 0≤o b i) :
    average C l t (fun b _ i => o b i)/(N:ℝ) ≤
      (1-l)*∑ j, SMFiniteBin.omittedWeight l j * o j.1 j.2 := by
  let f (b : Mask) := ∑ i, if b i then 0 else o b i
  let g (b : Mask) := ∑ i, if i∈C b then 0 else o b i
  have less (b) : g b ≤ f b := by
    apply sum_le_sum
    intro i _
    cases hb : b i
    · by_cases h : i ∈ C b <;> simp [h,ho]
    · have h : i∈C b := inc b (by simp [sites,hb])
      simp [h]
  have posg (b) : 0≤g b := sum_nonneg fun i _ => by split_ifs <;> simp [ho]
  have mg : 0 ≤ mean g l := sum_nonneg fun b _ => mul_nonneg
    (prod_nonneg fun i _ => by cases b i <;> simp [bit,hl.1,sub_nonneg.mpr hl.2]) (posg b)
  have bnd : (1-t)*mean g l ≤ mean f l :=
    (mul_le_of_le_one_left mg (by linarith only [ht.1])).trans (MemoryBudget.mean_le hl less)
  rw [thinning]
  change (1-t)*mean g l/N ≤ _
  apply (div_le_div_of_nonneg_right bnd (Nat.cast_nonneg _)).trans_eq
  have each (b : Mask) (i : Fin N) : SMFiniteBin.omittedWeight l (b,i)*o b i =
      Tilt.maskMass l b * (if b i then 0 else o b i)/(N*(1-l)) := by
    cases hi : b i <;> simp [SMFiniteBin.omittedWeight,hi,div_mul_eq_mul_div]
  rw [Fintype.sum_prod_type]
  simp only [each,←sum_div,←mul_sum]
  change mean f l / (N:ℝ) = (1-l)*(mean f l/((N:ℝ)*(1-l)))
  field_simp [(Nat.cast_pos.mpr hn : (0:ℝ)<N).ne',(sub_pos.mpr hl1).ne']

end Nonadditivity.DeterministicEntropy.Physical

end
end

section

/- CapacityGap.SMFiniteShiftRight -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

private def hs (X : Mat d) : EuclideanSpace ℂ (d × d) := WithLp.toLp 2 (Flagged.bellAmplitude X)

omit [DecidableEq d] in
private theorem pairing (A B : Mat d) : ⟪hs A, hs B⟫_ℂ = (Aᴴ*B).trace := by
  unfold hs
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct,mul_comm]

omit [DecidableEq d] in
private theorem hs_square (A : Mat d) : ‖hs A‖^2 = (Aᴴ*A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, pairing]
  rfl

private theorem unitary_norm (u v : unitary (Mat d)) (A : Mat d) :
    ‖hs ((u : Mat d)*A*(v : Mat d))‖ = ‖hs A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [hs_square,Matrix.conjTranspose_mul]
  have left : (u : Mat d)ᴴ*(u : Mat d) = 1 := Unitary.coe_star_mul_self _
  have right : (v : Mat d)*(v : Mat d)ᴴ = 1 := Unitary.coe_mul_star_self _
  have rotate :
      (((v : Mat d)ᴴ*(Aᴴ*(u : Mat d)ᴴ))*((u : Mat d)*A*(v : Mat d))).trace =
        (Aᴴ*A).trace := by
    calc
      _ = ((v : Mat d)ᴴ*(Aᴴ*((u : Mat d)ᴴ*(u : Mat d))*A)*(v : Mat d)).trace := by
        congr 1; noncomm_ring
      _ = _ := by rw [left,Matrix.mul_one,Matrix.trace_mul_cycle,right,Matrix.one_mul]
  exact congrArg Complex.re rotate

/-- Right-boundary estimate for the weighted quantum shift test. Each of the
three phases is an arbitrary unitary. Only the tested factors are Hermitian. -/
theorem right_boundary_hs (X P Y : Mat d)
    (hX : X.IsHermitian) (hP : P.IsHermitian) (hY : Y.IsHermitian) (mass : (X^2).trace.re = 1)
    (u v w : unitary (Mat d)) :
    ‖(X*(u:Mat d)*(v:Mat d)*P*Y*(w:Mat d)*Y*P*(v:Mat d)).trace‖ ≤
      Real.sqrt ((Y^2*P^2*Y^2*P^2).trace.re) := by
  let R := Y*P
  let B := R*Rᴴ
  let T := Rᴴ*(w:Mat d)*R
  have hB : Bᴴ = B := by simp [B, Matrix.conjTranspose_mul]
  have hR : Rᴴ=P*Y := by simp only [R,Matrix.conjTranspose_mul,hP.eq,hY.eq]
  have hBnorm : ‖hs B‖ = Real.sqrt ((Y^2*P^2*Y^2*P^2).trace.re) := by
    have shape : B = Y*P^2*Y := by dsimp only [B]; rw [hR]; dsimp only [R]; noncomm_ring
    have tr : (B*B).trace = (Y^2*P^2*Y^2*P^2).trace := by
      calc
        _ = (Y*(P^2*Y^2*P^2)*Y).trace := by rw [shape]; congr 1; noncomm_ring
        _ = _ := by rw [Matrix.trace_mul_cycle]; congr 1; noncomm_ring
    rw [←Real.sqrt_sq (norm_nonneg (hs B)), hs_square, hB, tr]
  have hT : ‖hs T‖ ≤ ‖hs B‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    let rotated := (w:Mat d)ᴴ*B*(w:Mat d)
    have tr : (Tᴴ*T).trace = (B*rotated).trace := by
      have adjT : Tᴴ = Rᴴ*(w:Mat d)ᴴ*R := by
        simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
      rw [adjT]
      calc
        _ = (Rᴴ*rotated*R).trace := by dsimp only [T,rotated,B]; congr 1; noncomm_ring
        _ = _ := Matrix.trace_mul_cycle _ _ _
    have cs := norm_inner_le_norm (𝕜:=ℂ) (hs B) (hs rotated)
    rw [pairing,hB] at cs
    rw [show ‖hs rotated‖ = ‖hs B‖ from unitary_norm (star w) w B] at cs
    rw [hs_square T,tr]
    exact (Complex.re_le_norm _).trans (cs.trans_eq (sq _).symm)
  have hXnorm : ‖hs X‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [hs_square, hX.eq, ←sq, one_pow] using! mass
  have form : X*(u:Mat d)*(v:Mat d)*P*Y*(w:Mat d)*Y*P*(v:Mat d) =
      X*(((u*v:unitary (Mat d)):Mat d)*T*(v:Mat d)) := by
    dsimp only [T]
    rw [hR]
    change _ = X*(((u:Mat d)*(v:Mat d))*(P*Y*(w:Mat d)*(Y*P))*(v:Mat d))
    noncomm_ring
  have cs := norm_inner_le_norm (𝕜:=ℂ) (hs X) (hs (((u*v:unitary (Mat d)):Mat d)*T*(v:Mat d)))
  rw [pairing, hX.eq, hXnorm, one_mul, unitary_norm] at cs
  rw [form,←hBnorm]
  exact cs.trans hT

end Nonadditivity.SMFiniteShift

end
end

section

/- CapacityGap.SMFiniteTiltInterpolation -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Complex Complex.HadamardThreeLines Filter
open scoped Topology RealInnerProductSpace

/-- A complex exponential polynomial is uniformly bounded on the closed unit strip. -/
private theorem strip_bounded {I : Type*} [Fintype I] (c : I → ℂ) (t : I → ℝ) :
    BddAbove ((norm ∘ (fun z : ℂ => ∑ i, c i * Complex.exp (z * t i))) ''
      verticalClosedStrip 0 1) := by
  refine ⟨∑ i, ‖c i‖ * Real.exp |t i|, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hmul := mul_le_mul_of_nonneg_right (hz.2 : z.re ≤ 1) (abs_nonneg (t i))
  have h := mul_le_mul_of_nonneg_left (le_abs_self (t i)) (hz.1 : 0 ≤ z.re)
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)

/-- Upper derivative at the left boundary of a finite analytic family. -/
theorem log_gain_of_boundary {I : Type*} [Fintype I] (c : I → ℂ) (t : I → ℝ)
    (h0 : (∑ i, c i) = 1) {gain : ℝ} (hgain : 0 < gain)
    (left : ∀ z : ℂ, z.re = 0 → ‖∑ i, c i * Complex.exp (z*t i)‖ ≤ 1)
    (right : ∀ z : ℂ, z.re = 1 → ‖∑ i, c i * Complex.exp (z*t i)‖ ≤ gain) :
    (∑ i, c i * t i).re ≤ Real.log gain := by
  let f (z : ℂ) := ∑ i, c i * Complex.exp (z*t i)
  have diff : Differentiable ℂ f := by dsimp only [f]; fun_prop
  have interp (x : ℝ) (hx : x ∈ Set.Icc 0 1) : (f x).re ≤ Real.exp (x * Real.log gain) := by
    have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' f (z := (x:ℂ)) hx
      diff.diffContOnCl (strip_bounded c t) (fun z hz => left z hz) (fun z hz => right z hz)
    rw [Real.one_rpow,one_mul,Real.rpow_def_of_pos hgain,mul_comm] at h
    exact (Complex.re_le_norm _).trans h
  have df : HasDerivAt f (∑ i, c i*t i) (0:ℂ) := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using! (((hasDerivAt_id (0:ℂ)).mul_const (t i:ℂ)).cexp.const_mul (c i))
  have dg := ((hasDerivAt_id (0:ℝ)).mul_const (Real.log gain)).exp
  have df' := df.real_of_complex
  simp only [id_eq,zero_mul,Real.exp_zero,one_mul] at dg
  change HasDerivAt (fun x : ℝ => (f x).re) _ 0 at df'
  have diff' := (df'.sub dg).tendsto_slope_zero_right
  have rightSlope : ∀ᶠ x : ℝ in 𝓝[>] 0,
      x⁻¹ • (((fun y : ℝ => (f y).re - Real.exp (y * Real.log gain)) (0+x)) -
        ((fun y : ℝ => (f y).re - Real.exp (y * Real.log gain)) 0)) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with x hx hx'
    have h := interp x ⟨le_of_lt hx,hx'⟩
    have f0 : f 0 = 1 := by simpa [f] using! h0
    simpa only [zero_add,zero_mul,Real.exp_zero,Complex.ofReal_zero,f0,Complex.one_re,sub_self,sub_zero,smul_eq_mul]
      using (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hx)) (sub_nonpos.mpr h))
  exact sub_nonpos.mp (le_of_tendsto diff' rightSlope)

end Nonadditivity.SMFiniteTilt

end
end

section

/- CapacityGap.SMFiniteShiftStrip -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Finset
open scoped Matrix

variable {d I : Type*} [Fintype d] [Fintype I]
local notation "Mat" => Matrix d d ℂ

/-- A finite sum of matrix-valued exponentials on the strip. -/
def flow (X : I → Mat) (s : I → ℝ) (z : ℂ) := ∑ i, Complex.exp (z*(s i:ℂ)) • X i

/-- Zeroth and first derivatives of a finite four-factor product. -/
theorem four_boundary (X₁ X₂ X₃ X₄ : I → Mat) (s₁ s₂ s₃ s₄ : I → ℝ)
    {gain : ℝ} (pos : 0 < gain)
    (normalized : ((∑ i,X₁ i)*(∑ i,X₂ i)*(∑ i,X₃ i)*(∑ i,X₄ i)).trace=1)
    (left : ∀ z : ℂ, z.re=0 →
      ‖(flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace‖ ≤ 1)
    (right : ∀ z : ℂ, z.re=1 →
      ‖(flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace‖ ≤ gain) :
    let Y := fun (X : I → Mat) => ∑ i, X i
    let T := fun (X : I → Mat) (s : I → ℝ) => ∑ i, (s i:ℂ) • X i
    (T X₁ s₁*Y X₂*Y X₃*Y X₄ + Y X₁*T X₂ s₂*Y X₃*Y X₄ +
        Y X₁*Y X₂*T X₃ s₃*Y X₄ + Y X₁*Y X₂*Y X₃*T X₄ s₄).trace.re ≤ Real.log gain := by
  intro Y T
  let C (u : I×I×I×I) := (X₁ u.2.2.2*X₂ u.2.2.1*X₃ u.2.1*X₄ u.1).trace
  let e (u : I×I×I×I) := s₁ u.2.2.2+s₂ u.2.2.1+s₃ u.2.1+s₄ u.1
  have expand (v₁ v₂ v₃ v₄ : I → ℂ) :
      (∑ u : I×I×I×I, C u*(v₁ u.2.2.2*v₂ u.2.2.1*v₃ u.2.1*v₄ u.1)) =
      ((∑ i, v₁ i • X₁ i)*(∑ i,v₂ i • X₂ i)*(∑ i,v₃ i • X₃ i)*(∑ i,v₄ i • X₄ i)).trace := by
    simp only [Fintype.sum_prod_type, C, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by ring
  have power (z : ℂ) :
      (∑ u, C u*Complex.exp (z*(e u:ℂ))) =
      (flow X₁ s₁ z*flow X₂ s₂ z*flow X₃ s₃ z*flow X₄ s₄ z).trace := by
    simpa only [flow,e,Complex.ofReal_add,mul_add,Complex.exp_add] using!
      expand (fun i => Complex.exp (z*(s₁ i:ℂ))) (fun i => Complex.exp (z*(s₂ i:ℂ)))
        (fun i => Complex.exp (z*(s₃ i:ℂ))) (fun i => Complex.exp (z*(s₄ i:ℂ)))
  have zero : ∑ u, C u=1 := by
    simpa only [mul_one,one_smul] using! (expand (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)).trans (by simpa using normalized)
  have cut := SMFiniteTilt.log_gain_of_boundary C e zero pos
    (fun z hz => by rw [power]; exact left z hz) (fun z hz => by rw [power]; exact right z hz)
  have t₁ := expand (fun i => (s₁ i:ℂ)) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have t₂ := expand (fun _ => 1) (fun i => (s₂ i:ℂ)) (fun _ => 1) (fun _ => 1)
  have t₃ := expand (fun _ => 1) (fun _ => 1) (fun i => (s₃ i:ℂ)) (fun _ => 1)
  have t₄ := expand (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun i => (s₄ i:ℂ))
  simp only [one_smul,one_mul,mul_one] at t₁ t₂ t₃ t₄
  simpa only [Y,T,Matrix.trace_add,←t₁,←t₂,←t₃,←t₄,e,Complex.ofReal_add,
    mul_add,sum_add_distrib] using cut

end Nonadditivity.SMFiniteShift

end
end

section

/- CapacityGap.SMFiniteShiftSpectrum -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The complex spectral multiplier in a given orthonormal eigenbasis. -/
def spec (U : unitary (Mat d)) (f : d → ℂ) : Mat d :=
  Unitary.conjStarAlgAut ℂ (Mat d) U (Matrix.diagonal f)

theorem spec_mul (U : unitary (Mat d)) (f g : d → ℂ) :
    spec U f * spec U g = spec U (fun i => f i*g i) := by
  simp only [spec, ←map_mul, Matrix.diagonal_mul_diagonal]

theorem spec_one (U : unitary (Mat d)) : spec U (fun _ => 1) = 1 := by
  rw [spec,Matrix.diagonal_one,map_one]

theorem spec_smul (U : unitary (Mat d)) (c : ℂ) (f : d → ℂ) :
    c • spec U f = spec U (fun i => c*f i) := by
  rw [spec, ←map_smul, ←Matrix.diagonal_smul]
  rfl

theorem spec_adj (U : unitary (Mat d)) (f : d → ℂ) :
    (spec U f)ᴴ = spec U (fun i => star (f i)) := by
  change star ((Unitary.conjStarAlgAut ℂ (Mat d) U) _) = _
  rw [←map_star]
  simp only [spec,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  rfl

/-- Eigenprojectors, multiplied by the zeroth-order weights of the flow. -/
def terms (U : unitary (Mat d)) (b : d → ℂ) (i : d) : Mat d :=
  b i • spec U (fun j => if j=i then 1 else 0)

theorem sum_terms (U : unitary (Mat d)) (b f : d → ℂ) :
    ∑ i, f i • terms U b i = spec U (fun i => f i*b i) := by
  simp only [terms, smul_smul, spec, ←map_smul, ←map_sum]
  congr 1
  ext j k : 1
  by_cases jk : j = k
  · subst k
    simp [Matrix.sum_apply,Matrix.smul_apply,mul_ite]
  · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ jk]

theorem sum_terms_one (U : unitary (Mat d)) (b : d → ℂ) :
    ∑ i, terms U b i = spec U b := by
  simpa only [one_smul,one_mul] using! sum_terms U b (fun _ => 1)

theorem flow_terms (U : unitary (Mat d)) (b : d → ℂ) (s : d → ℝ) (z : ℂ) :
    flow (terms U b) s z = spec U (fun i => Complex.exp (z*(s i:ℂ))*b i) := sum_terms U b _

/-- Unitary formed from the imaginary part of a spectral exponential. -/
def phase (U : unitary (Mat d)) (s : d → ℝ) (z : ℂ) : unitary (Mat d) := by
  let v (i : d) := Complex.exp ((z.im*(s i):ℝ)*Complex.I)
  refine ⟨spec U v, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  change spec U v*(spec U v)ᴴ=1
  rw [spec_adj,spec_mul,←spec_one U]
  congr 1
  funext i
  rw [show v i*star (v i)=(Complex.normSq (v i):ℂ) from Complex.mul_conj _,
    Complex.normSq_eq_norm_sq]
  simp [v,Complex.norm_exp]

/-- At either boundary the radial and phase parts factor in either order. -/
theorem flow_factor (U : unitary (Mat d)) (b : d → ℝ) (s : d → ℝ) (z : ℂ) :
    let R := spectral U (fun i => b i*Real.exp (z.re*s i))
    let V := (phase U s z : Mat d)
    flow (terms U (fun i => (b i:ℂ))) s z = R*V ∧ R*V=V*R := by
  intro R V
  have phi (i : d) : Complex.exp (z*(s i:ℂ)) =
      (Real.exp (z.re*s i):ℂ) * Complex.exp ((z.im*s i:ℝ)*Complex.I) := by
    rw [Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  change _ = spec U _*spec U _ ∧ spec U _*spec U _=spec U _*spec U _
  simp only [flow_terms,spec_mul,phi, Complex.ofReal_mul]
  exact ⟨congrArg (spec U) (funext fun i => by ring),congrArg (spec U) (funext fun i => by ring)⟩

/-- A product of contractions is again a contraction, in the matrix order. -/
theorem contraction_mul (X Y : Mat d) (hx : Xᴴ*X ≤ 1) (hy : Yᴴ*Y ≤ 1) :
    (X*Y)ᴴ*(X*Y) ≤ 1 := by
  have h := (Matrix.le_iff.mp hx).conjTranspose_mul_mul_same Y
  have first : (X*Y)ᴴ*(X*Y) ≤ Yᴴ*Y := by
    apply Matrix.le_iff.mpr
    simpa only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc] using! h
  exact first.trans hy

/-- A normalized positive input bounds the trace of every physical contraction. -/
theorem state_trace_contraction (a : DensityMatrix d) (P : Mat d) (hP : Pᴴ*P ≤ 1) :
    ‖(a.matrix*P).trace‖ ≤ 1 := by
  simpa only [QIT.traceNorm_posSemidef_eq_trace_re _ a.positive, a.normalized,Complex.one_re] using!
    QIT.traceNorm_variational_contraction_abs_trace_le a.matrix P hP

end Nonadditivity.SMFiniteShift

end
end

section

/- CapacityGap.SMFiniteShiftSupport -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

def live (x : ℝ) : ℝ := if x=0 then 0 else 1

theorem spectral_mul (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i*g i) := by
  simp only [spectral,←map_mul, Matrix.diagonal_mul_diagonal,Complex.ofReal_mul]

theorem support (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix) :
    let P := spectral (basis b) (fun i => live (b.weights i))
    a.matrix*P=a.matrix ∧ P*a.matrix=a.matrix ∧ P*P=P ∧ Pᴴ=P ∧ P ≤ 1 := by
  intro P
  have ph : Pᴴ=P := (spectral_psd (basis b) _ (fun i => by simp only [live]; split <;> norm_num)).isHermitian.eq
  have sq : P*P=P := by
    dsimp only [P]; rw [spectral_mul]; congr 1; funext i; simp only [live]; split <;> norm_num
  have bp : b.matrix*P=b.matrix := by
    dsimp only [P]
    conv_lhs => rw [←spectral_weights b,spectral_mul]
    rw [←spectral_weights b]
    congr 1; funext i; by_cases h : b.weights i=0 <;> simp [live,h]
  let Q := 1-P
  have hermQ : Qᴴ=Q := by simp [Q,ph]
  have bQ : b.matrix*Q=0 := by simp [Q,Matrix.mul_sub,bp]
  have nonneg := a.positive.conjTranspose_mul_mul_same Q
  have le := (Matrix.le_iff.mp dom).conjTranspose_mul_mul_same Q
  change (Qᴴ*(K • b.matrix-a.matrix)*Q).PosSemidef at le
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,bQ,Matrix.mul_zero,smul_zero,zero_sub] at le
  have zero : Qᴴ*(a.matrix*Q)=0 := le_antisymm (neg_nonneg.mp le.nonneg)
    (by simpa only [Matrix.mul_assoc] using! nonneg.nonneg)
  have hroot : (root a*Q)ᴴ*(root a*Q)=0 := by
    rw [Matrix.conjTranspose_mul,(root_psd a).isHermitian.eq,Matrix.mul_assoc,
      ←Matrix.mul_assoc (root a),root_sq,zero]
  have gate : root a*Q=0 := (CStarRing.star_mul_self_eq_zero_iff (root a*Q)).mp hroot
  have aq : a.matrix*Q=0 := by rw [←root_sq a, Matrix.mul_assoc,gate,Matrix.mul_zero]
  have ap : a.matrix*P=a.matrix := (sub_eq_zero.mp (by simpa only [Q,Matrix.mul_sub,Matrix.mul_one] using! aq : a.matrix-a.matrix*P=0)).symm
  have psd := Matrix.posSemidef_conjTranspose_mul_self Q
  rw [hermQ] at psd
  have qq : Q*Q=Q := by dsimp only [Q]; noncomm_ring [sq]
  rw [qq] at psd
  exact ⟨ap,by simpa only [Matrix.conjTranspose_mul,a.positive.isHermitian.eq,ph] using! congrArg Matrix.conjTranspose ap,
    sq,ph, Matrix.le_iff.mpr psd⟩

/-- For an effect, the logarithm of one plus c times its eigenvalue lies
above the line joining its values at zero and one. -/
theorem log_chord {x c : ℝ} (hx : 0≤x) (hx' : x≤1) (hc : 0<c) :
    x*Real.log (1+c) ≤ Real.log (1+c*x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (x:=(1:ℝ)) (y:=1+c)
    (show 0<(1:ℝ) by norm_num) (show 0<1+c by linarith) (sub_nonneg.mpr hx') hx (sub_add_cancel _ _)
  simpa only [smul_eq_mul,Real.log_one,mul_zero,zero_add,
    show (1-x)*1+x*(1+c)=1+c*x by ring] using h

end Nonadditivity.SMFiniteShift

end
end

section

/- CapacityGap.SMFiniteShiftGibbs -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem on_left (U : unitary (Mat d)) (u s : d → ℝ) {z : ℂ} (hz : z.re=0) :
    flow (terms U (fun i => (u i:ℂ))) s z = spectral U u*(phase U s z : Mat d) := by
  simpa only [hz,zero_mul,Real.exp_zero,mul_one] using! (flow_factor U u s z).1

private theorem radial_one {x : ℝ} (hx : 0≤x) :
    x * Real.exp (-(Real.log x)/2) = Real.sqrt x := by
  rcases hx.eq_or_lt with eq | pos
  · simp [←eq]
  rw [neg_div,Real.exp_neg,Real.exp_half,Real.exp_log pos]
  calc
    _ = (Real.sqrt x*Real.sqrt x)*(Real.sqrt x)⁻¹ := congrArg (· * (Real.sqrt x)⁻¹) (Real.mul_self_sqrt hx).symm
    _ = _ := by rw [mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr pos).ne',mul_one]

private theorem radial_two {x : ℝ} (hx : 0≤x) :
    live x * Real.exp (Real.log x/4) = Real.sqrt (Real.sqrt x) := by
  rcases hx.eq_or_lt with eq | pos
  · simp [←eq,live]
  rw [live, if_neg pos.ne',one_mul,show Real.log x/4=(Real.log x/2)/2 by ring,
    Real.exp_half,Real.exp_half,Real.exp_log pos]

/-- A square-trace variational bound. The reference may be singular.
The four-factor interpolation supplies the trace estimate directly in
finite dimension. Relative entropy is in nats. -/
theorem tilted_trace (a b : DensityMatrix d) {K : ℝ} (dom : a.matrix ≤ K • b.matrix)
    (U : unitary (Mat d)) (g : d → ℝ) (hg : ∀ i, 0<g i)
    (positive : 0 < (spectral U g*root b*spectral U g*root b).trace.re) :
    Real.exp (2*(a.matrix*spectral U (fun i => Real.log (g i))).trace.re-relativeEntropy a b) ≤
      (spectral U g*root b*spectral U g*root b).trace.re := by
  let V := basis a
  let W := basis b
  let mask (i : d) := live (b.weights i)
  let P := spectral W mask
  let sa (i : d) := -(Real.log (a.weights i))/2
  let sb (i : d) := Real.log (b.weights i)/4
  let sg (i : d) := Real.log (g i)
  let X := terms V (fun i => (a.weights i:ℂ))
  let Y := terms W (fun i => (mask i:ℂ))
  let Z := terms U (fun _ => (1:ℂ))
  let H := spectral U sg
  let E := spectral U g
  let budget := (E*root b*E*root b).trace.re
  have hs := support a b dom
  change a.matrix*P=a.matrix ∧ P*a.matrix=a.matrix ∧ P*P=P ∧ Pᴴ=P ∧ P≤1 at hs
  obtain ⟨aP,Pa,Psq,Ph,Ple⟩ := hs
  have sx : (∑ i,X i) = a.matrix := (sum_terms_one V _).trans (spectral_weights a)
  have sy : (∑ i,Y i) = P := sum_terms_one W _
  have sz : (∑ i,Z i) = 1 := (sum_terms_one U _).trans (spec_one U)
  have zero : ((∑ i,X i)*(∑ i,Y i)*(∑ i,Z i)*(∑ i,Y i)).trace=1 := by
    rw [sx,sy,sz,aP,Matrix.mul_one,aP,a.normalized]
  have atLeft (z : ℂ) (hz : z.re=0) :
      ‖(flow X sa z*flow Y sb z*flow Z sg z*flow Y sb z).trace‖ ≤ 1 := by
    have st : flow X sa z = a.matrix*(phase V sa z:Mat d) :=
      (on_left V a.weights sa hz).trans (by dsimp only [V]; rw [spectral_weights])
    have mid : flow Y sb z = P*(phase W sb z:Mat d) := on_left W mask sb hz
    have endp : flow Z sg z = (phase U sg z:Mat d) := by
      have he := on_left U (fun _ => 1) sg hz
      change flow Z sg z = spec U (fun _ => 1)*(phase U sg z:Mat d) at he
      rwa [spec_one,Matrix.one_mul] at he
    have unit (S : unitary (Mat d)) : (S:Mat d)ᴴ*(S:Mat d) ≤ 1 :=
      (Unitary.coe_star_mul_self S).le
    have pm : (P*(phase W sb z:Mat d))ᴴ*(P*(phase W sb z:Mat d)) ≤ 1 :=
      contraction_mul _ _ (by rw [Ph,Psq]; exact Ple) (unit _)
    have hit := state_trace_contraction a _ (contraction_mul _ _ (contraction_mul _ _
      (contraction_mul _ _ (unit (phase V sa z)) pm) (unit (phase U sg z))) pm)
    simpa only [st,mid,endp,Matrix.mul_assoc] using! hit
  let T := spectral W (fun i => Real.sqrt (Real.sqrt (b.weights i)))
  let R := spectral U (fun i => Real.sqrt (g i))
  have tt : T^2 = root b := by
    rw [sq,spectral_mul]
    exact congrArg (spectral W) (funext fun i => Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have rr : R^2 = E := by
    rw [sq,spectral_mul]
    exact congrArg (spectral U) (funext fun i => Real.mul_self_sqrt (hg i).le)
  have atRight (z : ℂ) (hz : z.re=1) :
      ‖(flow X sa z*flow Y sb z*flow Z sg z*flow Y sb z).trace‖ ≤ Real.sqrt budget := by
    let u := phase V sa z
    let v := phase W sb z
    let w := phase U sg z
    have rx : flow X sa z = root a*(u:Mat d) := by
      simpa only [hz,one_mul,sa,radial_one (a.weights_nonneg _)] using! (flow_factor V a.weights sa z).1
    have ry := flow_factor W mask sb z
    change flow Y sb z = spectral W (fun i => mask i*Real.exp (z.re*sb i))*(v:Mat d) ∧ _ at ry
    simp only [hz,one_mul,mask,sb,radial_two (b.weights_nonneg _)] at ry
    change flow Y sb z = T*(v:Mat d) ∧ T*(v:Mat d)=(v:Mat d)*T at ry
    have rz : flow Z sg z = E*(w:Mat d) := by
      simpa only [hz,one_mul,sg,Real.exp_log (hg _)] using! (flow_factor U (fun _=>1) sg z).1
    have commute : R*(w:Mat d) = (w:Mat d)*R := by
      change spec U _*spec U _ = spec U _*spec U _
      rw [spec_mul,spec_mul]
      exact congrArg (spec U) (funext fun _ => mul_comm _ _)
    have remid : E*(w:Mat d) = R*(w:Mat d)*R := by
      rw [←rr,sq,Matrix.mul_assoc]
      calc
        _ = R*((w:Mat d)*R) := congrArg (R * ·) commute
        _ = _ := (Matrix.mul_assoc _ _ _).symm
    have test := right_boundary_hs (root a) T R (root_psd a).isHermitian
      (spectral_psd W _ (fun i => Real.sqrt_nonneg _)).isHermitian
      (spectral_psd U _ (fun i => Real.sqrt_nonneg _)).isHermitian
      (by rw [sq,root_sq,a.normalized,Complex.one_re]) u v w
    rw [tt,rr] at test
    rw [rx,rz,remid]
    calc
      _ = ‖(root a*(u:Mat d)*(v:Mat d)*T*R*(w:Mat d)*R*T*(v:Mat d)).trace‖ := by
        have pair : root a*(u:Mat d)*(T*(v:Mat d)) = root a*(u:Mat d)*(v:Mat d)*T := by
          calc
            _ = (root a*(u:Mat d))*((v:Mat d)*T) := congrArg (root a*(u:Mat d) * ·) ry.2
            _ = _ := (Matrix.mul_assoc _ _ _).symm
        rw [ry.1,pair]
        simp only [Matrix.mul_assoc]
      _ ≤ _ := test
  have interp := four_boundary X Y Z Y sa sb sg sb (Real.sqrt_pos.mpr positive) zero atLeft atRight
  dsimp only at interp
  rw [sx,sy,sz] at interp
  have dx : (∑ i,(sa i:ℂ) • X i) = (-(1/2):ℂ) • (logState a * a.matrix) := by
    rw [sum_terms]
    conv_rhs => rw [←spectral_weights a,logState,spectral_mul]
    change spec V _ = (-(1/2):ℂ) • spec V _
    rw [spec_smul]
    apply congrArg (spec V)
    funext i
    dsimp only [sa,Function.comp_apply]
    push_cast
    ring
  have dy : (∑ i,(sb i:ℂ) • Y i) = (1/4:ℂ) • logState b := by
    rw [sum_terms]
    change spec W _ = (1/4:ℂ) • spec W _
    rw [spec_smul]
    apply congrArg (spec W)
    funext i
    by_cases h : b.weights i=0 <;> (simp [sb,mask,live,h,Function.comp_apply]; try ring)
  have dz : (∑ i, (sg i:ℂ) • Z i) = H := by simp only [Z,sum_terms,mul_one]; rfl
  rw [dx,dy,dz] at interp
  have rotate (M : Mat d) : (a.matrix*M*P).trace=(a.matrix*M).trace := by
    rw [Matrix.trace_mul_cycle,Pa]
  have result : -((a.matrix*logState a).trace.re)/2 + ((a.matrix*logState b).trace.re)/2 +
      (a.matrix*H).trace.re ≤ Real.log (Real.sqrt budget) := by
    have logP : logState a*a.matrix*P = logState a*a.matrix := by rw [Matrix.mul_assoc,aP]
    have negc (x : ℂ) : ((-(1/2):ℂ)*x).re = -x.re/2 := by
      rw [show (-(1/2):ℂ) = ((-(1/2):ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]; ring
    have quarter (x : ℂ) : ((1/4:ℂ)*x).re=x.re/4 := by
      rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul]; ring
    simp only [Matrix.mul_one,aP,Matrix.smul_mul,Matrix.mul_smul,logP,Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul,rotate, Matrix.trace_mul_comm (logState a) a.matrix,
      Complex.add_re, negc, quarter] at interp
    linarith only [interp]
  rw [Real.log_sqrt positive.le] at result
  apply (Real.le_log_iff_exp_le positive).mp
  unfold relativeEntropy
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith only [result]

end Nonadditivity.SMFiniteShift

end
end

section

/- CapacityGap.SMFiniteShiftPenalty -/
noncomputable section
namespace Nonadditivity.SMFiniteShift
open Affinity Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem spectral_scalar (U : unitary (Mat d)) (f : d → ℝ) (r : ℝ) :
    spectral U (fun i => r*f i) = (r:ℂ) • spectral U f := by
  simp only [spectral,Complex.ofReal_mul,←map_smul]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal,h]

private theorem spec_sub (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U (fun i => f i-g i) = spectral U f - spectral U g := by
  simp only [spectral,Complex.ofReal_sub,←map_sub]
  congr 1
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal,h]

private theorem spec_one_add (U : unitary (Mat d)) (f : d → ℝ) :
    spectral U (fun i => 1+f i) = 1+spectral U f := by
  have eq : Matrix.diagonal (fun i => ((1+f i : ℝ):ℂ)) =
      (1 : Mat d)+Matrix.diagonal (fun i => (f i : ℂ)) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal,h]
  simp only [spectral,eq,map_add,map_one]

/-- Gibbs interpolation for the positive filter I+cL gives the finite
translated-test penalty, including when either state is singular. -/
theorem effect_shift_penalty {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) (L : Mat d) {K : ℝ}
    (dom : a.matrix ≤ K • b.matrix) (pos : 0 ≤ L) (con : L ≤ 1) (c : ℝ) (hc : 0<c) :
    Real.exp (-relativeEntropy a b-2*(1-(a.matrix*L).trace.re)*Real.log (1+c))-
      (1+2*c)/c^2 ≤ (L*CFC.sqrt b.matrix*L*CFC.sqrt b.matrix).trace.re := by
  let hL := (Matrix.nonneg_iff_posSemidef.mp pos).isHermitian
  let U := hL.eigenvectorUnitary
  let f := hL.eigenvalues
  have fL : spectral U f = L := hL.spectral_theorem.symm
  have fp (i : d) : 0 ≤ f i := (Matrix.nonneg_iff_posSemidef.mp pos).eigenvalues_nonneg i
  have f1 (i : d) : f i ≤ 1 := by
    have h : L ≤ algebraMap ℝ (Mat d) 1 := by simpa using! con
    exact (le_algebraMap_iff_spectrum_le (R:=ℝ)).mp h _ (hL.eigenvalues_mem_spectrum_real i)
  let g (i : d) := 1+c*f i
  have gp (i : d) : 0<g i := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc.le (fp i))
  let X := root b
  let B := spectral U g
  have ma : B = 1+(c:ℂ) • L := by dsimp only [B,g]; rw [spec_one_add,spectral_scalar,fL]
  let v := (a.matrix*L).trace.re
  let u := (b.matrix*L).trace.re
  let t := (L*X*L*X).trace.re
  have up : 0 ≤ u := (Complex.nonneg_iff.mp
    (AdjointPurity.trace_mul_nonneg b.positive (Matrix.nonneg_iff_posSemidef.mp pos))).1
  have ub : u ≤ 1 := by simpa [u,b.normalized] using! trace_mono _ b.positive con
  have tp : 0 ≤ t := by
    have h := (root_psd b).mul_mul_conjTranspose_same L
    rw [hL.eq] at h
    exact (Complex.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg h (root_psd b))).1
  have cyc : (X*L*X).trace = (b.matrix*L).trace := by
    rw [Matrix.trace_mul_comm (X*L),←Matrix.mul_assoc,root_sq]
  have cyc' : (L*X*X).trace = (b.matrix*L).trace := by
    rw [Matrix.mul_assoc,root_sq,Matrix.trace_mul_comm]
  have expan : (B*X*B*X).trace.re = 1 + 2*c*u + c^2*t := by
    rw [ma]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
    simp only [cyc,cyc',show X*X=b.matrix from root_sq b,b.normalized,Complex.add_re,
      Complex.re_ofReal_mul,Complex.one_re]
    dsimp only [u,t]; ring
  have bp : 0 < (B*X*B*X).trace.re := by
    rw [expan]; positivity
  let C := spectral U (fun i => Real.log (g i))
  have logop : ((Real.log (1+c):ℝ):ℂ) • L ≤ C := by
    apply Matrix.le_iff.mpr
    have h := spectral_psd U (fun i => Real.log (g i) - Real.log (1+c)*f i)
      (fun i => sub_nonneg.mpr (by simpa only [g,mul_comm (Real.log _) (f i)] using! log_chord (fp i) (f1 i) hc))
    rw [spec_sub,spectral_scalar,fL] at h
    exact h
  have mono := trace_mono _ a.positive logop
  change _ ≤ (a.matrix*C).trace.re at mono
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at mono
  have store := tilted_trace a b dom U g gp bp
  change Real.exp (2*(a.matrix*C).trace.re-relativeEntropy a b) ≤ (B*X*B*X).trace.re at store
  rw [expan] at store
  let z := -relativeEntropy a b-2*(1-v)*Real.log (1+c)
  have identity : Real.exp (2*Real.log (1+c)+z) = (1+c)^2*Real.exp z := by
    rw [Real.exp_add,show 2*Real.log (1+c)=Real.log (1+c)+Real.log (1+c) by ring,Real.exp_add,
      Real.exp_log (by linarith : 0<1+c),sq]
  have scaled : c^2*Real.exp z ≤ 1+2*c+c^2*t := by
    calc
      _ ≤ (1+c)^2*Real.exp z := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      _ = Real.exp (2*Real.log (1+c)+z) := identity.symm
      _ ≤ Real.exp (2*(a.matrix*C).trace.re-relativeEntropy a b) := by
        apply Real.exp_le_exp.mpr
        dsimp only [z,v]; linarith only [mono,mul_comm (Real.log (1+c)) (a.matrix*L).trace.re]
      _ ≤ _ := by nlinarith only [store,mul_le_mul_of_nonneg_left ub hc.le]
  rw [←root_eq_cfc b]
  change Real.exp z-(1+2*c)/c^2 ≤ t
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hc)).mp
  rw [sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos hc).ne']
  nlinarith only [scaled]
end Nonadditivity.SMFiniteShift

end
end

section

/- CapacityGap.CatalogueSharpQueries -/
noncomputable section
namespace Nonadditivity.DeterministicEntropy.Physical
open Affinity Entropy PhysicalSprinkling SprinkledMask QueryAccounting Finset
open scoped Classical Matrix MatrixOrder ComplexOrder

theorem shift_on_queries {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (c₀ : ℝ) (hc₀ : 0<c₀) (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+c₀)*(average C l t raw/count)) - (1+2*c₀)/c₀^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) := by
  intro mask D raw count born
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let q (a : QueryLaw.Row C) := QueryLaw.weight C l t a / (count/N)
  have norm (f : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ) :
      ∑ a, q a*f a.1 a.2.1 a.2.2.val = average C l t f/count := by
    simp only [q,div_mul_eq_mul_div,←sum_div,QueryLaw.sum]
    field_simp [mq.ne',hN'.ne']
  have mass : ∑ a, q a=1 := by
    have h := norm (fun _ _ _ => 1)
    calc
      _ = count/count := by simpa only [mul_one] using! h
      _ = 1 := div_self (show count≠0 from mq.ne')
  have old (b c i) : ((state P ρ (Function.update (mask b c) i true)).matrix*L b i).trace =
      ((state P ρ (Function.update b i true)).matrix*L b i).trace := by
    have subset (j : Fin N) (hj : Function.update b i true j = true) : Function.update (mask b c) i true j = true := by
      by_cases eq : j=i
      · subst j; simp
      · rw [Function.update_of_ne eq] at hj ⊢
        have member : j ∈ C b := inc b (by simp [sites,hj])
        simp only [mask,joinMask,bits, decide_eq_true member,Bool.true_or]
    have sup := SMFiniteShift.fixed_on_larger P _ _ subset (L b i) (tests b i).2.2
    exact (fixed_expectation P ρ _ _ sup).trans (fixed_expectation P ρ _ _ (tests b i).2.2).symm
  have point (a : QueryLaw.Row C) := by
    let i := a.2.2.val
    let b := a.1
    let c := a.2.1
    have bound := SMFiniteShift.effect_shift_penalty (state P ρ (Function.update (mask b c) i true))
      (state P ρ (mask b c)) (L b i) (MaskAffinity.adjacent_domination P.U _ _ _)
      (tests b i).1 (tests b i).2.1 c₀ hc₀
    rw [old,←born b c i a.2.2.property] at bound
    exact bound
  have main := sharp_query_jensen q (fun a => D a.1 a.2.1 a.2.2.val)
    (fun a => raw a.1 a.2.1 a.2.2.val) (fun a => err a.1 a.2.1 a.2.2.val)
    (a:=2*Real.log (1+c₀)) (q:=(1+2*c₀)/c₀^2)
    (κ:=k/(p:ℝ)) (fun a => div_nonneg (QueryLaw.weight_pos C hl ht a) (div_nonneg mq.le hN'.le)) mass (fun a => by
      convert! point a using 3
      dsimp [D,raw]
      ring)
  rw [norm D,norm raw,norm err] at main
  rw [show -Real.log 2*(average C l t D/count/Real.log 2) = -(average C l t D/count) by field_simp]
  exact main

/-- Specializing the translated-test multiplier to the alphabet size gives the finite trial bound. -/
theorem sharp_shift_on_queries {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    (L : (Fin N → Bool) → Fin N → Mat d) (err : (Fin N → Bool) → (Fin N → Bool) → Fin N → ℝ)
    (tests : ∀ b i, 0≤L b i ∧ L b i≤1 ∧
      (MaskAction.conditionalChannel (Function.update b i true) P.U).map (L b i)=L b i)
    (l t k : ℝ) (hl : l ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hN : 0<N)
    (mq : 0<average C l t (fun _ _ _ => 1)) :
    let mask := fun b c => joinMask (bits (C b)) c
    let D := fun b c i => relativeEntropy (state P ρ (Function.update (mask b c) i true)) (state P ρ (mask b c))
    let raw := fun b _ i => 1-((state P ρ (Function.update b i true)).matrix*L b i).trace.re
    let count := average C l t (fun _ _ _ => 1)
    (∀ b c i, mask b c i=false → (k/(p:ℝ))*(1-err b c i) =
      (L b i*CFC.sqrt (state P ρ (mask b c)).matrix*L b i*CFC.sqrt (state P ρ (mask b c)).matrix).trace.re) →
    Real.exp (-Real.log 2*(average C l t D / count / Real.log 2) -
      2*Real.log (1+(p:ℝ))*(average C l t raw/count)) - (1+2*(p:ℝ))/(p:ℝ)^2 ≤
        (k/(p:ℝ))*(1-average C l t err/count) :=
  shift_on_queries P ρ C inc L err tests l t k hl ht hN (p:ℝ)
    (Nat.cast_pos.mpr (NeZero.pos p)) mq

end Nonadditivity.DeterministicEntropy.Physical

end
end


