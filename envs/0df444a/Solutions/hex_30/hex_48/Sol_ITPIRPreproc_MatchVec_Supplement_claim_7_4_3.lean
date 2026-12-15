-- Prove2me | solution 1 for ITPIRPreproc.MatchVec.Supplement.claim_7_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:04:44.582472+00:00
-- url     : https://prove2.me/submissions/1607c56d-4ee9-4fbe-b8f8-26c18ec5245b

import Mathlib
import Definitions.hex_30.hex_e1.Def_ITPIRPreproc_MatchVec_Supplement_Majority

open scoped ENNReal

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset
noncomputable section

/-- Exact binomial moments of the number of marked coordinates in a uniform
sample of F coordinates without replacement. Count the same nested subsets
in either order. Multiplication avoids division and includes empty layers. -/
theorem subset_binomial_moments {A : Type} [DecidableEq A] (U P : Finset A)
    (inside : P⊆U) (F j : ℕ) (le : j≤F) :
    (∑ S ∈ U.powersetCard F, (S ∩ P).card.choose j)*U.card.choose j =
      U.card.choose F * F.choose j * P.card.choose j := by
  classical
  have inner (S : Finset A) :
      (S ∩ P).card.choose j = ∑ T ∈ P.powersetCard j,if T⊆S then 1 else 0 := by
    rw [← card_powersetCard,Finset.sum_boole]
    congr 1; ext T; simp [subset_inter_iff]; tauto
  have outer (T : Finset A) (ht : T∈P.powersetCard j) :
      (∑ S ∈ U.powersetCard F,if T⊆S then 1 else 0 : ℕ)=(U.card-j).choose (F-j) := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    rw [Finset.sum_boole,card_filter_powersetCard_subset T U F (sub.trans inside) (sz ▸ le),sz]; simp
  simp_rw [inner]
  rw [Finset.sum_comm,Finset.sum_congr rfl outer,Finset.sum_const,card_powersetCard,nsmul_eq_mul]
  rw [Nat.choose_mul le]; simp; ring

/-- Drawing without replacement decreases the chance that j specified draws
are all marked compared with independent draws. -/
theorem hypergeom_ratio (p d j : ℕ) (pd : p≤d) (jd : j≤d) :
    p.choose j * d^j ≤ d.choose j * p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases small : p≤j
    · simp [Nat.choose_eq_zero_of_lt (by omega : p<j+1)]
    · have prev := ih (by omega)
      have step : (p-j)*d ≤ (d-j)*p := by
        have hd : d-j+j=d := Nat.sub_add_cancel (by omega)
        have hp : p-j+j=p := Nat.sub_add_cancel (by omega)
        nlinarith only [congrArg (fun x : ℕ => x*d) hp,congrArg (fun x : ℕ => x*p) hd,Nat.mul_le_mul_left j pd]
      apply Nat.le_of_mul_le_mul_right (c:=j+1) _ (by omega)
      calc
        _ = p.choose j * d^j * ((p-j)*d) := by rw [pow_succ]; linear_combination (d^j*d)*Nat.choose_succ_right_eq p j
        _ ≤ d.choose j * p^j * ((d-j)*p) := Nat.mul_le_mul prev step
        _ = _ := by symm; rw [pow_succ]; linear_combination (p^j*p)*Nat.choose_succ_right_eq d j
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real
noncomputable section

variable {A : Type} [DecidableEq A]

/-- The probability generating function of the hypergeometric law at 1+x
is dominated by the binomial generating function, for x nonnegative. -/
theorem subset_pgf (U P : Finset A) (inc : P⊆U) (F : ℕ) (hF : F≤U.card)
    (hd : 0<U.card) (x : ℝ) (hx : 0≤x) :
    ∑ S ∈ U.powersetCard F, (1+x)^(S∩P).card ≤
      U.card.choose F * (1 + (P.card:ℝ)/U.card*x)^F := by
  classical
  let d := U.card
  let p := P.card
  have dpos : (0:ℝ)<d := by exact_mod_cast hd
  let n := d.choose F
  have coeff (j : ℕ) (hj : j≤F) :
      (∑ S ∈ U.powersetCard F, ((S∩P).card.choose j:ℝ)) ≤ n*(F.choose j:ℝ)*((p:ℝ)/d)^j := by
    have jd := hj.trans hF
    have pos : (0:ℝ)<d.choose j := by exact_mod_cast Nat.choose_pos jd
    have eq : (∑ S ∈ U.powersetCard F, ((S∩P).card.choose j:ℝ))*(d.choose j:ℝ) =
        n*(F.choose j:ℝ)*(p.choose j:ℝ) := by exact_mod_cast subset_binomial_moments U P inc F j hj
    have rat : (p.choose j:ℝ)*(d:ℝ)^j ≤ (d.choose j:ℝ)*(p:ℝ)^j := by
      exact_mod_cast hypergeom_ratio p d j (card_le_card inc) jd
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos dpos j)]
    apply (mul_le_mul_iff_of_pos_right pos).mp
    calc
      _ = ((∑ S ∈ U.powersetCard F, ((S∩P).card.choose j:ℝ))*(d.choose j:ℝ))*(d:ℝ)^j := by ring
      _ = n*(F.choose j:ℝ)*((p.choose j:ℝ)*(d:ℝ)^j) := by rw [eq]; ring
      _ ≤ _ := by simpa [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left rat (show 0≤(n:ℝ)*F.choose j by positivity)
  have expand (k : ℕ) (hk : k≤F) : (1+x)^k=∑ j ∈ range (F+1), (k.choose j:ℝ)*x^j := by
    rw [add_comm,add_pow]
    simp only [one_pow,mul_one]
    rw [Finset.sum_subset (s₁:=range (k+1)) (s₂:=range (F+1)) (Finset.range_mono (by omega)) (by
      intro j _ hn; have h : k<j := by simpa using hn
      simp [Nat.choose_eq_zero_of_lt h])]
    apply sum_congr rfl; intro _ _; ring
  calc
    _ = ∑ S ∈ U.powersetCard F, ∑ j ∈ range (F+1), ((S∩P).card.choose j:ℝ)*x^j := by
      apply sum_congr rfl; intro S hS; exact expand _ ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hS).2)
    _ = ∑ j ∈ range (F+1), (∑ S ∈ U.powersetCard F, ((S∩P).card.choose j:ℝ))*x^j := by
      rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ j ∈ range (F+1), (n*(F.choose j:ℝ)*((p:ℝ)/d)^j)*x^j :=
      sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (coeff j (by simpa using hj)) (pow_nonneg hx _))
    _ = _ := by
      rw [add_comm (1:ℝ),add_pow,Finset.mul_sum]
      apply sum_congr rfl; intro j _; simp only [one_pow,mul_one,mul_pow]; dsimp [n,p,d]; ring

end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real
noncomputable section
variable {A : Type} [DecidableEq A]

private theorem sinh_bound {t : ℝ} (ht : 0≤t) : sinh t ≤ t*cosh t := by
  let f (s : ℝ) := s*cosh s-sinh s
  have der (s : ℝ) : HasDerivAt f (s*sinh s) s := by
    convert ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have mono := monotone_of_deriv_nonneg (fun s => (der s).differentiableAt) (fun s => by
    rw [(der s).deriv]; rcases le_total 0 s with h|h
    · exact mul_nonneg h (Real.sinh_nonneg_iff.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos h (Real.sinh_nonpos_iff.mpr h))
  simpa [f] using mono ht

def signedSum (P S : Finset A) : ℝ := 2*(S∩P).card-(S.card:ℝ)

/-- Exponential moment of F signs sampled without replacement from a population
with signed mean at most μ, where μ ≥ 0. -/
theorem signed_mgf (U P : Finset A) (inc : P⊆U) (F : ℕ) (hF : F≤U.card)
    (hd : 0<U.card) (μ t : ℝ) (hμ : 0≤μ) (ht : 0≤t)
    (mean : 2*((P.card:ℝ)/U.card)-1≤μ) :
    ∑ S ∈ U.powersetCard F,exp (t*signedSum P S) ≤
      U.card.choose F * exp ((F:ℝ)*(t^2/2+μ*t)) := by
  classical
  let p := (P.card:ℝ)/U.card
  let x := exp (2*t)-1
  have hx : 0≤x := sub_nonneg.mpr (one_le_exp (by linarith))
  have mass := subset_pgf U P inc F hF hd x hx
  have eq (S : Finset A) (hS : S∈U.powersetCard F) :
      exp (t*signedSum P S) = exp (-t)^F * (1+x)^(S∩P).card := by
    rw [show 1+x=exp (2*t) by dsimp [x]; ring,←exp_nat_mul,←exp_nat_mul,←exp_add]
    unfold signedSum; rw [(mem_powersetCard.mp hS).2]; congr 1; ring
  have id' : exp (-t)*(1+p*x)=cosh t+(2*p-1)*sinh t := by
    dsimp [x]; rw [cosh_eq,sinh_eq]
    have e : exp (-t)*exp (2*t)=exp t := by rw [←exp_add]; congr 1; ring
    linear_combination p*e
  have bd : exp (-t)*(1+p*x) ≤ exp (t^2/2+μ*t) := by
    rw [id',exp_add]
    have a := mul_le_mul_of_nonneg_right mean (Real.sinh_nonneg_iff.mpr ht)
    have b := mul_le_mul_of_nonneg_left (sinh_bound ht) hμ
    calc
      _ ≤ cosh t*(1+μ*t) := by dsimp [p]; linarith only [a,b]
      _ ≤ _ := mul_le_mul (cosh_le_exp_half_sq _) (by linarith [add_one_le_exp (μ*t)]) (by positivity) (by positivity)
  rw [sum_congr rfl eq,←mul_sum]
  calc
    _ ≤ exp (-t)^F * (U.card.choose F * (1+p*x)^F) := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = (U.card.choose F:ℝ)*(exp (-t)*(1+p*x))^F := by rw [mul_pow]; ring
    _ ≤ (U.card.choose F:ℝ)*(exp (t^2/2+μ*t))^F := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ _ bd
      dsimp [p]; positivity
    _ = _ := by rw [exp_nat_mul]

private theorem one_tail (U P : Finset A) (inc : P⊆U) (F : ℕ) (hF : F≤U.card)
    (hd : 0<U.card) (μ t z : ℝ) (hμ : 0≤μ) (ht : 0≤t)
    (mean : 2*((P.card:ℝ)/U.card)-1≤μ) :
    (((U.powersetCard F).filter fun S => z<signedSum P S).card:ℝ) ≤
      U.card.choose F * exp ((F:ℝ)*(t^2/2+μ*t)-t*z) := by
  classical
  have pt (S : Finset A) : (if z<signedSum P S then (1:ℝ) else 0) ≤ exp (t*signedSum P S)*exp (-(t*z)) := by
    rw [←exp_add]; split_ifs with hz
    · apply one_le_exp; nlinarith [mul_nonneg ht (sub_nonneg.mpr hz.le)]
    · exact (exp_pos _).le
  have all := sum_le_sum (s:=U.powersetCard F) (fun S _ => pt S)
  rw [sum_boole,←sum_mul] at all
  apply all.trans
  rw [sub_eq_add_neg,exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (signed_mgf U P inc F hF hd μ t hμ ht mean) (exp_pos _).le

/-- Two-sided tail for sampling a fixed-size subset from a nearly balanced sign population. -/
theorem signed_tail (U P : Finset A) (inc : P⊆U) (F : ℕ) (hF : F≤U.card)
    (hd : 0<U.card) (μ t z : ℝ) (hμ : 0≤μ) (ht : 0≤t)
    (mean : |2*((P.card:ℝ)/U.card)-1|≤μ) :
    (((U.powersetCard F).filter fun S => z < |signedSum P S|).card:ℝ) ≤
      U.card.choose F * (2*exp ((F:ℝ)*(t^2/2+μ*t)-t*z)) := by
  classical
  let N := U \ P
  have sz : (N.card:ℝ)=(U.card:ℝ)-P.card := by
    dsimp [N]; rw [card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc)]
  have opp : 2*((N.card:ℝ)/U.card)-1 = -(2*((P.card:ℝ)/U.card)-1) := by
    rw [sz]; field_simp [show (U.card:ℝ)≠0 by exact_mod_cast hd.ne']; ring
  have rev (S : Finset A) (hS : S∈U.powersetCard F) : signedSum N S = -signedSum P S := by
    have inside := (mem_powersetCard.mp hS).1
    have eq : S∩N=S\P := by ext; simp [N]; grind
    have count := card_sdiff_add_card_inter S P
    unfold signedSum; rw [eq]; exact_mod_cast (show 2*((S\P).card:ℤ)-S.card = -(2*((S∩P).card:ℤ)-S.card) by omega)
  have sub : ((U.powersetCard F).filter fun S => z < |signedSum P S|) ⊆
      ((U.powersetCard F).filter fun S => z<signedSum P S) ∪ ((U.powersetCard F).filter fun S => z<signedSum N S) := by
    intro S h; obtain ⟨hS,hz⟩ := mem_filter.mp h; rcases lt_abs.mp hz with pos|neg
    · exact mem_union_left _ (mem_filter.mpr ⟨hS,pos⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,by rw [rev S hS]; linarith⟩)
  have count := (card_le_card sub).trans (card_union_le ..)
  have a := one_tail U P inc F hF hd μ t z hμ ht (abs_le.mp mean).2
  have b := one_tail U N sdiff_subset F hF hd μ t z hμ ht (by rw [opp]; linarith [(abs_le.mp mean).1])
  have c : (((U.powersetCard F).filter fun S => z < |signedSum P S|).card:ℝ) ≤
      (((U.powersetCard F).filter fun S => z<signedSum P S).card:ℝ) +
      (((U.powersetCard F).filter fun S => z<signedSum N S).card:ℝ) := by exact_mod_cast count
  linarith only [c,a,b]
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section

open scoped ENNReal

section

namespace ITPIRPreproc.MatchVec.Supplement
open scoped ENNReal
noncomputable section
namespace Decoder

private theorem lookup_payload {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (D : A → Bool) (p : A) (L : List A) :
    List.lookup p (L.zip (L.map D)) = if p∈L then some (D p) else none := by
  induction L with
  | nil => simp [List.lookup]
  | cons a xs ih =>
    by_cases h : a=p
    · subst a; simp
    · simp [List.lookup_cons,h,Ne.symm h,show (p == a)=false from beq_eq_false_iff_ne.mpr (Ne.symm h),ih]

private theorem check_answers {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A] (D : A → Bool) (L others : List A)
    (ok : (others.map (fun p => List.lookup p (L.zip (L.map D)))).all Option.isSome) :
    (others.map (fun p => List.lookup p (L.zip (L.map D)))).map (fun o => o.getD false) = others.map D := by
  rw [List.map_map]; apply List.map_congr_left; intro p hp
  have h := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  by_cases mem : p∈L <;> simp [Function.comp_def,lookup_payload,mem] at *

private theorem cancel (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by decide +revert

private theorem xor_except {A : Type} [DecidableEq A] (D : A → Bool) (p : A) (L : List A) (nd : L.Nodup) :
    (xorList (L.map D) ^^ xorList ((L.filter (fun a => decide (a≠p))).map D)) =
      (if p∈L then D p else false) := by
  induction L with
  | nil => simp [xorList]
  | cons a xs ih =>
    obtain ⟨hn,hn'⟩ := List.nodup_cons.mp nd
    by_cases eq : a=p
    · subst a
      have all : xs.filter (fun a => decide (a≠p))=xs :=
        List.filter_eq_self.mpr (fun x hx => by simp; exact fun e => hn (e ▸ hx))
      rw [List.filter_cons_of_neg (by simp),all]; simp [xorList,Bool.xor_assoc]
    · simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,if_pos eq]
      change ((D a ^^ xorList (xs.map D)) ^^ (D a ^^ xorList _)) = _
      rw [cancel,ih hn']; simp [Ne.symm eq]

/-- Pointwise: conditional on compatibility, every non-erasure from the
published decoder equals the requested database bit, even for an arbitrary query. -/
theorem pointwise {h H : ℕ} (σ : Seed h H) (D : MDB h) (i : MPos h) (R : Key h H)
    (compat : majSel σ R i) (p : Key h H × Bool) :
    majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none := by
  classical
  let pos (a : Fin (2^h)) : MPos h := (a,selCol σ R a)
  let payload (x : MPos h) := D x.1 x.2
  let rows := List.finRange (2^h)
  let L := enumReported σ p.1
  let O := rows.filterMap (fun a => if pos a=i then none else some (pos a))
  have hi : pos i.1=i := Prod.ext rfl compat
  have inj : Function.Injective pos := fun _ _ eq => congrArg Prod.fst eq
  have eqpos (a) : pos a=i ↔ a=i.1 := by rw [← hi]; exact inj.eq_iff
  have rest : O=(rows.filter (fun a => decide (a≠i.1))).map pos := by
    change rows.filterMap _ = _
    simp_rw [eqpos]
    generalize rows = l
    induction l with
    | nil => rfl
    | cons a xs ih => by_cases ha : a=i.1 <;> simp [eqpos,ha,ih]
  have cancelAll : (majHint σ D R ^^ xorList (O.map payload))=D i.1 i.2 := by
    rw [rest,List.map_map]
    change (xorList (rows.map (payload ∘ pos)) ^^ xorList _)=_
    rw [xor_except _ _ _ (List.nodup_finRange _),if_pos (by simp [rows])]
    exact congrArg payload hi
  obtain ⟨Q,u⟩ := p
  cases u with
  | false => exact Or.inr rfl
  | true =>
    by_cases short : 8 * 2 ^ h < L.length
    · right; simp only [majOutcome,majAnswer,show 8 * 2 ^ h < (enumReported σ Q).length from short,if_true]; rfl
    · simp only [majOutcome,majAnswer,show ¬8 * 2 ^ h < (enumReported σ Q).length from short,if_false,Prod.fst,Prod.snd]
      change (if (O.map (fun q => List.lookup q (L.zip (L.map payload)))).all Option.isSome then
        some (majHint σ D R ^^ xorList ((O.map (fun q => List.lookup q (L.zip (L.map payload)))).map
          (fun o => o.getD false))) else none) = some _ ∨ _
      split
      next ok => left; rw [check_answers payload L O ok,cancelAll]
      next no => right; change (if _ then _ else _) = none; rw [if_neg no]

theorem compatible_exists {h H : ℕ} (σ : Seed h H) (i : MPos h) : (majCompat σ i).Nonempty := by
  classical
  let R : Key h H := fun t j => i.2 t * rowVec σ i.1 j
  refine ⟨R,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  unfold majSel selCol
  funext t
  have prod (j : Fin (dim H)) : ((R t j : ℤˣ) : ℤ) * (rowVec σ i.1 j : ℤ) = (i.2 t : ℤ) := by
    dsimp [R]; have v := Int.units_eq_one_or (rowVec σ i.1 j)
    rcases v with h|h <;> simp [h]
  have inner : ip (R t) (rowVec σ i.1) = (dim H : ℤ) * (i.2 t : ℤ) := by
    simp [ip,prod]
  have dpos : 0<(dim H : ℤ) := by unfold dim; positivity
  rw [inner]
  rcases Int.units_eq_one_or (i.2 t) with hb|hb <;> simp [hb,dpos,dim] <;> nlinarith [show 0≤(H:ℤ)^14 by positivity]

end Decoder

theorem majority_decoder_sound {h H : ℕ} (σ : Seed h H) (D : MDB h) (i : MPos h) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}) = 1 := by
  classical
  have certain (R : Key h H) (hr : R∈majCompat σ i) : (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}=1 := by
    have allSet : {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}=Set.univ := Set.eq_univ_of_forall (Decoder.pointwise σ D i R (Finset.mem_filter.mp hr).2)
    rw [allSet,PMF.toOuterMeasure_apply,Set.indicator_univ]; exact PMF.tsum_coe _
  unfold avgOver
  rw [Finset.sum_congr rfl certain]
  have ne := (Decoder.compatible_exists σ i).card_pos.ne'
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact ENNReal.inv_mul_cancel (by exact_mod_cast ne) (by simp)

end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset
open scoped ENNReal
noncomputable section
namespace LabelCollision

variable {h H : ℕ}
private abbrev Lab := Fin (2^labelBits H)
private def replace (c : Coins h H) (t : Fin h) (k : Fin (dim H)) (z : Lab (H:=H)) : Coins h H :=
  (c.1,Function.update c.2.1 t (Function.update (c.2.1 t) k z),c.2.2)

private theorem restore (c : Coins h H) (t : Fin h) (k : Fin (dim H)) (z : Lab (H:=H)) :
    replace (replace c t k z) t k (c.2.1 t k) = c := by
  rcases c with ⟨a,L,b⟩
  simp [replace,Function.update_self,Function.update_idem,Function.update_eq_self]

private def tieEquiv (t : Fin h) (i j : Fin (dim H)) (ne : i≠j) :
    Coins h H ≃ {c : Coins h H // c.2.1 t i=c.2.1 t j} × Lab (H:=H) where
  toFun c := (⟨replace c t i (c.2.1 t j),by simp [replace,ne.symm]⟩,c.2.1 t i)
  invFun p := replace p.1.val t i p.2
  left_inv c := restore .. 
  right_inv := by
    rintro ⟨⟨c,hc⟩,z⟩
    apply Prod.ext
    · apply Subtype.ext
      change replace (replace c t i z) t i ((replace c t i z).2.1 t j)=c
      have eq : (replace c t i z).2.1 t j=c.2.1 t i := by simpa [replace,ne.symm] using hc.symm
      rw [eq]; exact restore ..
    · simp [replace]

private theorem tie_count (t : Fin h) (i j : Fin (dim H)) (ne : i≠j) :
    (univ.filter fun c : Coins h H => c.2.1 t i=c.2.1 t j).card * 2^labelBits H = Fintype.card (Coins h H) := by
  simpa [Fintype.card_prod,Fintype.card_subtype] using (Fintype.card_congr (tieEquiv t i j ne)).symm

theorem count_bound (h H : ℕ) :
    (univ.filter (Collision (h:=h) (H:=H))).card * 2^labelBits H ≤
      h*(dim H)^2*Fintype.card (Coins h H) := by
  classical
  let T := Fin h × Fin (dim H) × Fin (dim H)
  let F (t : T) := univ.filter fun c : Coins h H => t.2.1≠t.2.2 ∧ c.2.1 t.1 t.2.1=c.2.1 t.1 t.2.2
  have sub : univ.filter (Collision (h:=h) (H:=H)) ⊆ univ.biUnion F := by
    intro c hc; obtain ⟨t,i,j,ne,eq⟩ := (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨(t,i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,ne,eq⟩⟩
  have single (t : T) : (F t).card*2^labelBits H ≤ Fintype.card (Coins h H) := by
    rcases t with ⟨t,i,j⟩; by_cases ne : i=j
    · simp [F,ne]
    · simpa [F,ne] using (tie_count (H:=H) t i j ne).le
  calc
    _ ≤ (∑ t : T,(F t).card)*2^labelBits H :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_biUnion_le ..))
    _ = ∑ t : T,(F t).card*2^labelBits H := Finset.sum_mul ..
    _ ≤ ∑ _t : T,Fintype.card (Coins h H) := sum_le_sum fun t _ => single t
    _ = _ := by simp [T,pow_two]

theorem fail_law (σ : Seed h H) (i : MPos h) (R : Key h H) :
    (majQuery σ i R).toOuterMeasure {p | p.2=false} =
      ((univ.filter (Collision (h:=h) (H:=H))).card:ℝ≥0∞)/Fintype.card (Coins h H) := by
  classical
  rw [majQuery,PMF.toOuterMeasure_map_apply]
  have eq : queryMap σ i R ⁻¹' {p | p.2=false} = {c | Collision c} := by
    ext c; by_cases hc : Collision c <;> simp [queryMap,hc]
  rw [eq,PMF.toOuterMeasure_uniformOfFintype_apply]
  congr 2; exact Fintype.card_subtype _

/-- Claim 7.4.2(3), independent of the target, key and seed. -/
theorem fail_probability (h H : ℕ) (hH : h+64≤H) (σ : Seed h H) :
    ∃ p : ℝ≥0∞, p≤1/16 ∧ ∀ (i : MPos h) (R : Key h H), (majQuery σ i R).toOuterMeasure {p | p.2=false}=p := by
  classical
  refine ⟨_,?_,fun i R => fail_law σ i R⟩
  have Hpos : 1≤H := by omega
  have base : 16*h ≤ 2^(H^2) := by
    have hle : h+4 ≤ H^2 := by nlinarith [Nat.zero_le ((H-1)^2)]
    calc
      _ ≤ 16*2^h := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_two_pow_self))
      _ = 2^(h+4) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hle
  have dpos : 1≤dim H := by unfold dim; omega
  have params : 16*(h*(dim H)^2) ≤ 2^labelBits H := by
    unfold labelBits; rw [pow_add]
    calc
      _ = (16*h)*(dim H)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul base ((Nat.pow_le_pow_right dpos (show 2≤4 by decide)).trans (Nat.le_pow_clog (by decide : 1<2) _))
  have total := count_bound h H
  let a := (univ.filter (Collision (h:=h) (H:=H))).card
  let c := Fintype.card (Coins h H)
  have canc : 16*a ≤ c := by
    refine Nat.le_of_mul_le_mul_right (c:=2^labelBits H) ?_ (by positivity)
    calc
      _ = 16*(a*2^labelBits H) := by ring
      _ ≤ 16*(h*(dim H)^2*c) := Nat.mul_le_mul_left _ total
      _ ≤ _ := by simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right c params
  change (a:ℝ≥0∞)/(c:ℝ≥0∞) ≤ 1/16
  have nz : (c:ℝ≥0∞) ≠ 0 := by dsimp [c]; simp [Fintype.card_ne_zero]
  rw [ENNReal.div_le_iff nz (by simp)]
  rw [show (1/(16:ℝ≥0∞))*(c:ℝ≥0∞)=(c:ℝ≥0∞)/16 by rw [one_div,div_eq_mul_inv,mul_comm], ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  simpa [mul_comm] using (show ((16:ℝ≥0∞)*a) ≤ c by exact_mod_cast canc)

end LabelCollision
end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset
open scoped ENNReal
noncomputable section
namespace MajorityPrivacy

variable {h H : ℕ}
private abbrev Bad := {c : Coins h H // Collision c}
private abbrev Fixed (q : Key h H) := {c : Coins h H // Collision c ∧ c.2.2=q}

private def fresh (q : Key h H) : Bad (h:=h) (H:=H) ≃ Fixed q × Key h H where
  toFun c := (⟨(c.val.1,c.val.2.1,q),c.property,rfl⟩,c.val.2.2)
  invFun p := ⟨(p.1.val.1,p.1.val.2.1,p.2),p.1.property.1⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨c,l,k⟩,hc,hk⟩,q'⟩; cases hk; rfl

theorem uniform_on_failure (σ : Seed h H) (i : MPos h) (R q : Key h H) :
    (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=false} =
      (majQuery σ i R).toOuterMeasure {p | p.2=false} * (Fintype.card (Key h H):ℝ≥0∞)⁻¹ := by
  classical
  simp only [majQuery,PMF.toOuterMeasure_map_apply]
  have left : queryMap σ i R ⁻¹' {p | p.1=q ∧ p.2=false} = {c | Collision c ∧ c.2.2=q} := by
    ext c; by_cases hc : Collision c <;> simp [queryMap,hc]
  have right : queryMap σ i R ⁻¹' {p | p.2=false} = {c | Collision c} := by
    ext c; by_cases hc : Collision c <;> simp [queryMap,hc]
  rw [left,right,PMF.toOuterMeasure_uniformOfFintype_apply,PMF.toOuterMeasure_uniformOfFintype_apply]
  let K := (Fintype.card (Key h H):ℝ≥0∞)
  let C := (Fintype.card (Coins h H):ℝ≥0∞)
  have law : (Fintype.card (Bad (h:=h) (H:=H)):ℝ≥0∞) = (Fintype.card (Fixed q):ℝ≥0∞)*K := by
    dsimp [K]; exact_mod_cast (Fintype.card_congr (fresh q)).trans (Fintype.card_prod _ _)
  change (Fintype.card (Fixed q):ℝ≥0∞)/C = (Fintype.card (Bad (h:=h) (H:=H)):ℝ≥0∞)/C*K⁻¹
  rw [law,div_eq_mul_inv,div_eq_mul_inv]
  have finite : K≠⊤ := by simp [K]
  have ne : K≠0 := by dsimp [K]; simp [Fintype.card_ne_zero]
  rw [mul_right_comm _ K,mul_assoc,ENNReal.mul_inv_cancel ne finite,mul_one]

private theorem split_event {A : Type} [Fintype A] (p : PMF (A×Bool)) (f : A → Prop) :
    p.toOuterMeasure {o | f o.1} = p.toOuterMeasure {o | f o.1 ∧ o.2=true} +
      p.toOuterMeasure {o | f o.1 ∧ o.2=false} := by
  classical
  simp only [PMF.toOuterMeasure_apply_fintype,← Finset.sum_add_distrib]
  apply sum_congr rfl; rintro ⟨a,b⟩ _; cases b <;> by_cases h : f a <;> simp [Set.indicator,h]

/-- Both probability statements of Claim 7.4.2 follow from conditional uniformity
on success, since the failure branch draws a separate uniform key. -/
theorem marginal_of_ok (σ : Seed h H) (i : MPos h) (q : Key h H)
    (ok : avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
        avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
          (Fintype.card (Key h H):ℝ≥0∞)⁻¹) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q}) =
      (Fintype.card (Key h H):ℝ≥0∞)⁻¹ := by
  classical
  let S := majCompat σ i
  let K := (Fintype.card (Key h H):ℝ≥0∞)⁻¹
  let p := majQuery σ i
  have ne : (S.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Decoder.compatible_exists σ i).card_pos.ne'
  have norm (R : Key h H) : (p R).toOuterMeasure {o | o.2=true}+(p R).toOuterMeasure {o | o.2=false}=1 := by
    have h := (split_event (p R) (fun _ => True)).symm
    simp only [true_and] at h
    exact h.trans (((p R).toOuterMeasure_apply_eq_one_iff _).mpr (by intro x _; trivial))
  unfold avgOver at ok ⊢
  have split (R : Key h H) : (majQuery σ i R).toOuterMeasure {o | o.1=q} =
      (majQuery σ i R).toOuterMeasure {o | o.1=q ∧ o.2=true} +
        (majQuery σ i R).toOuterMeasure {o | o.2=false} * (Fintype.card (Key h H):ℝ≥0∞)⁻¹ :=
    (split_event (majQuery σ i R) (fun a => a=q)).trans (congrArg (_ + ·) (uniform_on_failure σ i R q))
  simp_rw [split]
  rw [sum_add_distrib,mul_add,ok,← sum_mul,← mul_assoc,← add_mul,← mul_add,← sum_add_distrib]
  change (S.card:ℝ≥0∞)⁻¹ * (∑ R ∈ S, ((p R).toOuterMeasure {o | o.2=true}+(p R).toOuterMeasure {o | o.2=false})) * K = K
  simp_rw [norm]; simp only [sum_const,nsmul_eq_mul,mul_one,ENNReal.inv_mul_cancel ne (by simp),one_mul]

end MajorityPrivacy

theorem claim_7_4_2_of_uniform_on_ok (h H : ℕ) (hh : 3≤h) (hH : h+64≤H) (σ : Seed h H)
    (uniform : ∀ (i : MPos h) (q : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
        (Fintype.card (Key h H):ℝ≥0∞)⁻¹) :
    (∀ (i : MPos h) (q : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q}) =
      (Fintype.card (Key h H):ℝ≥0∞)⁻¹) ∧
    (∀ (i : MPos h) (q : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
        (Fintype.card (Key h H):ℝ≥0∞)⁻¹) ∧
    (∃ pfail : ℝ≥0∞,pfail≤1/16 ∧ ∀ (i : MPos h) (R : Key h H), R∈majCompat σ i →
       (majQuery σ i R).toOuterMeasure {p | p.2=false}=pfail) := by
  obtain ⟨p,b,law⟩ := LabelCollision.fail_probability h H hH σ
  exact ⟨fun i q => MajorityPrivacy.marginal_of_ok σ i q (uniform i q),uniform, p,b,fun i R _ => law i R⟩

end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset
noncomputable section
namespace MajorityFlip

/-- With distinct labels, selecting by the number of strictly smaller labels
selects exactly the requested number of members, capped at the set size. -/
theorem rank_count {A B : Type} [DecidableEq A] [LinearOrder B] (S : Finset A)
    (label : A → B) (inj : Function.Injective label) (F : ℕ) :
    (S.filter fun i => (S.filter fun j => label j<label i).card < F).card = min S.card F := by
  classical
  let R (i : A) := S.filter fun j => label j<label i
  have before (i : S) : (R i).card < S.card := by
    apply card_lt_card; apply (ssubset_iff_of_subset (filter_subset ..)).mpr
    exact ⟨i,i.property,by simp [R]⟩
  let rank (i : S) : Fin S.card := ⟨(R i).card,before i⟩
  have strict (i j : S) (lt : label i<label j) : rank i<rank j := by
    change (R i).card < (R j).card
    apply card_lt_card
    have sub : R i ⊆ R j := by
      intro a ha; obtain ⟨hin,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hin,hl.trans lt⟩
    exact (ssubset_iff_of_subset sub).mpr ⟨i,mem_filter.mpr ⟨i.property,lt⟩,by simp [R]⟩
  have bij : Function.Bijective rank := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr; refine ⟨?_,by simp⟩
    intro i j eq; rcases lt_trichotomy (label i) (label j) with lt|eq'|gt
    · exact False.elim ((strict i j lt).ne eq)
    · exact Subtype.ext (inj eq')
    · exact False.elim ((strict j i gt).ne eq.symm)
  rw [← Fin.card_filter_val_lt]
  apply card_bij (fun i hi => rank ⟨i,(mem_filter.mp hi).1⟩)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i hi j hj eq; exact congrArg Subtype.val (bij.1 eq)
  · intro j hj; obtain ⟨i,hi⟩ := bij.2 j
    refine ⟨i,mem_filter.mpr ⟨i.property,?_⟩,hi⟩
    exact (show (rank i).val < F from hi ▸ (mem_filter.mp hj).2)

private theorem contribution (x b v : ℤˣ) :
    (b:ℤ)*(x:ℤ)*(v:ℤ)=2*(if x=b*v then (1:ℤ) else 0)-1 := by
  rcases Int.units_eq_one_or x with hx|hx <;> rcases Int.units_eq_one_or b with hb|hb <;>
    rcases Int.units_eq_one_or v with hv|hv <;> simp [hx,hb,hv]

/-- Under distinct labels and a nonnegative oriented target margin, flipping
the designated coordinates negates the target margin exactly. -/
theorem flip_margin {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Fin (dim H) → Fin (2^labelBits H)) (t : Fin h)
    (inj : Function.Injective (L t)) (compatible : 0 ≤ (i.2 t:ℤ)*ip (R t) (rowVec σ i.1)) :
    (i.2 t:ℤ)*ip (flipBlock σ i R L t) (rowVec σ i.1) = -((i.2 t:ℤ)*ip (R t) (rowVec σ i.1)) := by
  classical
  let b := i.2 t
  let v := rowVec σ i.1
  let S := univ.filter fun k => R t k = b*v k
  let margin := (b:ℤ)*ip (R t) v
  let F := margin.toNat
  let T := S.filter fun k => (S.filter fun j => L t j < L t k).card < F
  have ident : margin = 2*(S.card:ℤ)-dim H := by
    dsimp [margin,ip]; rw [mul_sum]
    simp_rw [← mul_assoc,contribution]
    rw [sum_sub_distrib, ← mul_sum]
    simp [S,Finset.sum_boole]
  have bound := S.card_le_univ
  have pos : 0 ≤ margin := compatible
  have cast : (F:ℤ)=margin := Int.toNat_of_nonneg pos
  have sz : T.card=F := by
    rw [show T.card=min S.card F from rank_count S (L t) inj F,min_eq_right]
    simp only [Fintype.card_fin] at bound; omega
  have choose (j : Fin (dim H)) : flipBlock σ i R L t j = if j∈T then -(R t j) else R t j := by
    simp [flipBlock,T,F,S,b,v,margin,filter_filter]
  have delta (j : Fin (dim H)) :
      (b:ℤ)*((flipBlock σ i R L t j):ℤ)*(v j:ℤ) =
      (b:ℤ)*(R t j:ℤ)*(v j:ℤ)-2*(if j∈T then (1:ℤ) else 0) := by
    rw [choose]; by_cases jt : j∈T
    · have same := (mem_filter.mp (mem_filter.mp jt).1).2
      change R t j=b*v j at same
      have one : (b:ℤ)*(R t j:ℤ)*(v j:ℤ)=1 := by rw [contribution,if_pos same]; norm_num
      simp [jt]; linarith
    · simp [jt]
  change (b:ℤ)*ip (flipBlock σ i R L t) v = -margin
  unfold ip; rw [mul_sum]; simp_rw [← mul_assoc,delta]; rw [sum_sub_distrib,← mul_sum]
  have old : ∑ j,(b:ℤ)*(R t j:ℤ)*(v j:ℤ)=margin := by simp [margin,ip,mul_sum,mul_assoc]
  rw [old]; simp [Finset.sum_boole,sz]; omega

end MajorityFlip
end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement.Sampler
open scoped ENNReal
noncomputable section

theorem no_tie {H : ℕ} (r v : Fin (dim H) → ℤˣ) : ip r v ≠ 0 := by
  let n (j) : ℤ := if r j*v j= -1 then 1 else 0
  have atom (j) : (r j : ℤ)*(v j : ℤ)=1-2*n j := by
    rcases Int.units_eq_one_or (r j) with hr|hr <;>
      rcases Int.units_eq_one_or (v j) with hv|hv <;> simp [n,hr,hv]
  have eq : ip r v=(dim H:ℤ)-2*∑ j,n j := by
    simp [ip,atom,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [eq]; unfold dim; push_cast; omega

end
end ITPIRPreproc.MatchVec.Supplement.Sampler

end

section

section

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]

/-- Positive support after the F smallest positive labels have been flipped. -/
def retained (S : Finset A) (label : A ↪ B) (F : ℕ) :=
  S.filter fun i => F ≤ (S.filter fun j => label j < label i).card

theorem retained_size (S : Finset A) (label : A ↪ B) (F : ℕ) :
    (retained S label F).card = S.card-F := by
  have p := rank_count S label label.injective F
  have q := card_filter_add_card_filter_not (s:=S) (fun i => (S.filter fun j => label j < label i).card < F)
  simp only [not_lt] at q
  unfold retained; omega

private def transport (e : Equiv.Perm A) (S : Finset A) := S.map e.toEmbedding

private theorem mem_transport (e : Equiv.Perm A) (S : Finset A) (i : A) :
    e i ∈ transport e S ↔ i∈S := by simp [transport]

private theorem retained_transport (e : Equiv.Perm A) (S : Finset A) (l : A ↪ B) (F : ℕ) :
    retained (transport e S) (e.symm.toEmbedding.trans l) F = transport e (retained S l F) := by
  ext j; obtain ⟨i,rfl⟩ := e.surjective j
  rw [mem_transport]
  have ranks : ((transport e S).filter fun j => l (e.symm j) < l (e.symm (e i))) =
      transport e (S.filter fun j => l j < l i) := by
    ext a; obtain ⟨k,rfl⟩ := e.surjective a
    simp only [mem_filter,mem_transport,e.symm_apply_apply]
  simp only [retained,mem_filter,mem_transport,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,ranks]
  simp [transport]

private theorem move_support (S T : Finset A) (h : S.card=T.card) :
    ∃ e : Equiv.Perm A,transport e S=T := by
  classical
  let f : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  let g : {i : A // i∉S} ≃ {i : A // i∉T} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl,Fintype.card_coe,h])
  let e := Equiv.subtypeCongr f g
  refine ⟨e,?_⟩
  ext j; obtain ⟨i,rfl⟩ := e.surjective j
  rw [mem_transport]
  by_cases hi : i∈S
  · have act : e i=(f ⟨i,hi⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hi]
    rw [act]; exact iff_of_true hi (f ⟨i,hi⟩).property
  · have act : e i=(g ⟨i,hi⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hi]
    rw [act]; exact iff_of_false hi (g ⟨i,hi⟩).property

abbrev Layer (A : Type) [Fintype A] (k : ℕ) := {S : Finset A // S.card=k}

private def relabel (e : Equiv.Perm A) (k : ℕ) :
    (Layer A k × (A ↪ B)) ≃ (Layer A k × (A ↪ B)) where
  toFun x := (⟨transport e x.1.val,by simpa [transport] using x.1.property⟩,e.symm.toEmbedding.trans x.2)
  invFun x := (⟨transport e.symm x.1.val,by simpa [transport] using x.1.property⟩,e.toEmbedding.trans x.2)
  left_inv := by rintro ⟨⟨s,hs⟩,l⟩; apply Prod.ext <;> simp [transport,Finset.map_map] <;> ext <;> simp
  right_inv := by rintro ⟨⟨s,hs⟩,l⟩; apply Prod.ext <;> simp [transport,Finset.map_map] <;> ext <;> simp

/-- Equal-sized target supports have exactly equal numbers of input-support/label pairs. -/
theorem equal_fibers (k F : ℕ) (S T : Finset A) (eq : S.card=T.card) :
    (univ.filter fun p : Layer A k × (A ↪ B) => retained p.1.val p.2 F=S).card =
    (univ.filter fun p : Layer A k × (A ↪ B) => retained p.1.val p.2 F=T).card := by
  classical
  obtain ⟨e,rfl⟩ := move_support S T eq
  let a := relabel (B:=B) e k
  have law (x : Layer A k × (A ↪ B)) : retained (a x).1.val (a x).2 F=transport e (retained x.1.val x.2 F) :=
    retained_transport .. 
  apply card_bij (fun x _ => a x)
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(law x).trans (congrArg _ (mem_filter.mp hx).2)⟩
  · intro x _ y _ xy; exact a.injective xy
  · intro y hy; obtain ⟨x,rfl⟩ := a.surjective y
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have h := (law x).symm.trans (mem_filter.mp hy).2
    ext i; simpa only [← mem_transport e _ i,h]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]

/-- Each prescribed reflected support has exactly one label space's worth of
preimages when inputs range over the positive-majority weight layer. -/
theorem reflected_fiber (k : ℕ) (upper : k ≤ Fintype.card A) (majority : Fintype.card A ≤ 2*k)
    (T : Finset A) (size : T.card=Fintype.card A-k) :
    (univ.filter fun x : Layer A k × (A ↪ B) => retained x.1.val x.2 (2*k-Fintype.card A)=T).card =
      Fintype.card (A ↪ B) := by
  classical
  let d := Fintype.card A
  let F := 2*k-d
  let out (p : Layer A k × (A ↪ B)) : Layer A (d-k) :=
    ⟨retained p.1.val p.2 F,by rw [retained_size,p.1.property]; dsimp [F,d]; omega⟩
  let N := (univ.filter fun x : Layer A k × (A ↪ B) => retained x.1.val x.2 F=T).card
  have one (y : Layer A (d-k)) : Fintype.card {x // out x=y}=N := by
    rw [Fintype.card_subtype]
    have eq (x : Layer A k × (A ↪ B)) : out x=y ↔ retained x.1.val x.2 F=y.val := Subtype.ext_iff
    simp only [eq]
    exact equal_fibers (B:=B) k F y.val T (y.property.trans size.symm)
  have cnt := Fintype.card_congr (Equiv.sigmaFiberEquiv out)
  rw [Fintype.card_sigma,Fintype.card_prod] at cnt
  simp_rw [one] at cnt
  have same : Fintype.card (Layer A (d-k))=Fintype.card (Layer A k) := by
    simp only [Layer,Fintype.card_finset_len]; exact Nat.choose_symm upper
  simp only [sum_const,card_univ,nsmul_eq_mul,same] at cnt
  have pos : 0<Fintype.card (Layer A k) := by
    rw [← same]; exact Fintype.card_pos_iff.mpr ⟨⟨T,size⟩⟩
  exact Nat.eq_of_mul_eq_mul_left pos cnt

/-- The positive support of the actual mission flipBlock is exactly the retained
support, including its dependence on the order of the labels. -/
theorem official_support {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Fin (dim H) → Fin (2^labelBits H)) (t : Fin h)
    (inj : Function.Injective (L t)) :
    (univ.filter fun j => flipBlock σ i R L t j=i.2 t*rowVec σ i.1 j) =
    retained (univ.filter fun j => R t j=i.2 t*rowVec σ i.1 j) ⟨L t,inj⟩
      (((i.2 t:ℤ)*ip (R t) (rowVec σ i.1)).toNat) := by
  classical
  ext j
  have ne (x : ℤˣ) : -x≠x := by rcases Int.units_eq_one_or x with hx|hx <;> simp [hx]
  by_cases hj : R t j=i.2 t*rowVec σ i.1 j
  · simp [flipBlock,retained,Finset.filter_filter,hj,ne]
  · simp [flipBlock,retained,Finset.filter_filter,hj]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section
namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]
abbrev Positive (A : Type) [Fintype A] := {S : Finset A // Fintype.card A < 2*S.card}
abbrev Sample (A B : Type) [Fintype A] := Positive A × (A ↪ B) × Bool

def blockOut (x : Sample A B) : Finset A :=
  if x.2.2 then retained x.1.val x.2.1 (2*x.1.val.card-Fintype.card A) else x.1.val

private theorem reflSize (S : Positive A) (l : A ↪ B) :
    (retained S.val l (2*S.val.card-Fintype.card A)).card = Fintype.card A - S.val.card := by
  rw [retained_size]; have := S.property; have := S.val.card_le_univ; omega

/-- On distinct labels, a fair retain/flip coin makes the block output exactly
uniform over all sign supports. The common preimage count is the number of injective labelings. -/
theorem block_fiber (odd : Odd (Fintype.card A)) (T : Finset A) :
    Fintype.card {x : Sample A B // blockOut x=T} = Fintype.card (A ↪ B) := by
  classical
  by_cases hi : Fintype.card A < 2*T.card
  · let e : {x : Sample A B // blockOut x=T} ≃ (A ↪ B) := {
      toFun := fun x => x.val.2.1
      invFun := fun l => ⟨(⟨T,hi⟩,l,false),rfl⟩
      left_inv := by
        rintro ⟨⟨S,l,b⟩,he⟩
        cases b with
        | false => change S.val=T at he; cases S; cases he; rfl
        | true =>
          change retained S.val l _=T at he
          have hcard := reflSize S l
          rw [he] at hcard
          have := S.property; have := S.val.card_le_univ; omega
      right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  · let k := Fintype.card A-T.card
    have tb := T.card_le_univ
    have kh : Fintype.card A < 2*k := by obtain ⟨q,hq⟩ := odd; dsimp [k]; omega
    let F := 2*k-Fintype.card A
    let V := {p : Layer A k × (A ↪ B) // retained p.1.val p.2 F=T}
    have key (x : Sample A B) (he : blockOut x=T) : x.1.val.card=k ∧ x.2.2=true := by
      rcases x with ⟨S,l,b⟩; cases b with
      | false => change S.val=T at he; exact (hi (he ▸ S.property)).elim
      | true =>
        change retained S.val l _=T at he
        have z := reflSize S l; rw [he] at z
        have := S.val.card_le_univ
        refine ⟨?_,rfl⟩; change S.val.card=k; dsimp [k]; omega
    let e : {x : Sample A B // blockOut x=T} ≃ V := {
      toFun := fun x => ⟨(⟨x.val.1.val,(key _ x.property).1⟩,x.val.2.1),by
        have he := x.property
        simpa only [blockOut,(key _ he).2,if_true,(key _ he).1,F] using he⟩
      invFun := fun y => ⟨(⟨y.val.1.val,by rw [y.val.1.property]; exact kh⟩,y.val.2,true),by
        simpa only [blockOut,if_true,y.val.1.property,F] using y.property⟩
      left_inv := by
        rintro ⟨⟨S,l,b⟩,he⟩; have z := (key _ he).2
        change b=true at z; cases z; rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e]
    change Fintype.card {p : Layer A k × (A ↪ B) // retained p.1.val p.2 F=T}=_
    rw [Fintype.card_subtype]
    exact reflected_fiber k (Nat.sub_le ..) kh.le T (by dsimp [k]; omega)

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

end

section
namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section

variable {h H : ℕ}
abbrev Coord (H : ℕ) := Fin (dim H)
abbrev Label (H : ℕ) := Fin (2^labelBits H)

def supportEquiv (v : Coord H → ℤˣ) (b : ℤˣ) : (Coord H → ℤˣ) ≃ Finset (Coord H) where
  toFun r := univ.filter fun j => r j=b*v j
  invFun S j := if j∈S then b*v j else -(b*v j)
  left_inv r := by
    funext j; simp only [mem_filter,mem_univ,true_and]
    rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;>
      rcases Int.units_eq_one_or (r j) with hr|hr <;> simp [hb,hv,hr]
  right_inv S := by
    ext j; simp only [mem_filter,mem_univ,true_and]
    by_cases hj : j∈S <;> rcases Int.units_eq_one_or b with hb|hb <;>
      rcases Int.units_eq_one_or (v j) with hv|hv <;> simp [hj,hb,hv]

theorem support_margin (v r : Coord H → ℤˣ) (b : ℤˣ) :
    (b:ℤ)*ip r v = 2*((supportEquiv v b r).card:ℤ)-dim H := by
  have term (j : Coord H) : (b:ℤ)*(r j:ℤ)*(v j:ℤ) = 2*(if r j=b*v j then (1:ℤ) else 0)-1 := by
    rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;>
      rcases Int.units_eq_one_or (r j) with hr|hr <;> simp [hb,hv,hr]
  unfold ip; rw [mul_sum]; simp_rw [←mul_assoc,term]; rw [sum_sub_distrib,←mul_sum]
  simp [supportEquiv,Finset.sum_boole,Coord]

theorem tag_positive (v r : Coord H → ℤˣ) (b : ℤˣ) :
    (if 0 < ip r v then (1:ℤˣ) else -1)=b ↔ dim H < 2*(supportEquiv v b r).card := by
  have crit : 0 < (b:ℤ)*ip r v ↔ dim H < 2*(supportEquiv v b r).card := by rw [support_margin]; omega
  rw [← crit]
  have nz := Sampler.no_tie r v
  rcases Int.units_eq_one_or b with hb|hb <;> subst b <;> by_cases hp : 0 < ip r v <;>
    simp [hp] <;> omega

abbrev GoodInputs (σ : Seed h H) (i : MPos h) :=
  {x : {r : Key h H // majSel σ r i} × Coins h H // ¬Collision x.2}

private theorem labels_inj (c : Coins h H) : ¬Collision c ↔ ∀ t,Function.Injective (c.2.1 t) := by
  unfold Collision Function.Injective; grind

def inputEquiv (σ : Seed h H) (i : MPos h) :
    GoodInputs σ i ≃ (Fin h → Sample (Coord H) (Label H)) × Key h H where
  toFun x := (fun t =>
    (⟨supportEquiv (rowVec σ i.1) (i.2 t) (x.val.1.val t),
      by simpa only [Coord,Fintype.card_fin] using (tag_positive (rowVec σ i.1) (x.val.1.val t) (i.2 t)).mp (congrFun x.val.1.property t)⟩,
    ⟨x.val.2.2.1 t,(labels_inj _).mp x.property t⟩,x.val.2.1 t),x.val.2.2.2)
  invFun y := ⟨(⟨fun t => (supportEquiv (rowVec σ i.1) (i.2 t)).symm (y.1 t).1.val,by
    funext t; apply (tag_positive ..).mpr; rw [Equiv.apply_symm_apply]; simpa only [Coord,Fintype.card_fin] using (y.1 t).1.property⟩,
    (fun t => (y.1 t).2.2,fun t => (y.1 t).2.1,y.2)),(labels_inj _).mpr (fun t => (y.1 t).2.1.injective)⟩
  left_inv x := by apply Subtype.ext; apply Prod.ext <;> simp
  right_inv y := by apply Prod.ext; · funext t; apply Prod.ext <;> simp
                    · rfl

theorem blockOut_official (σ : Seed h H) (i : MPos h) (x : GoodInputs σ i) (t : Fin h) :
    blockOut ((inputEquiv σ i x).1 t) =
      supportEquiv (rowVec σ i.1) (i.2 t) ((queryMap σ i x.val.1.val x.val.2).1 t) := by
  let r := x.val.1.val
  let c := x.val.2
  let v := rowVec σ i.1
  let b := i.2 t
  let e := supportEquiv v b
  have nc : ¬Collision c := x.property
  change (if c.1 t then retained (e (r t)) ⟨c.2.1 t,(labels_inj _).mp nc t⟩ _ else e (r t)) =
    e ((queryMap σ i r c).1 t)
  by_cases hc : c.1 t
  · simp only [hc,if_true,queryMap,if_neg nc]
    have law := official_support σ i r c.2.1 t ((labels_inj _).mp nc t)
    rw [support_margin] at law
    have ar (n : ℕ) : (2*(n:ℤ)-(dim H:ℕ)).toNat=2*n-dim H := by omega
    have val : (((inputEquiv σ i) x).1 t).1.val = e (r t) := rfl
    rw [val]
    simp only [ar] at law
    change retained (e (r t)) _ (2*(e (r t)).card-Fintype.card (Coord H))=e (flipBlock σ i r c.2.1 t)
    rw [show Fintype.card (Coord H)=dim H from Fintype.card_fin _]
    exact law.symm
  · simp [queryMap,nc,hc]
end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section
namespace ITPIRPreproc.MatchVec.Supplement.MajorityFlip
open Finset
noncomputable section
variable {h H : ℕ} (σ : Seed h H) (i : MPos h)

def returned (x : GoodInputs σ i) : Key h H := (queryMap σ i x.val.1.val x.val.2).1

theorem key_fiber (q : Key h H) :
    Fintype.card {x : GoodInputs σ i // returned σ i x=q} =
      Fintype.card (Coord H ↪ Label H)^h * Fintype.card (Key h H) := by
  classical
  let T (t : Fin h) := supportEquiv (rowVec σ i.1) (i.2 t) (q t)
  let V (t : Fin h) := {z : Sample (Coord H) (Label H) // blockOut z=T t}
  let e := inputEquiv σ i
  have iff' (x : GoodInputs σ i) : returned σ i x=q ↔ ∀ t,blockOut ((e x).1 t)=T t := by
    constructor
    · intro eq t; rw [blockOut_official]; change supportEquiv _ _ (returned σ i x t)=_; rw [eq]
    · intro all; funext t; apply (supportEquiv (rowVec σ i.1) (i.2 t)).injective
      exact (blockOut_official σ i x t).symm.trans (all t)
  let E : {x : GoodInputs σ i // returned σ i x=q} ≃ (∀ t,V t) × Key h H := {
    toFun := fun x => (fun t => ⟨(e x.val).1 t,(iff' _).mp x.property t⟩,(e x.val).2)
    invFun := fun y => ⟨e.symm (fun t => (y.1 t).val,y.2),(iff' _).mpr (by simp only [Equiv.apply_symm_apply]; exact fun t => (y.1 t).property)⟩
    left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply _
    right_inv := by intro y; apply Prod.ext
                    · funext t; apply Subtype.ext; simp
                    · simp }
  rw [Fintype.card_congr E, Fintype.card_prod,Fintype.card_pi]
  have odd : Odd (Fintype.card (Coord H)) := ⟨H^14,by rw [show Fintype.card (Coord H)=dim H from Fintype.card_fin _]; unfold dim; omega⟩
  have each (t : Fin h) : Fintype.card (V t) = Fintype.card (Coord H ↪ Label H) := block_fiber odd _
  simp_rw [each]; simp

end
end ITPIRPreproc.MatchVec.Supplement.MajorityFlip

end

section
namespace ITPIRPreproc.MatchVec.Supplement
open Finset MajorityFlip
open scoped ENNReal
noncomputable section
variable {h H : ℕ} (σ : Seed h H) (i : MPos h)
private abbrev Input := {r : Key h H // majSel σ r i} × Coins h H
private abbrev event (P : Key h H × Bool → Prop) (x : Input σ i) := P (queryMap σ i x.1.val x.2)

private theorem counting (P : Key h H × Bool → Prop) [DecidablePred P] :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | P p}) =
      (↑(majCompat σ i).card:ℝ≥0∞)⁻¹ * (Fintype.card {x : Input σ i // event σ i P x}:ℝ≥0∞) /
      Fintype.card (Coins h H) := by
  classical
  let S := majCompat σ i
  let N (R : Key h H) := Fintype.card {c : Coins h H // P (queryMap σ i R c)}
  have mass (R : Key h H) : (majQuery σ i R).toOuterMeasure {p | P p} =
      (N R:ℝ≥0∞) / Fintype.card (Coins h H) := by
    rw [majQuery,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_uniformOfFintype_apply]; congr 2
    exact Fintype.card_congr (Equiv.refl _)
  have cnt := Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (r : {r : Key h H // majSel σ r i}) (c : Coins h H) => P (queryMap σ i r.val c)))
  rw [Fintype.card_sigma] at cnt
  have counts : Fintype.card {x : Input σ i // event σ i P x} = ∑ R ∈ S,N R := by
    rw [cnt]
    change (∑ r : {r : Key h H // majSel σ r i},N r.val)=_
    rw [← Finset.sum_attach S N]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun r => (show majSel σ r i ↔ r∈S by simp [S,majCompat]))) _ _ (fun _ => rfl)
  unfold avgOver
  simp_rw [mass]
  rw [counts,Nat.cast_sum]; simp only [div_eq_mul_inv,← Finset.sum_mul,mul_assoc,S]

private theorem uniform_ok (q : Key h H) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1=q ∧ p.2=true}) =
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2=true}) *
        (Fintype.card (Key h H):ℝ≥0∞)⁻¹ := by
  classical
  let ret := returned σ i
  have ok (x : Input σ i) : (queryMap σ i x.1.val x.2).2=true ↔ ¬Collision x.2 := by
    by_cases hz : Collision x.2 <;> simp [queryMap,hz]
  let a : {x : Input σ i // (queryMap σ i x.1.val x.2).2=true} ≃ GoodInputs σ i :=
    Equiv.subtypeEquivRight ok
  let b : {x : Input σ i // (queryMap σ i x.1.val x.2).1=q ∧ (queryMap σ i x.1.val x.2).2=true} ≃
      {x : GoodInputs σ i // ret x=q} := {
    toFun := fun x => ⟨⟨x.val,(ok _).mp x.property.2⟩,x.property.1⟩
    invFun := fun x => ⟨x.val.val,x.property,(ok _).mpr x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let n := Fintype.card (Coord H ↪ Label H)^h * Fintype.card (Key h H)
  have num (z : Key h H) : Fintype.card {x : GoodInputs σ i // ret x=z}=n := key_fiber σ i z
  have total : Fintype.card (GoodInputs σ i) = Fintype.card (Key h H)*n := by
    have each (z : Key h H) : (univ.filter (fun x : GoodInputs σ i => ret x=z)).card=n := by
      simpa only [Fintype.card_subtype] using num z
    have sum := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=ret) (fun x _ => mem_univ (ret x))
    simpa [each] using sum
  rw [counting σ i (fun p => p.1=q ∧ p.2=true),counting σ i (fun p => p.2=true),
      Fintype.card_congr a,Fintype.card_congr b,num,total]
  let K := (Fintype.card (Key h H):ℝ≥0∞)
  have nz : K≠0 := by simp [K]
  have fin : K≠⊤ := by simp [K]
  simp only [div_eq_mul_inv,Nat.cast_mul]
  change _ = _ * (K * _) * _ * K⁻¹
  rw [show ∀ x y z : ℝ≥0∞, x*(K*y)*z*K⁻¹=x*y*z*(K*K⁻¹) by intros; ac_rfl,
      ENNReal.mul_inv_cancel nz fin,mul_one]

theorem claim_7_4_2 (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) (σ : Seed h H) :
    (∀ (i : MPos h) (Q₀ : Key h H),
      avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.1 = Q₀}) =
        (Fintype.card (Key h H) : ℝ≥0∞)⁻¹) ∧
    (∀ (i : MPos h) (Q₀ : Key h H),
      avgOver (majCompat σ i)
          (fun R => (majQuery σ i R).toOuterMeasure {p | p.1 = Q₀ ∧ p.2 = true}) =
        avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | p.2 = true}) *
          (Fintype.card (Key h H) : ℝ≥0∞)⁻¹) ∧
    (∃ pfail : ℝ≥0∞, pfail ≤ 1 / 16 ∧
      ∀ (i : MPos h) (R : Key h H), R ∈ majCompat σ i →
        (majQuery σ i R).toOuterMeasure {p | p.2 = false} = pfail) :=
  claim_7_4_2_of_uniform_on_ok h H hh hH σ (uniform_ok σ)
end
end ITPIRPreproc.MatchVec.Supplement

end


end

open ITPIRPreproc.MatchVec ITPIRPreproc.MatchVec.Supplement
end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real
noncomputable section
variable {h H : ℕ}

def changed (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Fin (dim H) → Fin (2^labelBits H)) (t : Fin h) :=
  univ.filter fun k => R t k = i.2 t * rowVec σ i.1 k ∧
    (univ.filter fun j => R t j=i.2 t*rowVec σ i.1 j ∧ L t j<L t k).card <
      ((i.2 t:ℤ)*ip (R t) (rowVec σ i.1)).toNat

theorem displacement (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Fin (dim H) → Fin (2^labelBits H)) (t : Fin h) (a : Fin (2^h)) :
    ip (flipBlock σ i R L t) (rowVec σ a) - ip (R t) (rowVec σ a) =
      -2*(i.2 t:ℤ) * ∑ k ∈ changed σ i R L t,(rowVec σ i.1 k:ℤ)*(rowVec σ a k:ℤ) := by
  classical
  let S := changed σ i R L t
  have f (k : Fin (dim H)) : flipBlock σ i R L t k = if k∈S then -R t k else R t k := by
    simp [flipBlock,S,changed]
  unfold ip; rw [←sum_sub_distrib]
  unfold changed
  rw [Finset.sum_filter,Finset.mul_sum]
  apply sum_congr rfl; intro k _
  rw [f]; by_cases hk : k∈S
  · have hit := (mem_filter.mp hk).2.1
    change R t k=i.2 t*rowVec σ i.1 k at hit
    have cond := (mem_filter.mp hk).2
    rw [if_pos hk,if_pos cond,hit]; simp only [Units.val_neg,Units.val_mul]; ring
  · have cond : ¬ _ := fun hp => hk (mem_filter.mpr ⟨mem_univ _,hp⟩)
    rw [if_neg hk,if_neg cond]; ring

theorem union_budget (h H : ℕ) (big : h+64≤H) :
    2*h*exp (-((H:ℝ)^2)/6)+2*h*((2:ℝ)^h-1)*exp (-((H:ℝ)^2)/18) ≤ 1/16 := by
  have hi : (64:ℝ)≤H := by exact_mod_cast (show 64≤H by omega)
  have hp : (0:ℝ)<H := by linarith
  have hle : (h:ℝ)≤H := by exact_mod_cast (show h≤H by omega)
  have sq : 3*(H:ℝ)≤(H:ℝ)^2/18 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) hp.le]
  have ea : exp (-((H:ℝ)^2)/6)≤exp (-2*(H:ℝ)) := exp_le_exp.mpr (by nlinarith [sq_nonneg (H:ℝ)])
  have eb : exp (-((H:ℝ)^2)/18)≤exp (-3*(H:ℝ)) := exp_le_exp.mpr (by linarith)
  have em : (2:ℝ)^h ≤ exp H := by
    calc
      _ ≤ (exp 1)^h := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = exp ((h:ℝ)*1) := (exp_nat_mul ..).symm
      _ ≤ _ := exp_le_exp.mpr (by simpa only [mul_one] using hle)
  have prod : ((2:ℝ)^h-1)*exp (-((H:ℝ)^2)/18) ≤ exp (-2*(H:ℝ)) := by
    calc
      _ ≤ exp H * exp (-3*(H:ℝ)) := mul_le_mul (by linarith) eb (by positivity) (by positivity)
      _ = _ := by rw [←exp_add]; ring_nf
  have growth : 64*(H:ℝ) ≤ exp (2*H) := by
    rw [show (2:ℝ)*H=(H:ℝ)+H by ring,exp_add]
    have ez : (H:ℝ) ≤ exp H := le_trans (by linarith : (H:ℝ) ≤ H+1) (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_right hi hp.le).trans (mul_le_mul ez ez hp.le (by positivity))
  have finish : 4*(H:ℝ)*exp (-2*(H:ℝ)) ≤ 1/16 := by
    rw [show -2*(H:ℝ)=-(2*H) by ring,exp_neg,←div_eq_mul_inv,div_le_iff₀ (by positivity)]; linarith
  nlinarith only [finish,mul_le_mul_of_nonneg_left ea (show 0≤2*(h:ℝ) by positivity),
    mul_le_mul_of_nonneg_left prod (show 0≤2*(h:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hle (exp_pos (-2*(H:ℝ))).le]
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section

namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open MajorityFlip
open Finset
noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [LinearOrder B] [Fintype B]

/-- The coordinates negated by rank selection. -/
def picked (S : Finset A) (l : A ↪ B) (F : ℕ) :=
  S.filter fun i => (S.filter fun j => l j < l i).card < F

theorem picked_size (S : Finset A) (l : A ↪ B) (F : ℕ) :
    (picked S l F).card=min S.card F := rank_count S l l.injective F

private def transport (e : Equiv.Perm A) (S : Finset A) := S.map e.toEmbedding

private theorem mem_transport (e : Equiv.Perm A) (S : Finset A) (i : A) :
    e i ∈ transport e S ↔ i∈S := by simp [transport]

private theorem picked_transport (e : Equiv.Perm A) (S : Finset A) (l : A ↪ B) (F : ℕ) :
    picked (transport e S) (e.symm.toEmbedding.trans l) F = transport e (picked S l F) := by
  ext j; obtain ⟨i,rfl⟩ := e.surjective j
  rw [mem_transport]
  have ranks : ((transport e S).filter fun j => l (e.symm j) < l (e.symm (e i))) =
      transport e (S.filter fun j => l j < l i) := by
    ext a; obtain ⟨k,rfl⟩ := e.surjective a
    simp only [mem_filter,mem_transport,e.symm_apply_apply]
  simp only [picked,mem_filter,mem_transport,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,ranks]
  simp [transport]

private theorem move_support (S T : Finset A) (h : S.card=T.card) :
    ∃ e : Equiv.Perm A,transport e S=T := by
  classical
  let f : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  let g : {i : A // i∉S} ≃ {i : A // i∉T} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl,Fintype.card_coe,h])
  let e := Equiv.subtypeCongr f g
  refine ⟨e,?_⟩
  ext j; obtain ⟨i,rfl⟩ := e.surjective j
  rw [mem_transport]
  by_cases hi : i∈S
  · have act : e i=(f ⟨i,hi⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hi]
    rw [act]; exact iff_of_true hi (f ⟨i,hi⟩).property
  · have act : e i=(g ⟨i,hi⟩).val := by simp [e,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hi]
    rw [act]; exact iff_of_false hi (g ⟨i,hi⟩).property



private def relabel (e : Equiv.Perm A) (k : ℕ) :
    (Layer A k × (A ↪ B)) ≃ (Layer A k × (A ↪ B)) where
  toFun x := (⟨transport e x.1.val,by simpa [transport] using x.1.property⟩,e.symm.toEmbedding.trans x.2)
  invFun x := (⟨transport e.symm x.1.val,by simpa [transport] using x.1.property⟩,e.toEmbedding.trans x.2)
  left_inv := by rintro ⟨⟨s,hs⟩,l⟩; apply Prod.ext <;> simp [transport,Finset.map_map] <;> ext <;> simp
  right_inv := by rintro ⟨⟨s,hs⟩,l⟩; apply Prod.ext <;> simp [transport,Finset.map_map] <;> ext <;> simp

/-- Equal-sized target supports have exactly equal numbers of input-support/label pairs. -/
theorem picked_equal_fibers (k F : ℕ) (S T : Finset A) (eq : S.card=T.card) :
    (univ.filter fun p : Layer A k × (A ↪ B) => picked p.1.val p.2 F=S).card =
    (univ.filter fun p : Layer A k × (A ↪ B) => picked p.1.val p.2 F=T).card := by
  classical
  obtain ⟨e,rfl⟩ := move_support S T eq
  let a := relabel (B:=B) e k
  have law (x : Layer A k × (A ↪ B)) : picked (a x).1.val (a x).2 F=transport e (picked x.1.val x.2 F) :=
    picked_transport .. 
  apply card_bij (fun x _ => a x)
  · intro x hx; exact mem_filter.mpr ⟨mem_univ _,(law x).trans (congrArg _ (mem_filter.mp hx).2)⟩
  · intro x _ y _ xy; exact a.injective xy
  · intro y hy; obtain ⟨x,rfl⟩ := a.surjective y
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    have h := (law x).symm.trans (mem_filter.mp hy).2
    ext i; simpa only [← mem_transport e _ i,h]

/-- A uniform input support of size k and a uniform injective label vector
produce a uniform subset of size F among all coordinates, not just inside
an externally fixed set. The identity is cross-multiplied and covers empty inputs. -/
theorem picked_law (k F : ℕ) (le : F≤k) (E : Finset (Finset A)) :
    (univ.filter fun x : Layer A k × (A ↪ B) => picked x.1.val x.2 F ∈ E).card *
        (Fintype.card A).choose F =
      Fintype.card (Layer A k × (A ↪ B)) * ((univ.powersetCard F) ∩ E).card := by
  classical
  let X := Layer A k × (A ↪ B)
  let L := (univ : Finset A).powersetCard F
  let out (x : X) := picked x.1.val x.2 F
  have lands (x : X) : out x ∈ L := mem_powersetCard.mpr ⟨subset_univ _,by dsimp only [out]; rw [picked_size,x.1.property,min_eq_right le]⟩
  by_cases empty : L.Nonempty
  · obtain ⟨T,hT⟩ := empty
    let n := (univ.filter fun x : X => out x=T).card
    have each (y : Finset A) (hy : y∈L) : (univ.filter fun x : X => out x=y).card=n :=
      picked_equal_fibers k F y T ((mem_powersetCard.mp hy).2.trans (mem_powersetCard.mp hT).2.symm)
    have all := card_eq_sum_card_fiberwise (s:=univ) (t:=L) (f:=out) (fun x _ => lands x)
    rw [sum_congr rfl each,sum_const,card_univ,nsmul_eq_mul] at all
    let good := univ.filter fun x : X => out x ∈ E
    have cnt := card_eq_sum_card_fiberwise (s:=good) (t:=L∩E) (f:=out)
      (fun x hx => mem_inter.mpr ⟨lands x,(mem_filter.mp hx).2⟩)
    have term (y : Finset A) (hy : y∈L∩E) : (good.filter fun x => out x=y).card=n := by
      rw [←each y (mem_inter.mp hy).1]
      congr 1; ext x; simp [good]; grind
    rw [sum_congr rfl term,sum_const,nsmul_eq_mul] at cnt
    change good.card * _ = Fintype.card X * (L∩E).card
    rw [cnt,all,show L.card=(Fintype.card A).choose F by simp [L]]; simp only [Nat.cast_id]; ac_rfl
  · have z := not_nonempty_iff_eq_empty.mp empty
    have q : (Fintype.card A).choose F = 0 := by simpa [L] using congrArg Finset.card z
    change _ * _ = _ * (L∩E).card; simp [z,q]

theorem picked_official {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H)
    (L : Fin h → Coord H → Label H) (t : Fin h) (inj : Function.Injective (L t)) :
    changed σ i R L t = picked (supportEquiv (rowVec σ i.1) (i.2 t) (R t)) ⟨L t,inj⟩
      (((i.2 t:ℤ)*ip (R t) (rowVec σ i.1)).toNat) := by
  simp [changed,picked,supportEquiv,filter_filter]
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Real Finset MajorityFlip
noncomputable section
variable {h H : ℕ}

def marked (σ : Seed h H) (a b : Fin (2^h)) :=
  univ.filter fun j => rowVec σ a j=rowVec σ b j

theorem marked_score (σ : Seed h H) (a b : Fin (2^h)) (S : Finset (Coord H)) :
    signedSum (marked σ a b) S = ∑ j ∈ S, ((rowVec σ a j:ℤ):ℝ)*((rowVec σ b j:ℤ):ℝ) := by
  classical
  have point (j : Coord H) :
      ((rowVec σ a j:ℤ):ℝ)*((rowVec σ b j:ℤ):ℝ) = 2*(if j∈marked σ a b then 1 else 0)-1 := by
    rcases Int.units_eq_one_or (rowVec σ a j) with ha|ha <;> rcases Int.units_eq_one_or (rowVec σ b j) with hb|hb <;> norm_num [marked,ha,hb]
  simp_rw [point]
  rw [sum_sub_distrib,←mul_sum,sum_boole,filter_mem_eq_inter]; simp [signedSum]

theorem small_margin_subset_tail (σ : Seed h H) (good : IsGood σ) (a b : Fin (2^h)) (ne : a≠b)
    (F : ℕ) (cap : F≤H^8) (big : h+64≤H) :
    (((univ.powersetCard F).filter fun S => (shift H:ℝ)/2 < |signedSum (marked σ a b) S|).card:ℝ) ≤
      (dim H).choose F * (2*exp (-((H:ℝ)^2)/18)) := by
  classical
  let d := dim H
  let P := marked σ a b
  have hi : (64:ℝ) ≤ H := by exact_mod_cast (show 64≤H by omega)
  have hp : (0:ℝ)<H := by linarith
  have hd : 0<d := by dsimp [d,dim]; omega
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have pos : 0 ≤ mu H := by unfold mu; positivity
  have hdF : F≤d := by
    have : H^8≤H^14 := Nat.pow_le_pow_right (by omega) (by decide)
    dsimp [d,dim]; omega
  have eq : 2*(P.card:ℝ)-(d:ℝ) = (ip (rowVec σ a) (rowVec σ b):ℝ) := by
    simpa [P,d,signedSum,ip,Coord] using marked_score σ a b univ
  have mean : |2*((P.card:ℝ)/d)-1| ≤ mu H := by
    rw [show 2*((P.card:ℝ)/d)-1=(2*P.card-d)/d by field_simp,abs_div,abs_of_pos hdR,div_le_iff₀ hdR,eq]
    exact good a b ne
  let t := 1/(3*(H:ℝ)^3)
  have tpos : 0≤t := by dsimp [t]; positivity
  have bnd := signed_tail (univ : Finset (Coord H)) P (subset_univ _) F (by simpa [Coord,d] using hdF)
    (by simpa [Coord,d] using hd) (mu H) t ((shift H:ℝ)/2) pos tpos (by simpa only [card_univ,Fintype.card_fin] using mean)
  simp only [card_univ,Fintype.card_fin] at bnd
  apply bnd.trans
  gcongr
  have fc : (F:ℝ) ≤ (H:ℝ)^8 := by exact_mod_cast cap
  have s : (shift H:ℝ)=(H:ℝ)^5 := by simp [shift]
  have l : (F:ℝ)*(t^2/2+mu H*t) ≤ (H:ℝ)^8*(t^2/2+mu H*t) :=
    mul_le_mul_of_nonneg_right fc (by positivity)
  rw [s]; apply (sub_le_sub_right l _).trans
  dsimp [t,mu]; field_simp; nlinarith [show (6:ℝ) ≤ (H:ℝ)^3 from by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤64) hi 3]]
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real MajorityFlip
noncomputable section
variable {h H : ℕ}

/-- Conditional tail in the rank-based flip experiment at a fixed support weight. -/
theorem picked_displacement_tail (σ : Seed h H) (good : IsGood σ) (a b : Fin (2^h))
    (ne : a≠b) (k F : ℕ) (le : F≤k) (hk : k≤dim H) (cap : F≤H^8) (big : h+64≤H) :
    ((univ.filter fun x : Layer (Coord H) k × (Coord H ↪ Label H) =>
      (shift H:ℝ)/2 < |signedSum (marked σ a b) (picked x.1.val x.2 F)|).card:ℝ) ≤
      Fintype.card (Layer (Coord H) k × (Coord H ↪ Label H)) * (2*exp (-((H:ℝ)^2)/18)) := by
  classical
  let L := (univ : Finset (Coord H)).powersetCard F
  let E := L.filter fun S => (shift H:ℝ)/2 < |signedSum (marked σ a b) S|
  have prob := picked_law (A:=Coord H) (B:=Label H) k F le E
  have pos : (0:ℝ) < (dim H).choose F := by exact_mod_cast Nat.choose_pos (le.trans hk)
  have land (x : Layer (Coord H) k × (Coord H ↪ Label H)) : picked x.1.val x.2 F ∈ L := by
    apply mem_powersetCard.mpr; exact ⟨subset_univ _,by rw [picked_size,x.1.property,min_eq_right le]⟩
  have inter : L ∩ E = E := inter_eq_right.mpr (filter_subset _ _)
  rw [show Fintype.card (Coord H)=dim H from Fintype.card_fin _] at prob
  change _ * (dim H).choose F = _ * (L∩E).card at prob
  rw [inter] at prob
  simp only [E,mem_filter,land,true_and] at prob
  have raw := small_margin_subset_tail σ good a b ne F cap big
  apply (le_of_mul_le_mul_right _ pos)
  calc
    _ = (Fintype.card (Layer (Coord H) k × (Coord H ↪ Label H)):ℝ) * E.card := by dsimp only [E]; exact_mod_cast prob
    _ ≤ _ := mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg _)
    _ = _ := by ring
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section

section

section
set_option autoImplicit false
namespace NoisyOWMPC.ReleaseSymmetry

/-- Squared anti-concentration estimate for the largest atom at even time. -/
theorem central_square (s : ℕ) :
    (s+1) * (Nat.centralBinom s)^2 ≤ 16^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h := Nat.succ_mul_centralBinom_succ s
    have eq := congrArg (fun z : ℕ => z^2) h
    have ratio : (2*s+1)^2*(s+2) ≤ 4*(s+1)^3 := by nlinarith
    have A := Nat.mul_le_mul_right (4*(Nat.centralBinom s)^2) ratio
    have B := Nat.mul_le_mul_right (16*(s+1)^2) ih
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
    rw [pow_succ (16:ℕ) s]
    nlinarith only [A,B,congrArg (fun z : ℕ => (s+2)*z) eq]

/-- A point mass of a fair walk at time k is at most the reciprocal
square root of floor(k/2)+1, written without divisions or square roots. -/
theorem walk_atom (k j : ℕ) :
    (k/2+1)*(k.choose j)^2 ≤ (2^k)^2 := by
  let s := k/2
  have even (l : ℕ) : (2*s).choose l ≤ Nat.centralBinom s := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.choose_le_middle l (2*s)
  have bound : k.choose j ≤ (if k=2*s then 1 else 2) * Nat.centralBinom s := by
    split_ifs with h
    · simpa [h] using even j
    · have odd : k=2*s+1 := by dsimp [s] at *; omega
      rw [odd]; cases j with
      | zero => simp; have := Nat.centralBinom_pos s; omega
      | succ j => rw [Nat.choose_succ_succ]; have := even j; have := even j.succ; omega
  have core := central_square s
  have power : (2^(2*s))^2 = 16^s := by rw [pow_mul,← pow_mul, Nat.mul_comm s 2,pow_mul]; norm_num
  change (s+1)*_ ≤ _
  by_cases e : k=2*s
  · simp only [if_pos e,one_mul] at bound
    calc
      _ ≤ (s+1)*(Nat.centralBinom s)^2 := by gcongr
      _ ≤ _ := core.trans (by rw [e,power])
  · simp only [if_neg e] at bound
    have odd : k=2*s+1 := by dsimp [s] at *; omega
    calc
      _ ≤ (s+1)*(2*Nat.centralBinom s)^2 := by gcongr
      _ = 4*((s+1)*(Nat.centralBinom s)^2) := by ring
      _ ≤ 4*16^s := Nat.mul_le_mul_left 4 core
      _ = _ := by rw [odd,pow_succ (2:ℕ) (2*s),mul_pow,power]; ring

end NoisyOWMPC.ReleaseSymmetry

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

/-- A fair k-step walk hits any one value with probability at most
sqrt(2/k), including both parities of k. -/
theorem binomial_atom {k : ℕ} (hk : 0<k) (j : ℕ) :
    (k.choose j : ℝ)/(2:ℝ)^k ≤ sqrt (2/(k:ℝ)) := by
  have sq := NoisyOWMPC.ReleaseSymmetry.walk_atom k j
  have castSq : ((k/2 : ℕ)+1:ℝ)*(k.choose j:ℝ)^2 ≤ ((2:ℝ)^k)^2 := by exact_mod_cast sq
  have half : (k:ℝ)≤2*((k/2:ℕ)+1:ℝ) := by exact_mod_cast (show k≤2*(k/2+1) by omega)
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [div_pow,div_le_div_iff₀ (by positivity) (by exact_mod_cast hk)]
  nlinarith only [castSq,mul_le_mul_of_nonneg_right half (sq_nonneg (k.choose j : ℝ))]

/-- With independent copies of a symmetric integer-valued variable W,
the strict event W₁ > |W₂| occupies at most one quadrant. Ties cost nothing. -/
theorem strict_quadrant {A : Type} [Fintype A] (score : A → ℤ) (negate : A ≃ A)
    (flip : ∀ a,score (negate a) = -score a) :
    4*(univ.filter fun p : A×A => |score p.2| < score p.1).card ≤ Fintype.card (A×A) := by
  classical
  let P (a b : A) : ℕ := if |score b| < score a then 1 else 0
  have disj (a b) : P a b+P (negate a) b+P b a+P (negate b) a ≤ 1 := by
    have ha := le_abs_self (score a); have hna := neg_le_abs (score a)
    have hb := le_abs_self (score b); have hnb := neg_le_abs (score b)
    dsimp [P]; simp only [flip]; split_ifs <;> omega
  have rev : ∑ a,∑ b,P (negate a) b = ∑ a,∑ b,P a b := negate.sum_comp (fun a => ∑ b,P a b)
  have rev' : ∑ a,∑ b,P (negate b) a = ∑ a,∑ b,P a b := by
    rw [Finset.sum_comm]; exact rev
  have swap : ∑ a,∑ b,P b a = ∑ a,∑ b,P a b := Finset.sum_comm
  have h := Finset.sum_le_sum (s:=univ) (fun a _ => Finset.sum_le_sum (s:=univ) (fun b _ => disj a b))
  simp only [sum_add_distrib,rev,rev',swap] at h
  have count : (univ.filter fun p : A×A => |score p.2| < score p.1).card = ∑ a,∑ b,P a b := by
    rw [← Fintype.sum_prod_type (fun p : A×A => P p.1 p.2)]
    simp [P,Finset.sum_boole]
  rw [count,Fintype.card_prod]; simp at h; omega

/-- If an integer perturbation opens a positive quadrant that was closed,
the first score lies in an interval of length at most the perturbation.
The same interval works whichever of the two blocks carries the excess. -/
theorem boundary {x y e : ℤ} (accepted : |y| < x+e ∨ |y+e| < x) (closed : ¬ |y|<x) :
    |y|-|e| < x ∧ x≤|y| := by
  have tri : |y|≤|y+e|+|e| := by simpa using abs_sub (y+e) e
  have he := le_abs_self e
  rcases accepted with h|h <;> constructor <;> omega

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset
noncomputable section

/-- Count scores landing in the integer half-open interval of possible
boundary crossings. Its length is exactly the magnitude of the excess. -/
theorem band_count {A : Type} [Fintype A] (score : A → ℤ) (peak : ℕ)
    (atom : ∀ z,(univ.filter fun a => score a=z).card ≤ peak) (s e : ℤ) :
    (univ.filter fun a => |s|-|e|<score a ∧ score a≤|s|).card ≤ e.natAbs*peak := by
  classical
  let band := Ioc (|s|-|e|) |s|
  let fiber (z : ℤ) := univ.filter fun a => score a=z
  have sub : (univ.filter fun a => |s|-|e|<score a ∧ score a≤|s|) ⊆ band.biUnion fiber := by
    intro a ha; obtain ⟨_,h⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨score a,mem_Ioc.mpr h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have size : band.card=e.natAbs := by dsimp [band]; rw [Int.card_Ioc,sub_sub_cancel]; rw [Int.abs_eq_natAbs,Int.toNat_natCast]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul band fiber peak (fun z _ => atom z)).trans_eq
    (congrArg (·*peak) size))

/-- In a balanced pair of symmetric walks, an excess walk can only increase
the strict-quadrant count by the peak atom times its total absolute displacement. -/
theorem perturbed_quadrant {A E : Type} [Fintype A] [Fintype E]
    (score : A → ℤ) (negate : A ≃ A) (flip : ∀ a,score (negate a) = -score a)
    (extra : E → ℤ) (peak : ℕ) (atom : ∀ z,(univ.filter fun a => score a=z).card ≤ peak)
    (ok : (A×A)×E → Prop) [DecidablePred ok]
    (meaning : ∀ a b e,ok ((a,b),e) →
       |score b| < score a+extra e ∨ |score b+extra e| < score a) :
    4*(univ.filter ok).card ≤ Fintype.card ((A×A)×E) +
      4*Fintype.card A*peak*(∑ e,(extra e).natAbs) := by
  classical
  let base (a b : A) : ℕ := if |score b|<score a then 1 else 0
  let band (a b : A) (e : E) : ℕ := if |score b|-|extra e|<score a ∧ score a≤|score b| then 1 else 0
  have one (a b : A) (e : E) : (if ok ((a,b),e) then 1 else 0) ≤ base a b+band a b e := by
    by_cases y : ok ((a,b),e)
    · by_cases z : |score b|<score a
      · simp [y,z,base]
      · simp [y,z,base,band,boundary (meaning a b e y) z]
    · simp [y]
  have total : (univ.filter ok).card ≤ (∑ a,∑ b,base a b)*Fintype.card E +
          Fintype.card A*peak*(∑ e,(extra e).natAbs) := by
    calc
      _ = ∑ p : (A×A)×E, if ok p then 1 else 0 := by simp [Finset.sum_boole]
      _ ≤ ∑ p : (A×A)×E, (base p.1.1 p.1.2+band p.1.1 p.1.2 p.2) :=
        sum_le_sum fun p _ => one .. 
      _ = (∑ a,∑ b,base a b)*Fintype.card E + ∑ b,∑ e,∑ a,band a b e := by
        simp only [sum_add_distrib,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul]
        congr 1
        · simp [Finset.mul_sum,Finset.sum_mul,mul_comm]
        · rw [Finset.sum_comm]; apply sum_congr rfl; intro b _; rw [Finset.sum_comm]
      _ ≤ _ := by
        apply Nat.add_le_add_left
        calc
          _ ≤ ∑ _b : A,∑ e : E, (extra e).natAbs*peak := by
            apply sum_le_sum; intro b _; apply sum_le_sum; intro e _
            simpa [band,Finset.sum_boole] using band_count score peak atom (score b) (extra e)
          _ = _ := by simp [← Finset.sum_mul]; ring
  have q := strict_quadrant score negate flip
  have repl : (univ.filter fun p : A×A => |score p.2| < score p.1).card=∑ a,∑ b,base a b := by
    rw [← Fintype.sum_prod_type (fun p : A×A => base p.1 p.2)]; simp [base,Finset.sum_boole]
  rw [repl] at q
  have mul := Nat.mul_le_mul_right (Fintype.card E) q
  rw [Fintype.card_prod (α:=A×A) (β:=E)]
  nlinarith only [total,mul]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end


end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

abbrev Walk (k : ℕ) := Fin k → Bool

def step (b : Bool) : ℤ := if b then 1 else -1

def score {k : ℕ} (w : Walk k) : ℤ := ∑ t, step (w t)

theorem score_cons {k : ℕ} (b : Bool) (w : Walk k) :
    score (Fin.cons b w) = step b + score w := by
  simp [score, Fin.sum_univ_succ]

/-- Summing over the initial step cancels the mixed term. -/
theorem second_moment (k : ℕ) :
    ∑ w : Walk k, (score w : ℝ)^2 = (2:ℝ)^k*k := by
  classical
  induction k with
  | zero => simp [score]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Bool)
    have h (p : Bool × Walk k) : score (e p)=step p.1+score p.2 := score_cons .. 
    rw [← e.sum_comp (fun w => (score w : ℝ)^2)]
    simp_rw [h,Int.cast_add]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    have term (w : Walk k) : ((step true:ℝ)+(score w:ℝ))^2 +
        ((step false:ℝ)+(score w:ℝ))^2 = 2*(score w:ℝ)^2 + 2 := by norm_num [step]; ring
    simp_rw [term]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [Walk,pow_succ]; ring

/-- The mean absolute displacement of k independent fair signs is at most √k. -/
theorem absolute_moment (k : ℕ) :
    ((∑ w : Walk k,(score w).natAbs : ℕ) : ℝ) ≤ (2:ℝ)^k*sqrt k := by
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun w : Walk k => |(score w:ℝ)|)
  simp only [sq_abs,second_moment,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat] at cs
  push_cast
  simp_rw [Nat.cast_natAbs,Int.cast_abs]
  have eqsq : ((2:ℝ)^k*sqrt k)^2 = (2:ℝ)^k*((2:ℝ)^k*k) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  exact le_of_sq_le_sq (cs.trans_eq eqsq.symm) (by positivity)

def plusSet {k : ℕ} (w : Walk k) := univ.filter (fun t => w t = true)

private theorem plus_inj {k : ℕ} : Function.Injective (plusSet (k:=k)) := by
  intro u v eq
  funext t
  have mem : t∈plusSet u ↔ t∈plusSet v := by rw [eq]
  simp only [plusSet,mem_filter,mem_univ,true_and] at mem
  cases a : u t <;> cases b : v t <;> simp [a,b] at *

theorem score_eq {k : ℕ} (w : Walk k) : score w=2*((plusSet w).card:ℤ)-k := by
  have each (t : Fin k) : step (w t)=2*(if w t=true then (1:ℤ) else 0)-1 := by
    cases h : w t <;> simp [h,step]
  unfold score; simp_rw [each]; rw [sum_sub_distrib,← mul_sum]; simp [Finset.sum_boole,plusSet]

/-- A fixed walk score determines the number of positive steps. -/
theorem walk_atom_count (k : ℕ) (z : ℤ) :
    (univ.filter fun w : Walk k => score w=z).card ≤ k.choose (k/2) := by
  classical
  let hits := univ.filter (fun w : Walk k => score w=z)
  change hits.card ≤ _
  by_cases H : hits.Nonempty
  · obtain ⟨w,hw⟩ := H
    let j := (plusSet w).card
    have hz := (mem_filter.mp hw).2
    have sub : hits.image plusSet ⊆ univ.powersetCard j := by
      intro S hS; obtain ⟨v,hv,rfl⟩ := mem_image.mp hS
      apply mem_powersetCard.mpr; refine ⟨subset_univ _,?_⟩
      have hvz := (mem_filter.mp hv).2
      have a := score_eq v; have b := score_eq w; dsimp [j]; change score w=z at hz
      change score v=z at hvz; omega
    calc
      _ = (hits.image plusSet).card := (card_image_of_injective _ plus_inj).symm
      _ ≤ _ := (card_le_card sub).trans (by simpa using Nat.choose_le_middle j k)
  · simp [not_nonempty_iff_eq_empty.mp H]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

private def negateWalk (k : ℕ) : Walk k ≃ Walk k where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := by funext; simp
  right_inv _ := by funext; simp

private theorem score_flip {k : ℕ} (w : Walk k) : score (negateWalk k w) = -score w := by
  unfold score
  rw [← sum_neg_distrib]
  apply sum_congr rfl; intro t _
  change step (!(w t)) = -step (w t)
  cases w t <;> decide

/-- With k balanced coordinates of each kind and s excess coordinates,
the excess above one quarter is at most √(2/k) √s. -/
theorem balanced_walk_bound {k s : ℕ} (hk : 0<k)
    (ok : (Walk k × Walk k) × Walk s → Prop) [DecidablePred ok]
    (meaning : ∀ a b e,ok ((a,b),e) →
       |score b| < score a + score e ∨ |score b + score e| < score a) :
    ((univ.filter ok).card:ℝ)/(((2:ℝ)^k)^2*2^s) ≤ 1/4 + sqrt (2/(k:ℝ))*sqrt s := by
  classical
  let K := (2:ℝ)^k
  let S := (2:ℝ)^s
  let A := (univ.filter ok).card
  let peak := k.choose (k/2)
  let M := ∑ e : Walk s,(score e).natAbs
  have total := perturbed_quadrant score (negateWalk k) score_flip (@score s) peak
    (walk_atom_count k) ok meaning
  have num : 4*(A:ℝ) ≤ K^2*S + 4*K*(peak:ℝ)*(M:ℝ) := by
    dsimp [K,S,A,peak,M]
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at total
    rw [sq]
    exact_mod_cast total
  have mass : (peak:ℝ) ≤ sqrt (2/(k:ℝ))*K :=
    (div_le_iff₀ (by positivity)).mp (binomial_atom hk (k/2))
  have am : (M:ℝ) ≤ S*sqrt s := absolute_moment s
  have err := mul_le_mul mass am (by positivity) (by positivity)
  change (A:ℝ)/(K^2*S) ≤ _
  apply (div_le_iff₀ (show 0<K^2*S by dsimp [K,S]; positivity)).mpr
  nlinarith only [num, mul_le_mul_of_nonneg_left err (show 0≤4*K by dsimp [K]; positivity)]

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

theorem count_reindex {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    (p : B → Prop) [DecidablePred p] :
    (univ.filter fun a => p (e a)).card = (univ.filter p).card := by
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · intro a _ b _ h; exact e.injective h
  · intro b hb; refine ⟨e.symm b,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply _⟩
    simpa using (mem_filter.mp hb).2

private def join (k s : ℕ) : (Walk k × Walk s) ≃ Walk (k+s) :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin s) Bool).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl Bool))

private theorem score_join {k s : ℕ} (w : Walk k × Walk s) :
    score (join k s w)=score w.1+score w.2 := by
  change (∑ i, step ((join k s w) i))=_
  rw [← finSumFinEquiv.sum_comp (fun i => step ((join k s w) i)),Fintype.sum_sum_type]
  rcases w with ⟨a,b⟩; simp [join,Equiv.arrowCongr,score]

private def growLeft (k s : ℕ) : ((Walk k × Walk k) × Walk s) ≃ (Walk (k+s) × Walk k) where
  toFun p := (join k s (p.1.1,p.2),p.1.2)
  invFun p := ((((join k s).symm p.1).1,p.2),((join k s).symm p.1).2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

private def growRight (k s : ℕ) : ((Walk k × Walk k) × Walk s) ≃ (Walk k × Walk (k+s)) where
  toFun p := (p.1.1,join k s (p.1.2,p.2))
  invFun p := ((p.1,((join k s).symm p.2).1),((join k s).symm p.2).2)
  left_inv := by rintro ⟨⟨a,b⟩,c⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def quadCount (m n : ℕ) :=
  (univ.filter fun p : Walk m × Walk n => |score p.2| < score p.1).card

/-- Probability of a strict quadrant for independent simple walks of unequal lengths. -/
theorem unequal_walk_bound (m n : ℕ) (hk : 0 < min m n) :
    (quadCount m n : ℝ)/(2:ℝ)^(m+n) ≤ 1/4 + sqrt ((2:ℝ)/(min m n:ℕ))*sqrt (max m n-min m n:ℕ) := by
  classical
  rcases le_total n m with h|h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [min_eq_right (Nat.le_add_right ..),max_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left] at *
    let P := fun p : Walk (n+s) × Walk n => |score p.2| < score p.1
    have bound := balanced_walk_bound (s:=s) hk (fun p => P (growLeft n s p)) (by
      intro a b e hit; left; change |score b| < score (join n s (a,e)) at hit; rwa [score_join] at hit)
    rw [count_reindex (growLeft n s) P] at bound
    convert bound using 2 <;> simp [quadCount,P,pow_add,pow_two] <;> ring
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [min_eq_left (Nat.le_add_right ..),max_eq_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at *
    let P := fun p : Walk m × Walk (m+s) => |score p.2| < score p.1
    have bound := balanced_walk_bound (s:=s) hk (fun p => P (growRight m s p)) (by
      intro a b e hit; right; change |score (join m s (b,e))| < score a at hit; rwa [score_join] at hit)
    rw [count_reindex (growRight m s) P] at bound
    convert bound using 2 <;> simp [quadCount,P,pow_add,pow_two] <;> ring

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement.MajorityPair
open Finset Real
noncomputable section

private def bitEquiv (u : ℤˣ) : ℤˣ ≃ Bool where
  toFun r := decide (r=u)
  invFun b := if b then u else -u
  left_inv r := by rcases Int.units_eq_one_or u with hu|hu <;> rcases Int.units_eq_one_or r with hr|hr <;> simp [hu,hr]
  right_inv b := by cases b <;> rcases Int.units_eq_one_or u with h|h <;> simp [h]

private theorem step_bit (r u : ℤˣ) : step (bitEquiv u r) = (r:ℤ)*(u:ℤ) := by
  rcases Int.units_eq_one_or r with h|h <;> rcases Int.units_eq_one_or u with g|g <;> simp [step,bitEquiv,h,g]

variable {d : ℕ} (u v : Fin d → ℤˣ)
private abbrev Pos := {i : Fin d // u i=v i}
private abbrev Neg := {i : Fin d // ¬u i=v i}
private abbrev m := Fintype.card (Pos u v)
private abbrev n := Fintype.card (Neg u v)
private def coords : Fin (m u v) ⊕ Fin (n u v) ≃ Fin d :=
  ((Fintype.equivFin (Pos u v)).symm.sumCongr (Fintype.equivFin (Neg u v)).symm).trans
    (Equiv.sumCompl (fun i => u i=v i))

private theorem same (j : Fin (m u v)) : u (coords u v (.inl j))=v (coords u v (.inl j)) :=
  ((Fintype.equivFin (Pos u v)).symm j).property

private theorem opposite (j : Fin (n u v)) : v (coords u v (.inr j)) = -u (coords u v (.inr j)) := by
  let i := coords u v (.inr j)
  have ne : u i≠v i := ((Fintype.equivFin (Neg u v)).symm j).property
  change v i = -u i
  rcases Int.units_eq_one_or (v i) with a|a <;> rcases Int.units_eq_one_or (u i) with b|b <;> simp_all

private theorem dimension : m u v+n u v=d := by simpa using Fintype.card_congr (coords u v)
private theorem sq_unit (x : ℤˣ) : (x:ℤ)*(x:ℤ)=1 := by rcases Int.units_eq_one_or x with h|h <;> simp [h]

private theorem correlation : ip u v=(m u v:ℤ)-(n u v:ℤ) := by
  unfold ip
  rw [← (coords u v).sum_comp (fun i => (u i:ℤ)*(v i:ℤ)),Fintype.sum_sum_type]
  simp_rw [← same u v,opposite u v,Units.val_neg,mul_neg,sq_unit]
  simp; ring

private def split : (Fin d → ℤˣ) ≃ (Walk (m u v) × Walk (n u v)) :=
  ((Equiv.piCongrRight (fun i => bitEquiv (u i))).trans
    ((coords u v).symm.arrowCongr (Equiv.refl Bool))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem scores (r : Fin d → ℤˣ) :
    ip r u=score (split u v r).1+score (split u v r).2 ∧
    ip r v=score (split u v r).1-score (split u v r).2 := by
  have first : score (split u v r).1 = ∑ j : Fin (m u v),
      (r (coords u v (.inl j)):ℤ)*(u (coords u v (.inl j)):ℤ) := by
    apply sum_congr rfl; intro j _; exact step_bit .. 
  have second : score (split u v r).2 = ∑ j : Fin (n u v),
      (r (coords u v (.inr j)):ℤ)*(u (coords u v (.inr j)):ℤ) := by
    apply sum_congr rfl; intro j _; exact step_bit ..
  rw [first,second]
  constructor
  · unfold ip; rw [← (coords u v).sum_comp (fun i => (r i:ℤ)*(u i:ℤ)),Fintype.sum_sum_type]
  · unfold ip; rw [← (coords u v).sum_comp (fun i => (r i:ℤ)*(v i:ℤ)),Fintype.sum_sum_type]
    simp_rw [← same u v,opposite u v,Units.val_neg,mul_neg,Finset.sum_neg_distrib]; ring

theorem quadrant_count : (univ.filter fun r : Fin d → ℤˣ => 0 < ip r u ∧ 0 < ip r v).card =
    quadCount (m u v) (n u v) := by
  let q := fun p : Walk (m u v) × Walk (n u v) => |score p.2| < score p.1
  change _ = (univ.filter q).card
  rw [← count_reindex (split u v) q]
  congr 1
  apply filter_congr; intro r _
  have z := scores u v r
  dsimp [q]; rw [z.1,z.2,abs_lt]; omega

/-- The denominator is 2^d and the excess block has length |⟨u,v⟩|. -/
theorem geometric_reduction :
    ∃ m n : ℕ,m+n=d ∧ ip u v=(m:ℤ)-(n:ℤ) ∧
      (univ.filter fun r : Fin d → ℤˣ => 0 < ip r u ∧ 0 < ip r v).card = quadCount m n :=
  ⟨_,_,dimension ..,correlation ..,quadrant_count ..⟩

end
end ITPIRPreproc.MatchVec.Supplement.MajorityPair

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open Finset Real MajorityPair
noncomputable section

private theorem oriented_ip {d : ℕ} (r v : Fin d → ℤˣ) (b : ℤˣ) :
    ip r (fun j => b*v j) = (b:ℤ)*ip r v := by
  unfold ip; rw [mul_sum]; apply sum_congr rfl; intro i _
  simp only [Units.val_mul]; ring

private theorem oriented_correlation {d : ℕ} (v w : Fin d → ℤˣ) (b c : ℤˣ) :
    |(ip (fun j => b*v j) (fun j => c*w j):ℝ)|=|(ip v w:ℝ)| := by
  have eq : ip (fun j => b*v j) (fun j => c*w j)=(b:ℤ)*(c:ℤ)*ip v w := by
    unfold ip; rw [mul_sum]; apply sum_congr rfl; intro i _; simp only [Units.val_mul]; ring
  rw [eq]; rcases Int.units_eq_one_or b with f|f <;> rcases Int.units_eq_one_or c with g|g <;> simp [f,g]

/-- The strict quadrant comparison actually gives the excess √(2s/k), with
s the absolute sign imbalance and k the smaller coordinate class. -/
theorem lemma_7_2 (d : ℕ) (hd : Odd d) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (v v' : Fin d → ℤˣ) (hvv : |((ip v v' : ℤ) : ℝ)| ≤ μ * d) (b b' : ℤˣ) :
    (((Finset.univ.filter fun r : Fin d → ℤˣ =>
        0 < (b : ℤ) * ip r v ∧ 0 < (b' : ℤ) * ip r v').card : ℝ) / (2 : ℝ) ^ d) ≤
      1 / 4 + 8 * Real.sqrt μ + 4 / Real.sqrt d := by
  classical
  let u := fun j => b*v j
  let w := fun j => b'*v' j
  obtain ⟨m,n,dim,corr,count⟩ := geometric_reduction u w
  have matchCount : (univ.filter fun r : Fin d → ℤˣ => 0 < (b:ℤ)*ip r v ∧ 0 < (b':ℤ)*ip r v').card=quadCount m n := by
    simpa only [u,w,oriented_ip] using count
  rw [matchCount]
  let k := min m n
  let s := max m n-k
  have size : 2*k+s=d := by dsimp [k,s]; omega
  have imbalance : (s:ℝ) ≤ μ*d := by
    have eq : (s:ℝ)=|(ip u w:ℝ)| := by
      rw [corr,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      dsimp [s,k]
      rcases le_total m n with h|h
      · rw [max_eq_right h,min_eq_left h,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
      · rw [max_eq_left h,min_eq_right h,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    rwa [eq,show |(ip u w:ℝ)|=|(ip v v':ℝ)| from oriented_correlation ..]
  have dp : 0<d := hd.pos
  have D : (0:ℝ)<d := by exact_mod_cast dp
  have dimR : 2*(k:ℝ)+(s:ℝ)=d := by exact_mod_cast size
  have lo : (d:ℝ) ≤ 4*(k:ℝ) := by nlinarith only [dimR,imbalance,mul_le_mul_of_nonneg_right hμ1 D.le]
  have kp : (0:ℝ)<k := by linarith
  have hk : 0<k := by exact_mod_cast kp
  have base := unequal_walk_bound m n hk
  rw [dim] at base
  change (quadCount m n:ℝ)/2^d ≤ 1/4+sqrt ((2:ℝ)/k)*sqrt (s:ℝ) at base
  have prod : 2/(k:ℝ)*s ≤ 64*μ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ kp]
    nlinarith only [imbalance,mul_le_mul_of_nonneg_left lo hμ0,mul_nonneg kp.le hμ0]
  have sq : sqrt ((2:ℝ)/k)*sqrt (s:ℝ) ≤ 8*sqrt μ := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ sqrt (64*μ) := Real.sqrt_le_sqrt prod
      _ = 8*sqrt μ := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  exact base.trans (by linarith [show 0≤4/sqrt (d:ℝ) by positivity])

end
end ITPIRPreproc.MatchVec.Supplement

end



end

section

namespace ITPIRPreproc.MatchVec.Supplement.Rademacher
open Real Finset
noncomputable section

variable {A : Type} [Fintype A]
/-- The sum of the two exponential weights on each sign-flip orbit is constant. -/
theorem single_moment (f : A → ℝ) (sgn : ∀ a,f a=1 ∨ f a= -1)
    (e : A ≃ A) (flip : ∀ a,f (e a)= -f a) (q : ℝ) :
    ∑ a,exp (q*f a) = (Fintype.card A : ℝ)*cosh q := by
  have perm := e.sum_comp (fun a => exp (q*f a))
  have eq (a : A) : exp (q*f a) + exp (q*f (e a))=2*cosh q := by
    rw [flip,cosh_eq]; rcases sgn a with h|h <;> rw [h] <;> simp <;> ring
  have total := congrArg (fun g : A → ℝ => ∑ a,g a) (funext eq)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  change (∑ a,exp (q*f (e a)))=∑ a,exp (q*f a) at perm
  linarith

theorem sum_moment (f : A → ℝ) (sgn : ∀ a,f a=1 ∨ f a= -1)
    (e : A ≃ A) (flip : ∀ a,f (e a)= -f a) (q : ℝ) (d : ℕ) :
    ∑ w : Fin d → A, exp (q*∑ j,f (w j)) ≤
      (Fintype.card (Fin d → A) : ℝ)*exp ((d:ℝ)*(q^2/2)) := by
  simp_rw [Finset.mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (a : A) => exp (q*f a))]
  simp only [single_moment f sgn e flip,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Nat.cast_pow,mul_pow,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.cosh_pos q).le (Real.cosh_le_exp_half_sq q) d)
    (by positivity)

/-- Two-sided Chernoff bound for a product of finite uniform spaces
admitting a measure-preserving sign flip on each coordinate. -/
theorem tail_count (f : A → ℝ) (sgn : ∀ a,f a=1 ∨ f a= -1)
    (e : A ≃ A) (flip : ∀ a,f (e a)= -f a) (q : ℝ) (hq : 0≤q) (d : ℕ) :
    ((univ.filter fun w : Fin d → A => q*d < |∑ j,f (w j)|).card : ℝ) ≤
      (Fintype.card (Fin d → A) : ℝ)*(2*exp (-(q^2*d/2))) := by
  classical
  let S (w : Fin d → A) := ∑ j,f (w j)
  let cutoff := q*(q*d)
  have point (w : Fin d → A) : (if q*d < |S w| then (1:ℝ) else 0) ≤
      (exp (q*S w)+exp ((-q)*S w))*exp (-cutoff) := by
    split_ifs with h
    · rw [lt_abs] at h
      have one {z : ℝ} (hz : cutoff≤z) : 1 ≤ exp z*exp (-cutoff) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]; linarith
      rcases h with h|h
      · have := one (mul_le_mul_of_nonneg_left h.le hq)
        rw [add_mul]; linarith [mul_nonneg (exp_pos ((-q)*S w)).le (exp_pos (-cutoff)).le]
      · have h' : q*d ≤ -S w := by linarith
        have eq : q*(-S w)=(-q)*S w := by ring
        have := one ((mul_le_mul_of_nonneg_left h' hq).trans_eq eq)
        rw [add_mul]; linarith [mul_nonneg (exp_pos (q*S w)).le (exp_pos (-cutoff)).le]
    · positivity
  have bound := Finset.sum_le_sum (s:=univ) (fun w _ => point w)
  have plus := sum_moment f sgn e flip q d
  have minus := sum_moment f sgn e flip (-q) d
  simp only [neg_sq] at minus
  change (∑ w,exp (q*S w)) ≤ _ at plus
  change (∑ w,exp ((-q)*S w)) ≤ _ at minus
  rw [← Finset.sum_mul,Finset.sum_add_distrib] at bound
  calc
    _ = ∑ w, if q*d < |S w| then (1:ℝ) else 0 := by simp [S,Finset.sum_boole]
    _ ≤ _ := bound
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add plus minus) (exp_pos _).le
    _ = _ := by
      rw [← two_mul,mul_assoc,mul_assoc,← Real.exp_add]
      rw [show (d:ℝ)*(q^2/2)+ -cutoff= -(q^2*d/2) by unfold cutoff; ring]
      ring

end
end ITPIRPreproc.MatchVec.Supplement.Rademacher

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Real Finset MajorityFlip MajorityPair
noncomputable section

def margin {A : Type} [Fintype A] (s : Finset A) := 2*s.card-Fintype.card A

private def fold {d : ℕ} (odd : Odd d) : (Positive (Fin d) × Bool) ≃ Finset (Fin d) where
  toFun x := if x.2 then x.1.val else x.1.valᶜ
  invFun s := if h : d < 2*s.card then (⟨s,by simpa using h⟩,true) else
    (⟨sᶜ,by obtain ⟨k,e⟩ := odd; have := s.card_le_univ; simp only [Fintype.card_fin,card_compl] at *; omega⟩,false)
  left_inv := by
    rintro ⟨s,b⟩; have hs := s.property; simp only [Fintype.card_fin] at hs
    cases b <;> simp [hs,card_compl,show ¬d<2*(d-s.val.card) by have := s.val.card_le_univ; simp only [Fintype.card_fin] at *; omega]
  right_inv s := by dsimp only; split <;> simp

private def bits (d : ℕ) : Walk d ≃ Finset (Fin d) where
  toFun := plusSet
  invFun S i := decide (i∈S)
  left_inv w := by funext i; simp [plusSet]
  right_inv S := by ext i; simp [plusSet]

theorem margin_tail (H : ℕ) (hp : 0<H) :
    ((univ.filter fun s : Positive (Coord H) => H^8 < margin s.val).card:ℝ) ≤
      Fintype.card (Positive (Coord H))*(2*exp (-((H:ℝ)^2)/6)) := by
  classical
  let d := dim H
  have dpos : (0:ℝ)<d := by dsimp [d,dim]; positivity
  have odd : Odd d := ⟨H^14,by simp [d,dim, two_mul]⟩
  let absEvent (S : Finset (Fin d)) := (H:ℝ)^8 < |2*(S.card:ℝ)-d|
  let e := fold odd
  have symm (p : Positive (Fin d) × Bool) : absEvent (e p) ↔ H^8 < margin p.1.val := by
    rcases p with ⟨s,b⟩; have hs := s.property
    have size := s.val.card_le_univ
    simp only [Fintype.card_fin] at hs size
    have nonneg : 0≤2*(s.val.card:ℝ)-d := by exact_mod_cast (show (0:ℤ)≤2*(s.val.card:ℤ)-d by omega)
    have cast : ((margin s.val:ℕ):ℝ)=2*(s.val.card:ℝ)-d := by simp [margin,Nat.cast_sub hs.le]
    cases b <;> simp only [absEvent,e,fold,Equiv.coe_fn_mk,Bool.false_eq_true,if_false,if_true,card_compl,
      Fintype.card_fin,Nat.cast_sub size]
    · rw [show 2*((d:ℝ)-s.val.card)-d= -(2*(s.val.card:ℝ)-d) by ring,abs_neg,abs_of_nonneg nonneg,←cast]; exact_mod_cast Iff.rfl
    · rw [abs_of_nonneg nonneg,←cast]; exact_mod_cast Iff.rfl
  let q := (H:ℝ)^8/d
  let f (b : Bool) : ℝ := if b then 1 else -1
  let neg : Bool ≃ Bool := ⟨Bool.not,Bool.not,by intro b; cases b <;> rfl,by intro b; cases b <;> rfl⟩
  have tail := Rademacher.tail_count f (by intro b; cases b <;> simp [f]) neg
    (by intro b; cases b <;> simp [f,neg]) q (by dsimp [q]; positivity) d
  have score' (w : Walk d) : ∑ j,f (w j)=2*((bits d w).card:ℝ)-d := by
    have h := congrArg (fun n : ℤ => (n:ℝ)) (score_eq w)
    simpa [score,step,f,bits,apply_ite] using h
  have law := count_reindex (bits d) absEvent
  have scale : q*d=(H:ℝ)^8 := div_mul_cancel₀ _ dpos.ne'
  simp_rw [score',scale] at tail
  change (((univ.filter fun w => absEvent (bits d w)).card:ℝ)) ≤ _ at tail
  rw [law,←count_reindex e absEvent] at tail
  simp only [symm] at tail
  have split : (univ.filter fun p : Positive (Fin d) × Bool => H^8 < margin p.1.val).card =
      (univ.filter fun s : Positive (Fin d) => H^8 < margin s.val).card*2 := by
    have eq : (univ.filter fun p : Positive (Fin d) × Bool => H^8 < margin p.1.val)=
        (univ.filter fun s => H^8 < margin s.val) ×ˢ (univ : Finset Bool) := by ext p; simp
    rw [eq,card_product]; simp
  have size := (Fintype.card_congr (bits d)).trans (Fintype.card_congr e).symm
  rw [split,show Fintype.card (Fin d → Bool)=Fintype.card (Positive (Fin d))*2 by simpa only [Fintype.card_prod,Fintype.card_bool] using size] at tail
  push_cast at tail
  have ds : (d:ℝ)≤3*(H:ℝ)^14 := by
    dsimp [d,dim]; push_cast; have z : (1:ℝ)≤(H:ℝ)^14 := one_le_pow₀ (by exact_mod_cast hp) ; linarith
  have lower : (H:ℝ)^2/6 ≤ q^2*d/2 := by
    dsimp [q]; rw [div_pow]; field_simp
    linarith only [ds]
  have E := exp_le_exp.mpr (neg_le_neg lower)
  rw [neg_div] at ⊢
  change _ ≤ (Fintype.card (Positive (Fin d)):ℝ)*_ 
  nlinarith only [tail,mul_le_mul_of_nonneg_left E (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Positive (Fin d))))]
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real MajorityFlip
noncomputable section
attribute [local instance] Classical.propDecidable
variable {h H : ℕ}

private abbrev Weight (d : ℕ) := {k : Fin (d+1) // d < 2*k.val}

private def layers {A B : Type} [Fintype A] : (Positive A × (A ↪ B)) ≃
    (Σ k : Weight (Fintype.card A), Layer A k.val.val × (A ↪ B)) where
  toFun x := ⟨⟨⟨x.1.val.card, Nat.lt_succ_of_le x.1.val.card_le_univ⟩,x.1.property⟩,⟨x.1.val,rfl⟩,x.2⟩
  invFun y := (⟨y.2.1.val,by rw [y.2.1.property]; exact y.1.property⟩,y.2.2)
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨⟨k,hk⟩,hp⟩,⟨S,hS⟩,l⟩; change S.card=k at hS; subst k; rfl

def smallBad (σ : Seed h H) (a b : Fin (2^h)) (S : Finset (Coord H)) (l : Coord H ↪ Label H) : Prop :=
  margin S ≤ H^8 ∧ (shift H:ℝ)/2 < |signedSum (marked σ a b) (picked S l (margin S))|

theorem mixed_displacement_tail (σ : Seed h H) (good : IsGood σ) (a b : Fin (2^h))
    (ne : a≠b) (big : h+64≤H) :
    (Fintype.card {x : Positive (Coord H) × (Coord H ↪ Label H) // smallBad σ a b x.1.val x.2}:ℝ) ≤
      Fintype.card (Positive (Coord H) × (Coord H ↪ Label H)) * (2*exp (-((H:ℝ)^2)/18)) := by
  classical
  let A := Coord H
  let B := Label H
  let D := Fintype.card A
  let X (k : Weight D) := Layer A k.val.val × (A ↪ B)
  let test (k : Weight D) (x : X k) := smallBad σ a b x.1.val x.2
  let src := Positive A × (A ↪ B)
  let e : src ≃ Σ k, X k := layers
  let g : {x : src // smallBad σ a b x.1.val x.2} ≃ Σ k, {x : X k // test k x} := {
    toFun := fun x => ⟨(e x.val).1, (e x.val).2,x.property⟩
    invFun := fun y => ⟨e.symm ⟨y.1,y.2.val⟩,y.2.property⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨⟨k,hk⟩,hp⟩,⟨⟨⟨S,hS⟩,l⟩,hs⟩⟩; change S.card=k at hS; subst k; rfl }
  let eps := 2*exp (-((H:ℝ)^2)/18)
  have localBound (k : Weight D) : (Fintype.card {x : X k // test k x}:ℝ) ≤ (Fintype.card (X k):ℝ)*eps := by
    let F := 2*k.val.val-D
    have same (x : X k) : margin x.1.val=F := by simp only [margin,x.1.property]; rfl
    have bound := k.val.isLt
    have dd : D=dim H := Fintype.card_fin _
    rw [Fintype.card_subtype]
    simp only [test,smallBad,same]
    by_cases cap : F≤H^8
    · simp only [cap,true_and]
      exact picked_displacement_tail σ good a b ne k.val.val F (by dsimp [F]; omega)
        (by omega) cap big
    · simp only [cap,false_and,filter_false,card_empty,Nat.cast_zero]; dsimp [eps]; positivity
  change (Fintype.card {x : src // smallBad σ a b x.1.val x.2}:ℝ) ≤ (Fintype.card src:ℝ)*eps
  rw [Fintype.card_congr g,Fintype.card_congr e,Fintype.card_sigma,Fintype.card_sigma]
  push_cast
  rw [sum_mul]; exact sum_le_sum fun k _ => localBound k
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section

section
namespace ITPIRPreproc.MatchVec.Supplement
open Finset Real MajorityPair
noncomputable section
namespace ReportBound
private def encode {d : ℕ} (v : Fin d → ℤˣ) (b : ℤˣ) : (Fin d → ℤˣ) ≃ Walk d where
  toFun r j := decide (r j=b*v j)
  invFun w j := if w j then b*v j else -(b*v j)
  left_inv r := by
    funext j
    rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;> rcases Int.units_eq_one_or (r j) with hr|hr <;> simp [hb,hv,hr]
  right_inv w := by
    funext j; cases hw : w j <;> rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;> simp [hw,hb,hv]

private theorem score_encode {d : ℕ} (v r : Fin d → ℤˣ) (b : ℤˣ) :
    score (encode v b r) = (b:ℤ)*ip r v := by
  unfold score ip; rw [mul_sum]; apply sum_congr rfl; intro j _
  rcases Int.units_eq_one_or b with hb|hb <;> rcases Int.units_eq_one_or (v j) with hv|hv <;> rcases Int.units_eq_one_or (r j) with hr|hr <;> simp [step,encode,hb,hv,hr]

/-- Fraction of sign blocks that cause a fixed column sign to be reported. -/
theorem one_block {d : ℕ} (hd : 0<d) (v : Fin d → ℤˣ) (b : ℤˣ) (D : ℕ) :
    ((univ.filter fun r : Fin d → ℤˣ => -(D:ℤ) ≤ (b:ℤ)*ip r v).card:ℝ) / (2:ℝ)^d ≤
      1/2+(D+1:ℝ)*sqrt (2/(d:ℝ)) := by
  classical
  let P (w : Walk d) := 0 < score w
  let N (w : Walk d) := score w < 0
  let neg : Walk d ≃ Walk d := {toFun := fun w j => !(w j),invFun := fun w j => !(w j),
                                left_inv := by intro w; funext j; simp, right_inv := by intro w; funext j; simp}
  have flip (w : Walk d) : score (neg w) = -score w := by
    unfold score; rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; cases hw : w j <;> simp [step,neg,hw]
  let a := univ.filter P
  let n := univ.filter N
  have eq : a.card=n.card := by
    have h := count_reindex neg N
    simpa [N,P,n,a,flip] using h
  have dis : Disjoint a n := by
    apply disjoint_left.mpr; intro w ha hn; have p := (mem_filter.mp ha).2; have z := (mem_filter.mp hn).2
    change 0 < score w at p; change score w < 0 at z; omega
  have half : 2*a.card≤2^d := by
    have h := (a ∪ n).card_le_univ
    rw [card_union_of_disjoint dis,←eq] at h
    simpa [two_mul,Walk] using h
  let band := univ.filter fun w : Walk d => -(D:ℤ)-1<score w ∧ score w≤0
  have small : band.card ≤ (D+1)*d.choose (d/2) := by
    have z := band_count (@score d) _ (walk_atom_count d) 0 ((D+1:ℕ):ℤ)
    rw [Int.natAbs_natCast,abs_of_nonneg (Int.natCast_nonneg (D+1)),abs_zero,zero_sub] at z
    have eq : -((D+1:ℕ):ℤ) = -(D:ℤ)-1 := by omega
    rw [eq] at z; exact z
  have sub : (univ.filter fun w : Walk d => -(D:ℤ) ≤ score w) ⊆ a ∪ band := by
    intro w hw; obtain ⟨_,h⟩ := mem_filter.mp hw
    by_cases pos : 0 < score w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,pos⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)
  have cnt := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left small _))
  have law := count_reindex (encode v b) (fun w => -(D:ℤ) ≤ score w)
  simp only [score_encode] at law
  rw [law,div_le_iff₀ (by positivity)]
  have halfR : 2*(a.card:ℝ)≤(2:ℝ)^d := by exact_mod_cast half
  have cR : ((univ.filter fun w : Walk d => -(D:ℤ) ≤ score w).card:ℝ) ≤ a.card+(D+1:ℝ)*d.choose (d/2) := by exact_mod_cast cnt
  have mass := (div_le_iff₀ (by positivity)).mp (binomial_atom hd (d/2))
  nlinarith only [halfR,cR,mul_le_mul_of_nonneg_left mass (show 0≤(D+1:ℝ) by positivity)]
end ReportBound
end
end ITPIRPreproc.MatchVec.Supplement

end

section
namespace ITPIRPreproc.MatchVec.Supplement.ReportBound
open Finset Real
noncomputable section
variable {h H : ℕ}
private def rho (H : ℕ) : ℝ := 1/2+((H:ℝ)^5+1)*sqrt (2/(dim H:ℝ))

private theorem position_count (σ : Seed h H) (p : MPos h) (Hpos : 0<H) :
    ((univ.filter fun q : Key h H => Reported σ q p).card:ℝ) ≤
      (Fintype.card (Key h H):ℝ)*(rho H)^h := by
  classical
  let T (t : Fin h) := {r : Fin (dim H) → ℤˣ // -shift H ≤ (p.2 t:ℤ)*ip r (rowVec σ p.1)}
  let e : {q : Key h H // Reported σ q p} ≃ ∀ t,T t := {
    toFun := fun q t => ⟨q.val t,q.property t⟩
    invFun := fun f => ⟨fun t => (f t).val,fun t => (f t).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have num := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_pi] at num
  rw [num,Nat.cast_prod]
  have each (t : Fin h) : (Fintype.card (T t):ℝ) ≤ (2:ℝ)^dim H*rho H := by
    have z := (div_le_iff₀ (by positivity)).mp (one_block (d:=dim H) (by unfold dim; omega) (rowVec σ p.1) (p.2 t) (H^5))
    simpa [T,Fintype.card_subtype,shift,rho,mul_comm] using z
  calc
    _ ≤ ∏ _t : Fin h,(2:ℝ)^dim H*rho H := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun t _ => each t)
    _ = _ := by simp [Key, mul_pow,Fintype.card_units_int]

private theorem loss (h H : ℕ) (big : h+64≤H) : (2*rho H)^h ≤ 2 := by
  have hi : (64:ℝ) ≤ H := by exact_mod_cast (show 64≤H by omega)
  have hp : (0:ℝ)<H := by linarith
  have hh : (h:ℝ)≤H := by exact_mod_cast (show h≤H by omega)
  have dpos : 0<(dim H:ℝ) := by unfold dim; positivity
  have root : sqrt (2/(dim H:ℝ)) ≤ 1/(H:ℝ)^7 := by
    apply (Real.sqrt_le_iff).mpr; refine ⟨by positivity,?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ dpos (by positivity)]
    unfold dim; push_cast; ring_nf; linarith
  let x := 4/(H:ℝ)^2
  have bd : 2*rho H ≤ 1+x := by
    unfold rho; dsimp [x]
    have p := mul_le_mul_of_nonneg_left root (show 0≤(H:ℝ)^5+1 by positivity)
    have t : ((H:ℝ)^5+1)*(1/(H:ℝ)^7) ≤ 2/(H:ℝ)^2 := by
      rw [← mul_div_assoc,mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have sq : (H:ℝ)^2 ≤ (H:ℝ)^7 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith only [sq]
    have z := p.trans t; simp only [div_eq_mul_inv] at z ⊢; linarith only [z]
  have hx : (h:ℝ)*x ≤ 1/2 := by
    dsimp [x]; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) hp.le]
  calc
    _ ≤ (exp x)^h := pow_le_pow_left₀ (by unfold rho; positivity) (bd.trans (by linarith [Real.add_one_le_exp x])) _
    _ = exp ((h:ℝ)*x) := (Real.exp_nat_mul x h).symm
    _ ≤ exp (log 2) := Real.exp_le_exp.mpr (hx.trans (by linarith [Real.log_two_gt_d9]))
    _ = 2 := Real.exp_log (by norm_num)

private theorem count_list {A K : Type} [Fintype K] (L : List A) (P : K → A → Prop)
    [∀ k,DecidablePred (P k)] (b : ℝ)
    (bound : ∀ a, ((univ.filter fun k => P k a).card:ℝ) ≤ b) :
    (∑ k : K, ((L.filter fun a => decide (P k a)).length:ℝ)) ≤ L.length*b := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    have per (k : K) : (((a::L).filter fun a => decide (P k a)).length:ℝ) =
        (if P k a then 1 else 0) + ((L.filter fun a => decide (P k a)).length:ℝ) := by
      by_cases h : P k a <;> simp [h,add_comm]
    simp_rw [per]; rw [sum_add_distrib,Finset.sum_boole]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [bound a]

theorem expected_length (σ : Seed h H) (big : h+64≤H) :
    (∑ q : Key h H, ((enumReported σ q).length:ℝ)) ≤
      (Fintype.card (Key h H):ℝ)*(2*2^h) := by
  classical
  let L := (List.finRange (2^h)).flatMap (fun a => (colList h).map fun b => ((a,b):MPos h))
  have repr (q : Key h H) : enumReported σ q=L.filter (fun p => decide (Reported σ q p)) := by
    simp [enumReported,L,List.filter_flatMap,List.filter_map,Function.comp_def]
  have len : L.length=(2^h)^2 := by simp [L,colList,List.length_flatMap,pow_two]
  have cnt := count_list L (Reported σ) _ (fun a => position_count σ a (by omega))
  simp_rw [repr]; rw [len] at cnt
  apply cnt.trans
  push_cast
  have z := mul_le_mul_of_nonneg_left (loss h H big) (show 0 ≤ (Fintype.card (Key h H):ℝ)*2^h by positivity)
  rw [mul_pow] at z
  nlinarith only [z]

end
end ITPIRPreproc.MatchVec.Supplement.ReportBound

end

section
namespace ITPIRPreproc.MatchVec.Supplement.ReportBound
open Finset
noncomputable section

/-- With a uniform query key, the official answer length cap is exceeded with probability ≤ 1/4. -/
theorem uniform_overflow {h H : ℕ} (σ : Seed h H) (big : h+64≤H) :
    ((univ.filter fun q : Key h H => 8*2^h < (enumReported σ q).length).card:ℝ) /
      Fintype.card (Key h H) ≤ 1/4 := by
  classical
  let A := univ.filter fun q : Key h H => 8*2^h < (enumReported σ q).length
  let m := (2:ℝ)^h
  have point (q : Key h H) : (if q∈A then (1:ℝ) else 0)*(8*m) ≤ (enumReported σ q).length := by
    by_cases hq : q∈A
    · simp only [hq,if_true,one_mul]; dsimp [m]; exact_mod_cast (mem_filter.mp hq).2.le
    · simp [hq]
  have total := Finset.sum_le_sum (s:=univ) (fun q _ => point q)
  rw [←Finset.sum_mul,Finset.sum_boole] at total
  have upper := expected_length σ big
  have ineq : (A.card:ℝ)*(8*m) ≤ (Fintype.card (Key h H):ℝ)*(2*m) := by
    simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using total.trans upper
  apply (div_le_iff₀ (show 0<(Fintype.card (Key h H):ℝ) by exact_mod_cast Fintype.card_pos)).mpr
  apply (mul_le_mul_iff_of_pos_right (show 0 < m by dsimp [m]; positivity)).mp
  nlinarith only [ineq]
end
end ITPIRPreproc.MatchVec.Supplement.ReportBound

end

end

section
namespace ITPIRPreproc.MatchVec.Supplement.ReportBound
open Finset
open scoped ENNReal
noncomputable section

private theorem project {K : Type} [Fintype K] (p : PMF (K×Bool)) (E : Finset K) :
    p.toOuterMeasure {x | x.1∈E} = ∑ q ∈ E, p.toOuterMeasure {x | x.1=q} := by
  classical
  simp only [PMF.toOuterMeasure_apply_fintype]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro x _
  by_cases hx : x.1 ∈ E <;> simp [Set.indicator,eq_comm,hx,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem actual_overflow {h H : ℕ} (hh : 3≤h) (big : h+64≤H) (σ : Seed h H) (i : MPos h) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
      {p | 8*2^h < (enumReported σ p.1).length}) ≤ 1/4 := by
  classical
  let E := univ.filter fun q : Key h H => 8*2^h < (enumReported σ q).length
  have prob := (claim_7_4_2 h H hh big σ).1 i
  have evt : {p : Key h H × Bool | 8*2^h < (enumReported σ p.1).length} = {p | p.1 ∈ E} := by ext; simp [E]
  rw [evt]
  simp_rw [project _ E]
  unfold avgOver at prob ⊢
  rw [Finset.sum_comm,Finset.mul_sum]
  simp_rw [prob]
  simp only [sum_const,nsmul_eq_mul]
  have realBound := uniform_overflow σ big
  have fin : (Fintype.card (Key h H):ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,div_eq_mul_inv] using realBound

end
end ITPIRPreproc.MatchVec.Supplement.ReportBound

end

section
namespace ITPIRPreproc.MatchVec.Supplement
open Finset
noncomputable section
namespace CoverageMargin

theorem col_complete {h : ℕ} (b : Fin h → ℤˣ) : b ∈ colList h := by
  let f (c : Fin (2^h)) (j : Fin h) : ℤˣ := if c.val.testBit (h-1-j.val) then 1 else -1
  have inj : Function.Injective f := by
    intro c c' eq; apply Fin.ext; apply Nat.eq_of_testBit_eq
    intro k; by_cases small : k<h
    · let j : Fin h := ⟨h-1-k,by omega⟩
      have e := congrFun eq j
      have rev : h-1-j.val=k := by dsimp [j]; omega
      simp only [f,rev] at e
      cases hk : c.val.testBit k <;> cases hk' : c'.val.testBit k <;> simp_all
    · have power : 2^h ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (c.isLt.trans_le power),Nat.testBit_lt_two_pow (c'.isLt.trans_le power)]
  have sur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [Fintype.card_units_int]⟩).2
  obtain ⟨c,hc⟩ := sur b; exact List.mem_map.mpr ⟨c,by simp,hc⟩

theorem enumerated {h H : ℕ} (σ : Seed h H) (Q : Key h H) (a : Fin (2^h)) (b : Fin h → ℤˣ) :
    (a,b) ∈ enumReported σ Q ↔ Reported σ Q (a,b) := by
  simp [enumReported,col_complete]

/-- Bounding every off-target block displacement by Δ suffices for coverage,
because the column selected by the original key begins on its positive side. -/
theorem covers_other_rows {h H : ℕ} (σ : Seed h H) (R Q : Key h H) (i : MPos h)
    (honest : majSel σ R i)
    (stable : ∀ a : Fin (2^h),a ≠ i.1 → ∀ t : Fin h,
      |ip (Q t) (rowVec σ a)-ip (R t) (rowVec σ a)| ≤ shift H) :
    ∀ a : Fin (2^h),(a,selCol σ R a)≠i → (a,selCol σ R a)∈enumReported σ Q := by
  intro a ne
  have other : a≠i.1 := fun eq => ne (Prod.ext eq (eq ▸ honest))
  apply (enumerated ..).mpr; intro t
  have d := abs_le.mp (stable a other t)
  simp only [selCol,Prod.snd,Prod.fst]
  split_ifs <;> simp <;> omega

end CoverageMargin
end
end ITPIRPreproc.MatchVec.Supplement

end

section

namespace ITPIRPreproc.MatchVec.Supplement
open scoped ENNReal
noncomputable section

/-- The answer fits the cap and covers each selected position other than
the target. These conditions depend only on keys and the query flag. -/
def AnswerCovers {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H) (p : Key h H × Bool) : Prop :=
  p.2=true ∧ (enumReported σ p.1).length ≤ 8*2^h ∧
    ∀ a : Fin (2^h), (a,selCol σ R a) ≠ i → (a,selCol σ R a) ∈ enumReported σ p.1

private theorem present {A : Type} [BEq A] [LawfulBEq A] (D : A → Bool) (k : A) (L : List A) :
    (List.lookup k (L.zip (L.map D))).isSome ↔ k∈L := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    by_cases eq : k=a
    · subst a; simp
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,eq,ih]

theorem decoder_emits_iff {h H : ℕ} (σ : Seed h H) (D : MDB h) (i : MPos h) (R : Key h H)
    (p : Key h H × Bool) : (majOutcome σ D i R p).isSome ↔ AnswerCovers σ i R p := by
  rcases p with ⟨Q,u⟩
  cases u with
  | false => simp [majOutcome,majDecode,AnswerCovers]
  | true =>
    let L := enumReported σ Q
    let pay (p : MPos h) := D p.1 p.2
    let pos (a : Fin (2^h)) : MPos h := (a,selCol σ R a)
    let others := (List.finRange (2^h)).filterMap (fun a => if pos a=i then none else some (pos a))
    by_cases large : 8*2^h<L.length
    · simp [majOutcome,majAnswer,majDecode,AnswerCovers,show 8*2^h<(enumReported σ Q).length from large,
        show ¬(enumReported σ Q).length≤8*2^h from Nat.not_le.mpr large]
    · have ans : majAnswer σ D Q=some (L.map pay) := if_neg large
      change (majDecode σ i R (majHint σ D R) Q true (majAnswer σ D Q)).isSome ↔ _
      rw [ans]
      change (if (others.map (fun p => List.lookup p (L.zip (L.map pay)))).all Option.isSome then
        some _ else (none : Option Bool)).isSome ↔ _
      have all : (others.map (fun p => List.lookup p (L.zip (L.map pay)))).all Option.isSome ↔
          ∀ a : Fin (2^h),pos a≠i → pos a∈L := by
        rw [List.all_eq_true]
        constructor
        · intro ok a h
          apply (present pay (pos a) L).mp
          apply ok
          exact List.mem_map.mpr ⟨pos a,List.mem_filterMap.mpr ⟨a,by simp,by simp [h]⟩,rfl⟩
        · intro ok q hq
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
          obtain ⟨a,_,hp'⟩ := List.mem_filterMap.mp hp
          by_cases h : pos a=i
          · simp [h] at hp'
          · simp [h] at hp'; subst p
            exact (present pay _ L).mpr (ok a h)
      simp only [AnswerCovers,Prod.snd,Prod.fst,true_and,show (enumReported σ Q).length≤8*2^h from Nat.le_of_not_gt large]
      split_ifs with ok
      · simpa [pos,L] using all.mp ok
      · simpa [pos,L] using (not_congr all).mp ok

theorem success_iff_coverage {h H : ℕ} (σ : Seed h H) (D : MDB h) (i : MPos h) (R : Key h H)
    (hr : majSel σ R i) (p : Key h H × Bool) :
    majOutcome σ D i R p=some (D i.1 i.2) ↔ AnswerCovers σ i R p := by
  rw [← decoder_emits_iff σ D i R p]
  rcases Decoder.pointwise σ D i R hr p with h|h <;> simp [h]

/-- Claim 7.4.3 reduced to the database-independent coverage probability. -/
theorem claim_7_4_3_of_coverage (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) (σ : Seed h H)
    (D : MDB h) (i : MPos h)
    (coverage : IsGood σ → 5 / 8 ≤ avgOver (majCompat σ i)
      (fun R => (majQuery σ i R).toOuterMeasure {p | AnswerCovers σ i R p})) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}) = 1 ∧
    (IsGood σ → 5 / 8 ≤ avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2)})) := by
  refine ⟨majority_decoder_sound σ D i,fun good => (coverage good).trans_eq ?_⟩
  unfold avgOver
  congr 1
  apply Finset.sum_congr rfl
  intro R hR
  apply congrArg (fun S : Set (Key h H × Bool) => (majQuery σ i R).toOuterMeasure S)
  exact Set.ext (fun p => (success_iff_coverage σ D i R (Finset.mem_filter.mp hR).2 p).symm)

end
end ITPIRPreproc.MatchVec.Supplement
namespace ITPIRPreproc.MatchVec.Supplement
open Finset MeasureTheory
open scoped ENNReal
noncomputable section
def Unstable {h H : ℕ} (σ : Seed h H) (i : MPos h) (R : Key h H) (p : Key h H × Bool) :=
  p.2=true ∧ ∃ a : Fin (2^h),a≠i.1 ∧ ∃ t : Fin h,
    shift H < |ip (p.1 t) (rowVec σ a)-ip (R t) (rowVec σ a)|

theorem recovery_of_stability {h H : ℕ} (hh : 3≤h) (big : h+64≤H)
    (σ : Seed h H) (D : MDB h) (i : MPos h)
    (unstable : IsGood σ → avgOver (majCompat σ i) (fun R =>
      (majQuery σ i R).toOuterMeasure {p | Unstable σ i R p}) ≤ 1/16) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}) = 1 ∧
    (IsGood σ → 5 / 8 ≤ avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2)})) := by
  classical
  apply claim_7_4_3_of_coverage h H hh big σ D i
  intro good
  let S := majCompat σ i
  let u := majQuery σ i
  let C (R : Key h H) : Set (Key h H × Bool) := {p | AnswerCovers σ i R p}
  let F : Set (Key h H × Bool) := {p | p.2=false}
  let O : Set (Key h H × Bool) := {p | 8*2^h < (enumReported σ p.1).length}
  let U (R : Key h H) : Set (Key h H × Bool) := {p | Unstable σ i R p}
  have partition (R : Key h H) (hr : R∈S) : C R ∪ F ∪ O ∪ U R=Set.univ := by
    apply Set.eq_univ_of_forall; intro p
    by_cases fail : p.2=false
    · exact Or.inl (Or.inl (Or.inr fail))
    by_cases capExceeded : p∈O
    · exact Or.inl (Or.inr capExceeded)
    by_cases bad : p∈U R
    · exact Or.inr bad
    have ok : p.2=true := by cases hz : p.2 <;> simp_all
    refine Or.inl (Or.inl (Or.inl ⟨ok,le_of_not_gt capExceeded,?_⟩))
    apply CoverageMargin.covers_other_rows σ R p.1 i (mem_filter.mp hr).2
    intro a ha t; apply le_of_not_gt; intro ht; exact bad ⟨ok,a,ha,t,ht⟩
  let μ (R : Key h H) := (u R).toOuterMeasure
  have part (R : Key h H) (hr : R∈S) : 1 ≤ μ R (C R)+μ R F+μ R O+μ R (U R) := by
    have one : μ R Set.univ=1 := by rw [show μ R=(u R).toOuterMeasure from rfl, PMF.toOuterMeasure_apply,Set.indicator_univ]; exact (u R).tsum_coe
    rw [←one,←partition R hr]
    calc
      _ ≤ _ := measure_union_le (μ:=μ R) _ _
      _ ≤ (μ R (C R ∪ F) + μ R O) + μ R (U R) := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
  have total := mul_le_mul_of_nonneg_left (Finset.sum_le_sum part) (show 0≤((S.card:ℝ≥0∞)⁻¹) from bot_le)
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,mul_add] at total
  have ne : (S.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Decoder.compatible_exists σ i).card_pos.ne'
  rw [ENNReal.inv_mul_cancel ne (by simp)] at total
  change 1 ≤ avgOver S (fun R => μ R (C R))+avgOver S (fun R => μ R F)+avgOver S (fun R => μ R O)+avgOver S (fun R => μ R (U R)) at total
  obtain ⟨pf,pb,pv⟩ := (claim_7_4_2 h H hh big σ).2.2
  have f : avgOver S (fun R => μ R F) ≤ 1/16 := by
    unfold avgOver; rw [Finset.sum_congr rfl (pv i)]
    simp only [sum_const,nsmul_eq_mul,←mul_assoc]
    change (S.card:ℝ≥0∞)⁻¹*S.card*pf ≤ _
    rw [ENNReal.inv_mul_cancel ne (by simp),one_mul]; exact pb
  have o := ReportBound.actual_overflow hh big σ i
  have z := unstable good
  change 5/8 ≤ avgOver S (fun R => μ R (C R))
  apply ENNReal.le_of_add_le_add_right (a:=(3/8:ℝ≥0∞)) (by finiteness)
  calc
    _ = 1 := by
                apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
                norm_num [ENNReal.toReal_div]
    _ ≤ _ := total
    _ ≤ avgOver S (fun R => μ R (C R)) + 1/16 + 1/4 + 1/16 :=
      add_le_add (add_le_add (add_le_add_right f _) o) z
    _ = _ := by
                rw [add_assoc,add_assoc]; congr 1; apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
                norm_num [ENNReal.toReal_div]
end
end ITPIRPreproc.MatchVec.Supplement

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real MajorityFlip
noncomputable section
attribute [local instance] Classical.propDecidable
variable {h H : ℕ}

def blockFailure (σ : Seed h H) (i : MPos h) (w : Fin h → Sample (Coord H) (Label H)) : Prop :=
  (∃ t, H^8 < margin (w t).1.val) ∨
  (∃ at' : {a : Fin (2^h) // a≠i.1} × Fin h,
    smallBad σ i.1 at'.1.val (w at'.2).1.val (w at'.2).2.1)

theorem unstable_implies_blockFailure (σ : Seed h H) (i : MPos h) (x : GoodInputs σ i)
    (unstable : Unstable σ i x.val.1.val (queryMap σ i x.val.1.val x.val.2)) :
    blockFailure σ i (inputEquiv σ i x).1 := by
  classical
  let w := (inputEquiv σ i x).1
  let c := x.val.2
  let R := x.val.1.val
  have nc : ¬ Collision c := x.property
  obtain ⟨_,a,ha,t,hit⟩ := unstable
  change shift H < |ip ((queryMap σ i R c).1 t) (rowVec σ a)-ip (R t) (rowVec σ a)| at hit
  by_cases flip : c.1 t
  · simp only [queryMap,if_neg nc,flip,if_true] at hit
    by_cases cap : margin (w t).1.val ≤ H^8
    · right; refine ⟨(⟨a,ha⟩,t),cap,?_⟩
      have labels : Function.Injective (c.2.1 t) := (w t).2.1.injective
      have sets := picked_official σ i R c.2.1 t labels
      rw [support_margin] at sets
      have same (n : ℕ) : (2*(n:ℤ)-dim H).toNat = 2*n-dim H := by omega
      simp only [same] at sets
      change changed σ i R c.2.1 t = picked (w t).1.val (w t).2.1 (2*(w t).1.val.card-dim H) at sets
      have z : margin (w t).1.val=2*(w t).1.val.card-dim H := by simp [margin,Coord]
      rw [displacement,abs_mul] at hit
      have sign : |-2*(i.2 t:ℤ)|=2 := by rcases Int.units_eq_one_or (i.2 t) with hh|hh <;> norm_num [hh]
      rw [sign] at hit
      change (shift H:ℝ)/2 < |signedSum (marked σ i.1 a) (picked (w t).1.val (w t).2.1 (margin (w t).1.val))|
      rw [z,←sets,marked_score]
      have bound : (shift H:ℝ) < 2*|∑ j ∈ changed σ i R c.2.1 t,((rowVec σ i.1 j:ℤ):ℝ)*((rowVec σ a j:ℤ):ℝ)| := by exact_mod_cast hit
      linarith only [bound]
    · exact Or.inl ⟨t,lt_of_not_ge cap⟩
  · have nonneg : (0:ℤ) ≤ shift H := by unfold shift; positivity
    simp only [queryMap,if_neg nc,if_neg flip,sub_self,abs_zero] at hit
    omega
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem lift_prod_event (P : A → Prop) [DecidablePred P] (u : ℝ)
    (bound : ((univ.filter P).card:ℝ) ≤ Fintype.card A*u) :
    ((univ.filter fun x : A × B => P x.1).card:ℝ) ≤ Fintype.card (A × B)*u := by
  classical
  have eq : (univ.filter fun x : A × B => P x.1)=(univ.filter P) ×ˢ (univ : Finset B) := by ext p; simp
  rw [eq,card_product,card_univ,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) (Fintype.card B))]

theorem lift_coordinate [DecidableEq I] (t : I) (P : A → Prop) [DecidablePred P] (u : ℝ)
    (bound : ((univ.filter P).card:ℝ) ≤ Fintype.card A*u) :
    ((univ.filter fun w : I → A => P (w t)).card:ℝ) ≤ Fintype.card (I → A)*u := by
  classical
  let e := Equiv.funSplitAt t A
  have cnt := MajorityPair.count_reindex e (fun p => P p.1)
  rw [show (univ.filter fun w : I → A => P (w t)).card = _ from cnt,Fintype.card_congr e]
  exact lift_prod_event P u bound

theorem union_count (P : I → A → Prop) [∀ i, DecidablePred (P i)] :
    (univ.filter fun x => ∃ i, P i x).card ≤ ∑ i,(univ.filter (P i)).card := by
  classical
  have eq : (univ.filter fun x => ∃ i, P i x)=univ.biUnion (fun i => univ.filter (P i)) := by ext; simp
  rw [eq]; apply card_biUnion_le
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset Real MajorityFlip
noncomputable section
attribute [local instance] Classical.propDecidable
variable {h H : ℕ}

set_option maxHeartbeats 1200000 in
theorem blockFailure_bound (σ : Seed h H) (i : MPos h) (good : IsGood σ) (big : h+64≤H) :
    (Fintype.card {w : Fin h → Sample (Coord H) (Label H) // blockFailure σ i w}:ℝ) ≤
      Fintype.card (Fin h → Sample (Coord H) (Label H))*(1/16:ℝ) := by
  classical
  let S := Sample (Coord H) (Label H)
  let W := Fin h → S
  let J := {a : Fin (2^h) // a≠i.1} × Fin h
  let u := 2*exp (-((H:ℝ)^2)/6)
  let v := 2*exp (-((H:ℝ)^2)/18)
  let large (t : Fin h) (w : W) := H^8 < margin (w t).1.val
  let bad (j : J) (w : W) := smallBad σ i.1 j.1.val (w j.2).1.val (w j.2).2.1
  have one (t : Fin h) : ((univ.filter (large t)).card:ℝ) ≤ Fintype.card W*u := by
    apply lift_coordinate t (fun x : S => H^8 < margin x.1.val)
    exact lift_prod_event (B:=(Coord H ↪ Label H) × Bool) (fun x : Positive (Coord H) => H^8 < margin x.val) u (margin_tail H (by omega))
  have two (j : J) : ((univ.filter (bad j)).card:ℝ) ≤ Fintype.card W*v := by
    apply lift_coordinate j.2 (fun x : S => smallBad σ i.1 j.1.val x.1.val x.2.1)
    let e := (Equiv.prodAssoc (Positive (Coord H)) (Coord H ↪ Label H) Bool).symm
    let p (x : (Positive (Coord H) × (Coord H ↪ Label H)) × Bool) := smallBad σ i.1 j.1.val x.1.1.val x.1.2
    have cnt := MajorityPair.count_reindex e p
    rw [show (univ.filter fun x : S => smallBad σ i.1 j.1.val x.1.val x.2.1).card = _ from cnt,Fintype.card_congr e]
    apply lift_prod_event (B:=Bool) (fun x : Positive (Coord H) × (Coord H ↪ Label H) => smallBad σ i.1 j.1.val x.1.val x.2) v
    simpa only [Fintype.card_subtype] using mixed_displacement_tail σ good i.1 j.1.val (Ne.symm j.1.property) big
  let LEv := univ.filter fun w : W => ∃t,large t w
  let MEv := univ.filter fun w : W => ∃j,bad j w
  have combine {I : Type} [Fintype I] (P : I → W → Prop) [∀ i,DecidablePred (P i)]
      (E : Finset W) (event : ∀ w, w∈E ↔ ∃ j, P j w)
      (n : ℝ) (bnd : ∀ j,((univ.filter (P j)).card:ℝ)≤n) :
      (E.card:ℝ)≤Fintype.card I*n := by
    have ee : E = univ.filter fun w => ∃ j,P j w := by ext w; simp [event]
    rw [ee]
    have cast : ((univ.filter fun w => ∃j,P j w).card:ℝ) ≤ ∑ j,((univ.filter (P j)).card:ℝ) := by exact_mod_cast union_count P
    exact cast.trans (by simpa using sum_le_sum (s:=univ) (fun j _ => bnd j))
  have L := combine large LEv (by intro w; simp [LEv]) _ one
  have M := combine bad MEv (by intro w; simp [MEv]) _ two
  have eq : (univ.filter fun w : W => blockFailure σ i w)= LEv ∪ MEv := by ext; simp [blockFailure,bad,large,J,LEv,MEv]
  have both := card_union_le LEv MEv
  have cardJ : (Fintype.card J:ℝ)=((2:ℝ)^h-1)*h := by
    have sub : Fintype.card {a : Fin (2^h) // a≠i.1}=2^h-1 := by
      rw [Fintype.card_subtype_compl (fun a => a=i.1),Fintype.card_subtype_eq,Fintype.card_fin]
    have nonzero : 1 ≤ (2:ℕ)^h := Nat.one_le_pow _ _ (by decide)
    simp only [J,Fintype.card_prod,sub,Fintype.card_fin,Nat.cast_mul,Nat.cast_sub nonzero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [Fintype.card_subtype,eq]
  have bothR : ((LEv ∪ MEv).card:ℝ) ≤ (LEv.card:ℝ)+(MEv.card:ℝ) := by exact_mod_cast both
  apply bothR.trans
  conv at L => rhs; lhs; rw [Fintype.card_fin h]
  conv at M => rhs; lhs; rw [cardJ]
  dsimp only [u,v] at L M
  apply (add_le_add L M).trans
  calc
    _ = (Fintype.card W:ℝ) * (2*h*exp (-((H:ℝ)^2)/6)+2*h*((2:ℝ)^h-1)*exp (-((H:ℝ)^2)/18)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (union_budget h H big) (Nat.cast_nonneg _)
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

section
namespace ITPIRPreproc.MatchVec.Supplement.CoverageMargin
open Finset MajorityFlip
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
variable {h H : ℕ} (σ : Seed h H) (i : MPos h)
private abbrev Input := {r : Key h H // majSel σ r i} × Coins h H
private abbrev event (P : Key h H → Key h H × Bool → Prop) (x : Input σ i) := P x.1.val (queryMap σ i x.1.val x.2)

private theorem counting (P : Key h H → Key h H × Bool → Prop) [∀ r,DecidablePred (P r)] :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | P R p}) =
      (↑(majCompat σ i).card:ℝ≥0∞)⁻¹ * (Fintype.card {x : Input σ i // event σ i P x}:ℝ≥0∞) /
      Fintype.card (Coins h H) := by
  classical
  let S := majCompat σ i
  let N (R : Key h H) := Fintype.card {c : Coins h H // P R (queryMap σ i R c)}
  have mass (R : Key h H) : (majQuery σ i R).toOuterMeasure {p | P R p} =
      (N R:ℝ≥0∞) / Fintype.card (Coins h H) := by
    rw [majQuery,PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_uniformOfFintype_apply]; congr 2
    exact Fintype.card_congr (Equiv.refl _)
  have cnt := Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun (r : {r : Key h H // majSel σ r i}) (c : Coins h H) => P r.val (queryMap σ i r.val c)))
  rw [Fintype.card_sigma] at cnt
  have counts : Fintype.card {x : Input σ i // event σ i P x} = ∑ R ∈ S,N R := by
    rw [cnt]
    change (∑ r : {r : Key h H // majSel σ r i},N r.val)=_
    rw [← Finset.sum_attach S N]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun r => (show majSel σ r i ↔ r∈S by simp [S,majCompat]))) _ _ (fun _ => rfl)
  unfold avgOver
  simp_rw [mass]
  rw [counts,Nat.cast_sum]; simp only [div_eq_mul_inv,← Finset.sum_mul,mul_assoc,S]


theorem actual_instability (good : IsGood σ) (big : h+64≤H) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure {p | Unstable σ i R p}) ≤ 1/16 := by
  classical
  let W := Fin h → Sample (Coord H) (Label H)
  let X := Input σ i
  let G := GoodInputs σ i
  let P := Unstable σ i
  let T := {x : X // event σ i P x}
  let U := {x : G // blockFailure σ i (inputEquiv σ i x).1}
  have ok (x : T) : ¬Collision x.val.2 := by
    intro hc
    have flag := x.property.1
    simp [queryMap,hc] at flag
  let injection (x : T) : U := ⟨⟨x.val,ok x⟩,unstable_implies_blockFailure σ i _ x.property⟩
  have sub := Fintype.card_le_of_injective injection (fun x y he => Subtype.ext (congrArg (fun z : U => z.val.val) he))
  let Q (y : W × Key h H) := blockFailure σ i y.1
  have law := MajorityPair.count_reindex (inputEquiv σ i) Q
  have lifted := lift_prod_event (B:=Key h H) (blockFailure σ i) (1/16) (by simpa only [Fintype.card_subtype] using blockFailure_bound σ i good big)
  have ub : (Fintype.card U:ℝ) ≤ Fintype.card G*(1/16:ℝ) := by
    rw [Fintype.card_subtype,show (univ.filter fun x : G => blockFailure σ i (inputEquiv σ i x).1).card=_ from law,
      Fintype.card_congr (inputEquiv σ i)]
    exact lifted
  have gsub : Fintype.card G ≤ Fintype.card X := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have total : Fintype.card X=(majCompat σ i).card*Fintype.card (Coins h H) := by
    simp only [X,Input,Fintype.card_prod,Fintype.card_subtype,majCompat]
  have num : (Fintype.card T:ℝ) ≤ ((majCompat σ i).card:ℝ)*Fintype.card (Coins h H)*(1/16:ℝ) := by
    rw [total] at gsub
    have a : (Fintype.card T:ℝ) ≤ Fintype.card U := by exact_mod_cast sub
    have b : (Fintype.card G:ℝ) ≤ ((majCompat σ i).card:ℝ)*Fintype.card (Coins h H) := by exact_mod_cast gsub
    linarith only [a,b,ub]
  by_cases zero : (majCompat σ i).card=0
  · rw [card_eq_zero.mp zero]; simp [avgOver]
  rw [counting σ i P]
  have pos : (0:ℝ)<(majCompat σ i).card := by exact_mod_cast Nat.pos_of_ne_zero zero
  have cp : (0:ℝ)<Fintype.card (Coins h H) := by exact_mod_cast Fintype.card_pos
  have nz : ((majCompat σ i).card:ℝ≥0∞)≠0 := by exact_mod_cast zero
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  rw [div_le_iff₀ cp,inv_mul_eq_div,div_le_iff₀ pos]
  linarith only [num]
end
end ITPIRPreproc.MatchVec.Supplement.CoverageMargin

end

open ITPIRPreproc.MatchVec ITPIRPreproc.MatchVec.Supplement
open scoped ENNReal
theorem solution (h H : ℕ) (hh : 3 ≤ h) (hH : h + 64 ≤ H) (σ : Seed h H) (D : MDB h)
    (i : MPos h) :
    avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2) ∨ majOutcome σ D i R p = none}) = 1 ∧
    (IsGood σ →
      5 / 8 ≤ avgOver (majCompat σ i) (fun R => (majQuery σ i R).toOuterMeasure
        {p | majOutcome σ D i R p = some (D i.1 i.2)})) :=
  recovery_of_stability hh hH σ D i (fun good => CoverageMargin.actual_instability σ i good hH)
#print axioms solution
