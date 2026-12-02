-- Prove2me | solution 1 for CompetitiveChores.IndivisibleRounding.existence_competitive
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T17:40:50.112498+00:00
-- url     : https://prove2.me/submissions/d03058f7-25e2-4b1a-abf0-ce6e472c8622

import Definitions.hex_de.hex_7b.Def_CompetitiveChores_IndivisibleRounding_Setting
open Finset Set Filter CompetitiveChores.RichFamily CompetitiveChores.IndivisibleRounding
open scoped Topology Pointwise
namespace ChoreExistence
noncomputable section
variable {n m : ℕ}

private abbrev Mat (n m : ℕ) := Fin n → Fin m → ℝ
private abbrev Vec (n : ℕ) := Fin n → ℝ
private def burden (c z : Mat n m) : Vec n := fun i => ∑ j, c i j * z i j
private def prodW (β x : Vec n) : ℝ := ∏ i, x i ^ β i
private def pure (i : Fin n) : Mat n m := fun k _ => if k = i then 1 else 0
private theorem pure_ok (i : Fin n) : IsFeasible (pure i : Mat n m) := by
  constructor
  · intro k j; simp [pure]; split_ifs <;> norm_num
  · intro j; simp [pure]
private def boxTop (c : Mat n m) : Vec n := fun i => ∑ j, c i j
private theorem pure_cost (c : Mat n m) (i k : Fin n) : burden c (pure i) k = if k=i then boxTop c i else 0 := by
  by_cases h : k=i <;> simp [burden,pure,boxTop,h]

private def better (c : Mat n m) : Set (Vec n) := {x | ∃ z, IsFeasible z ∧ ∀ i, burden c z i < x i}
private def attainable (c : Mat n m) : Set (Vec n) := {x | ∃ z, IsFeasible z ∧ burden c z ≤ x}
private theorem open_better (c : Mat n m) : IsOpen (better c) := by
  have eq : better c = ⋃ z : {z : Mat n m // IsFeasible z}, ⋂ i, {x : Vec n | burden c z.val i < x i} := by
    ext x; simp only [better,Set.mem_ofPred_eq,mem_iUnion,mem_iInter,Subtype.exists,exists_prop]
  rw [eq]; apply isOpen_iUnion; intro z; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
private theorem convex_better (c : Mat n m) : Convex ℝ (better c) := by
  intro x hx y hy r s hr hs hrs
  obtain ⟨z,hz,h₁⟩ := hx; obtain ⟨u,hu,h₂⟩ := hy
  let w i j := r*z i j + s*u i j
  have hw : IsFeasible w := by
    refine ⟨fun i j => add_nonneg (mul_nonneg hr (hz.1 i j)) (mul_nonneg hs (hu.1 i j)),fun j => ?_⟩
    simp [w,sum_add_distrib,← mul_sum,hz.2,hu.2,hrs]
  refine ⟨w,hw,fun i => ?_⟩
  have hw' : burden c w i = r * burden c z i + s * burden c u i := by
    simp only [burden,w,mul_add,sum_add_distrib,mul_sum]; congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  rw [hw']; change _ < r*x i+s*y i
  rcases hr.eq_or_lt with e|e
  · subst r; simp_all
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h₁ i) e) (mul_le_mul_of_nonneg_left (h₂ i).le hs)

private theorem compact_alloc : IsCompact {z : Mat n m | IsFeasible z} := by
  let K := Icc (0 : Mat n m) 1
  have eq : {z : Mat n m | IsFeasible z} = K ∩ ⋂ j, {z : Mat n m | ∑ i, z i j = 1} := by
    ext z; simp only [mem_inter_iff,mem_iInter,Set.mem_ofPred_eq,K,Set.mem_Icc]; constructor
    · intro h; exact ⟨⟨h.1,fun i j => (single_le_sum (fun k _ => h.1 k j) (mem_univ i)).trans_eq (h.2 j)⟩,h.2⟩
    · rintro ⟨h,h'⟩; exact ⟨h.1,h'⟩
  rw [eq]; exact isCompact_Icc.inter_right (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
private theorem closed_attainable (c : Mat n m) : IsClosed (attainable c) := by
  have eq : attainable c = (burden c '' {z : Mat n m | IsFeasible z}) + Ici (0 : Vec n) := by
    ext x; constructor
    · rintro ⟨z,hz,h⟩; exact ⟨_,⟨z,hz,rfl⟩,x-burden c z,sub_nonneg.mpr h,by abel⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,r,hr,rfl⟩; exact ⟨z,hz,le_add_of_nonneg_right hr⟩
  rw [eq]; apply IsClosed.add_left_of_isCompact isClosed_Ici; apply compact_alloc.image; unfold burden; fun_prop

private theorem box_of_bad {c : Mat n m} {x : Vec n} (hx : ∀ i, 0 < x i) (h : x ∉ better c) : x ≤ boxTop c := by
  intro i; by_contra! e; apply h; refine ⟨pure i,pure_ok i,fun k => ?_⟩; rw [pure_cost]; split_ifs with he
  · subst k; exact e
  · exact hx k


private def MaxBad (c : Mat n m) (β x : Vec n) : Prop :=
  x ∉ better c ∧ ∀ y : Vec n, 0 ≤ y → y ∉ better c → prodW β y ≤ prodW β x

private theorem max_bad (c : Mat n m) (hc : ∀ i j, 0 < c i j) (β : Vec n) (hβ : ∀ i, 0 < β i)
    (hn : 0 < n) (hm : 0 < m) : ∃ x, (∀ i, 0 < x i) ∧ MaxBad c β x := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  let j₀ : Fin m := ⟨0,hm⟩
  let t (i : Fin n) := c i j₀ / (n:ℝ)
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have tpos (i) : 0 < t i := div_pos (hc _ _) npos
  have tb : t ∉ better c := by
    rintro ⟨z,hz,h⟩
    have lt (i) : z i j₀ < (n:ℝ)⁻¹ := by
      have bnd : c i j₀ * z i j₀ ≤ burden c z i := single_le_sum (fun j _ => mul_nonneg (hc i j).le (hz.1 i j)) (mem_univ j₀)
      have hi := bnd.trans_lt (h i); change _ < c i j₀ / (n:ℝ) at hi; rw [div_eq_mul_inv] at hi; exact (mul_lt_mul_iff_right₀ (hc i j₀)).mp hi
    have sumlt := sum_lt_sum_of_nonempty (s := (univ : Finset (Fin n))) univ_nonempty (fun i _ => lt i)
    simp [hz.2,npos.ne'] at sumlt
  let K := Set.Icc (0 : Vec n) (boxTop c) ∩ (better c)ᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right (open_better c).isClosed_compl
  have ht : t ∈ K := ⟨⟨fun i => (tpos i).le,box_of_bad tpos tb⟩,tb⟩
  have cont : Continuous (prodW β) := by unfold prodW; fun_prop (disch := first | positivity | exact (hβ _).le)
  obtain ⟨x,hx,best⟩ := hK.exists_isMaxOn ⟨t,ht⟩ cont.continuousOn
  have px : 0 < prodW β x := lt_of_lt_of_le (prod_pos (fun i _ => Real.rpow_pos_of_pos (tpos i) _)) (best ht)
  have vanish (y : Vec n) (i) (hi : y i = 0) : prodW β y = 0 := by apply prod_eq_zero (mem_univ i); simp [hi,Real.zero_rpow (hβ i).ne']
  refine ⟨x,fun i => ?_, hx.2,fun y hy hbad => ?_⟩
  · exact lt_of_le_of_ne (hx.1.1 i) (fun h => px.ne' (vanish x i h.symm))
  · by_cases pos : ∀ i, 0 < y i
    · exact best (show y ∈ K from ⟨⟨hy,box_of_bad pos hbad⟩,hbad⟩)
    · push Not at pos; obtain ⟨i,hi⟩ := pos; rw [vanish y i (le_antisymm hi (hy i))]; exact px.le

private theorem attainment (c : Mat n m) (β x : Vec n) (hn : 0<n) (hβ : ∀ i, 0 < β i) (hx : ∀ i, 0 < x i)
    (best : MaxBad c β x) : x ∈ attainable c := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have pert (t : ℝ) (ht : 0<t) : (fun i => x i + t) ∈ better c := by
    by_contra h
    have upper := best.2 _ (fun i => by change 0 ≤ x i + t; linarith [hx i]) h
    have hlt : prodW β x < prodW β (fun i => x i+t) := by
      apply prod_lt_prod_of_nonempty <;> first | exact univ_nonempty | exact fun i _ => (Real.rpow_pos_of_pos (hx i) _ ) | exact fun i _ => Real.rpow_lt_rpow (hx i).le (by linarith) (hβ i)
    exact hlt.not_ge upper
  apply (closed_attainable c).mem_of_tendsto (f := fun t : ℝ => fun i => x i + t) (b := nhdsWithin 0 (Ioi 0))
  · apply tendsto_pi_nhds.mpr; intro i; simpa using (tendsto_const_nhds (x := x i)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
  · filter_upwards [self_mem_nhdsWithin] with t ht; obtain ⟨z,hz,h⟩ := pert t ht; exact ⟨z,hz,fun i => (h i).le⟩


private def dot (w x : Vec n) := ∑ i, w i*x i

/-- A supporting functional at a positive boundary point has strictly positive coordinates:
putting all chores on a zero-weight agent would contradict the supporting inequality. -/
private theorem plane (c : Mat n m) (x : Vec n) (hx : ∀ i, 0 < x i)
    (bad : x ∉ better c) (ready : x ∈ attainable c) : ∃ w : Vec n,
    (∀ i, 0 < w i) ∧ (∀ y ∈ better c, dot w x < dot w y) ∧ ∀ z, IsFeasible z → dot w x ≤ dot w (burden c z) := by
  classical
  obtain ⟨f,sep⟩ := geometric_hahn_banach_point_open (convex_better c) (open_better c) bad
  have closedSep (y : Vec n) (hy : y ∈ attainable c) : f x ≤ f y := by
    obtain ⟨z,hz,h⟩ := hy
    have lim : Tendsto (fun t : ℝ => f (fun i => y i+t)) (nhdsWithin 0 (Ioi 0)) (𝓝 (f y)) := by
      apply f.continuous.continuousAt.tendsto.comp; apply tendsto_pi_nhds.mpr; intro i
      simpa using (tendsto_const_nhds (x := y i)).add (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (sep _ ⟨z,hz,fun i => (h i).trans_lt (lt_add_of_pos_right _ ht)⟩).le
  let e (i : Fin n) : Vec n := fun k => if i=k then 1 else 0
  let w i := f (e i)
  have evaluate (y : Vec n) : f y = dot w y := by
    have E : (∑ i, y i • e i) = y := by ext k; simp [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
    calc f y = f (∑ i, y i • e i) := congrArg f E.symm
         _ = _ := by simp [dot,w,map_sum,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨z,hz,hcost⟩ := ready
  have nn (i) : 0 ≤ w i := by
    have h := closedSep (x+e i) ⟨z,hz,fun k => (hcost k).trans (by change x k ≤ x k + (if i=k then 1 else 0); split_ifs <;> linarith)⟩
    rw [map_add] at h; change 0 ≤ f (e i); linarith
  have inc := sep (x+1) ⟨z,hz,fun k => (hcost k).trans_lt (by change x k < x k+1; linarith)⟩
  rw [map_add,evaluate (1 : Vec n)] at inc
  have nonzero : ∃ i, 0 < w i := by by_contra! h; have zz (i) := le_antisymm (h i) (nn i); simp [dot,zz] at inc
  obtain ⟨k,hk⟩ := nonzero
  have positive : 0 < dot w x := sum_pos' (fun i _ => mul_nonneg (nn i) (hx i).le) ⟨k,mem_univ _,mul_pos hk (hx _)⟩
  refine ⟨w,fun i => ?_,fun y hy => by simpa only [← evaluate] using sep y hy,fun u hu => by simpa only [← evaluate] using closedSep _ (show burden c u ∈ attainable c from ⟨u,hu,le_rfl⟩)⟩
  by_contra! h
  have b := closedSep _ (show burden c (pure i) ∈ attainable c from ⟨_,pure_ok _,le_rfl⟩)
  rw [evaluate,evaluate] at b; simp [dot,pure_cost,mul_ite,le_antisymm h (nn i)] at b
  exact positive.not_ge b


/-- On the supporting plane the canonical point spends β_i times a common factor in each coordinate.
The weighted AM–GM inequality shows that moving there does not decrease the product. -/
private theorem canonical (c : Mat n m) (hc : ∀ i j, 0 < c i j) (β : Vec n) (hβ : ∀ i, 0 < β i)
    (hn : 0 < n) (hm : 0 < m) : ∃ (z : Mat n m) (w : Vec n) (t : ℝ),
      IsFeasible z ∧ (∀ i, 0 < w i) ∧ 0 < t ∧ (∀ i, w i * burden c z i = β i * t) ∧
      (∀ u, IsFeasible u → dot w (burden c z) ≤ dot w (burden c u)) ∧ MaxBad c β (burden c z) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx,best⟩ := max_bad c hc β hβ hn hm
  obtain ⟨w,hw,sep,costBound⟩ := plane c x hx best.1 (attainment c β x hn hβ hx best)
  let B := ∑ i, β i
  let W := dot w x
  have hB : 0 < B := sum_pos (fun i _ => hβ i) univ_nonempty
  have hW : 0 < W := sum_pos (fun i _ => mul_pos (hw i) (hx i)) univ_nonempty
  let t := W/B
  have ht : 0 < t := div_pos hW hB
  let y i := β i * t / w i
  have hy (i) : 0 < y i := div_pos (mul_pos (hβ i) ht) (hw i)
  have coord (i) : w i * y i = β i * t := by dsimp [y]; field_simp [(hw i).ne']
  have same : dot w y = W := by simp only [dot,coord,← sum_mul]; change B*(W/B)=W; field_simp
  have bad : y ∉ better c := fun h => (sep y h).ne same.symm
  let r i := x i / y i
  have hr (i) : 0 < r i := div_pos (hx i) (hy i)
  have unitBudget : (∑ i, β i * r i) = B := by
    have eq (i) : β i * r i = w i * x i / t := by dsimp [r,y]; field_simp [(hβ i).ne',(hw i).ne',ht.ne']
    simp_rw [eq]; rw [← sum_div]; change W / (W/B) = B; field_simp
  have avg := Real.geom_mean_le_arith_mean univ β r (fun i _ => (hβ i).le) hB (fun i _ => (hr i).le)
  change (∏ i, r i ^ β i) ^ B⁻¹ ≤ _ at avg
  rw [unitBudget,show (∑ i, β i) = B from rfl,div_self hB.ne'] at avg
  have bound : (∏ i, r i ^ β i) ≤ 1 := (Real.rpow_le_rpow_iff (prod_nonneg fun i _ => Real.rpow_nonneg (hr i).le _) zero_le_one (inv_pos.mpr hB)).mp (by simpa using avg)
  have ratio : (∏ i, r i ^ β i) = prodW β x / prodW β y := by simp [prodW,r,Real.div_rpow (hx _).le (hy _).le,prod_div_distrib]
  rw [ratio] at bound
  have improved := (div_le_one (prod_pos (fun i _ => Real.rpow_pos_of_pos (hy i) (β i)) : 0 < prodW β y)).mp bound
  have bestY : MaxBad c β y := ⟨bad,fun u hu h => (best.2 u hu h).trans improved⟩
  obtain ⟨z,hz,le⟩ := attainment c β y hn hβ hy bestY
  have eq : burden c z = y := by
    funext i; apply le_antisymm (le i); by_contra! lt
    have less : dot w (burden c z) < dot w y := sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (le k) (hw k).le) ⟨i,mem_univ i,mul_lt_mul_of_pos_left lt (hw _)⟩
    exact lt_irrefl _ ((costBound z hz).trans_lt (less.trans_eq same))
  refine ⟨z,w,t,hz,hw,ht,?_,?_,?_⟩
  · simpa only [eq] using coord
  · rw [eq,same]; exact costBound
  · simpa only [eq] using bestY


private theorem support (c : Mat n m) (z : Mat n m) (hz : IsFeasible z) (w : Vec n) (hn : 0 < n)
    (opt : ∀ u, IsFeasible u → dot w (burden c z) ≤ dot w (burden c u)) :
    ∃ s : Vec m, (∀ j, ∃ i, s j = w i*c i j) ∧ (∀ i j, s j ≤ w i*c i j) ∧
      ∀ i j, 0 < z i j → s j = w i*c i j := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have best (j : Fin m) := exists_min_image (univ : Finset (Fin n)) (fun i => w i*c i j) univ_nonempty
  choose k _ hk using best
  let s j := w (k j) * c (k j) j
  let a i j : ℝ := if k j=i then 1 else 0
  have ha : IsFeasible a := ⟨fun i j => by dsimp [a]; split_ifs <;> norm_num,fun j => by simp [a]⟩
  have expand (u : Mat n m) : dot w (burden c u) = ∑ j, ∑ i, (w i*c i j)*u i j := by
    simp only [dot,burden,mul_sum,mul_assoc]; exact sum_comm
  have purePrice : dot w (burden c a) = ∑ j, s j := by rw [expand]; simp [a,s,mul_ite]
  let gap i j := (w i*c i j-s j)*z i j
  have nn (i j) : 0 ≤ gap i j := mul_nonneg (sub_nonneg.mpr (hk j i (mem_univ i))) (hz.1 i j)
  have total : ∑ j, ∑ i, gap i j = dot w (burden c z) - ∑ j, s j := by rw [expand]; simp [gap,sub_mul,sum_sub_distrib,← mul_sum,hz.2]
  have oo := opt a ha; rw [purePrice] at oo
  refine ⟨s,fun j => ⟨k j,rfl⟩,fun i j => hk j i (mem_univ _),fun i j h => ?_⟩
  have le := (single_le_sum (s := univ) (f := fun k => gap k j) (fun k _ => nn k j) (mem_univ i)).trans (single_le_sum (f := fun j => ∑ i, gap i j) (fun j _ => sum_nonneg fun i _ => nn i j) (mem_univ j))
  have zero : gap i j = 0 := le_antisymm ((le.trans_eq total).trans (sub_nonpos.mpr oo)) (nn i j)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right h.ne')).symm

end
end ChoreExistence

open ChoreExistence in
theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (v : Fin n → Fin m → ℝ)
    (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ) (hb : ∀ i, b i < 0) :
    ∃ z, IsCompetitive v b z ∧ ∀ z', IsParetoOptimal v z' → nashWelfare v b z' ≤ nashWelfare v b z := by
  classical
  let c i j := -v i j; let β i := -b i
  have hc (i j) : 0 < c i j := neg_pos.mpr (hv ..)
  have hβ (i) : 0 < β i := neg_pos.mpr (hb i)
  obtain ⟨z,w,t,hz,hw,ht,coord,opt,best⟩ := canonical c hc β hβ hn hm
  obtain ⟨s,atMin,costLe,tight⟩ := support c z hz w hn opt
  let p j := -s j / t
  let r i := w i / t
  have hr (i) : 0 < r i := div_pos (hw i) ht
  have negP (j) : p j < 0 := by obtain ⟨i,eq⟩ := atMin j; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (eq ▸ mul_pos (hw i) (hc i j))) ht
  have ratio (i j) : r i*v i j ≤ p j := by
    have h := costLe i j; change s j ≤ w i * (-v i j) at h
    dsimp [r,p]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) ht.le
  have ident (i j) (h : 0 < z i j) : r i*v i j = p j := by
    dsimp [p,r]; rw [tight i j h]; simp [c,div_mul_eq_mul_div]
  have signed (u : Mat n m) (i) : burden c u i = -bundleUtility v i (u i) := by simp [burden,c,bundleUtility,Finset.sum_neg_distrib]
  have costEq (i) : r i * bundleUtility v i (z i) = b i := by
    have h := coord i; rw [signed] at h; dsimp [r,β] at *; rw [div_mul_eq_mul_div, div_eq_iff ht.ne']; linarith
  have priceEq (i) : bundlePrice p (z i) = b i := by
    rw [← costEq]; simp only [bundlePrice,bundleUtility,mul_sum,← mul_assoc]; apply sum_congr rfl; intro j _
    by_cases h : 0 < z i j
    · rw [ident i j h]
    · simp [le_antisymm (le_of_not_gt h) (hz.1 i j)]
  refine ⟨z,⟨p,hz,negP,fun i => ⟨(priceEq i).le,fun x hx budget => ?_⟩⟩,fun u hu => ?_⟩
  · apply le_of_mul_le_mul_left (a := r i) _ (hr i); rw [costEq]; apply le_trans _ budget
    simp only [bundleUtility,bundlePrice,mul_sum,← mul_assoc]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ratio i j) (hx j)
  · have nn (a : Mat n m) (ha : IsFeasible a) : 0 ≤ burden c a := fun i => sum_nonneg fun j _ => mul_nonneg (hc i j).le (ha.1 i j)
    have val (a : Mat n m) (ha : IsFeasible a) : nashWelfare v b a = prodW β (burden c a) := by
      apply prod_congr rfl; intro i _
      have hi := nn a ha i; rw [signed] at hi
      simp only [utilityProfile,abs_of_nonpos (neg_nonneg.mp hi),abs_of_neg (hb i),signed,β]
    rw [val u hu.1,val z hz]; apply best.2 _ (nn u hu.1); rintro ⟨u',hu',less⟩
    have improve (i) : utilityProfile v u i < utilityProfile v u' i := by have h := less i; rw [signed,signed] at h; exact neg_lt_neg_iff.mp h
    exact hu.2 ⟨u',hu',fun i => (improve i).le,⟨⟨0,hn⟩,improve _⟩⟩
