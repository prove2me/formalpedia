-- Prove2me | solution 1 for ConformalOutlierTesting.pairwise_correlation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:13:15.615658+00:00
-- url     : https://prove2.me/submissions/d20f5dfc-9dc7-4f7b-8872-49097f24024f

import Mathlib
import Definitions.hex_a3.hex_97.Def_ConformalOutlierTesting_Basic

open MeasureTheory ProbabilityTheory Filter Topology Set BoundedContinuousFunction

namespace ConformalOutlierTesting

theorem _root_.solution {n m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)] (I : Finset (Fin m))
    (hI : ∀ j ∈ I, ν j = μ) (i j : Fin m) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (G : ℝ → ℝ)
    (hG : ∃ k k' : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ 1 ≤ k' ∧ k' ≤ n + 1 ∧
      G ((k : ℝ) / (n + 1)) ≠ G ((k' : ℝ) / (n + 1))) :
    corr (scoreLaw (n := n) μ ν) (fun ω => G (margPvals ω i)) (fun ω => G (margPvals ω j)) =
      1 / ((n : ℝ) + 2) := by
  classical
  let N := n + 1
  let g : Fin N → ℝ := fun a => G ((a.val + 1 : ℕ) / (N : ℝ))
  have offdiag : ∃ a b, g a ≠ g b := by
    obtain ⟨k,l,hk,hkn,hl,hln,hne⟩ := hG
    refine ⟨⟨k-1, by dsimp [N]; omega⟩, ⟨l-1, by dsimp [N]; omega⟩, ?_⟩
    change G (((k-1+1 : ℕ) : ℝ) / (N : ℝ)) ≠ G (((l-1+1 : ℕ) : ℝ) / (N : ℝ))
    rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel hl]
    simpa [N] using hne
  have kernel_center (S Q d : ℝ) (hd : d ≠ 0) (he : d + 1 ≠ 0) :
      (S^2 + Q)/(d*(d+1)) - (S/d)^2 =
        (Q/d - (S/d)^2)/(d+1) := by field_simp; ring
  have pairLaw {d : ℕ} (ρ : Fin d → Measure ℝ) [∀ a, IsProbabilityMeasure (ρ a)]
      (a b : Fin d) (hab : a ≠ b) :
      MeasurePreserving (fun x : Fin d → ℝ => (x a, x b)) (Measure.pi ρ)
        ((ρ a).prod (ρ b)) := by
    have ind : iIndepFun (fun k (x : Fin d → ℝ) => x k) (Measure.pi ρ) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    refine ⟨by fun_prop, ?_⟩
    rw [(ind.indepFun hab).map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
      (measurable_pi_apply b).aemeasurable, (measurePreserving_eval ρ a).map_eq,
      (measurePreserving_eval ρ b).map_eq]
  have selected : MeasurePreserving (fun ω : (Fin n → ℝ) × (Fin m → ℝ) =>
      (ω.1, (ω.2 i, ω.2 j))) (scoreLaw μ ν) ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)) := by
    have h := pairLaw ν i j hij
    rw [hI i hi, hI j hj] at h
    exact (MeasurePreserving.id _).prod h
  have noTies (d : ℕ) : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), Function.Injective x := by
    have h : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ≠ z.2 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
      exact Filter.Eventually.of_forall fun a => by simpa [eq_comm] using (μ.ae_ne a)
    have hs (a b : Fin d) : ∀ᵐ x ∂(Measure.pi fun _ : Fin d => μ), a ≠ b → x a ≠ x b := by
      by_cases hab : a = b
      · simp [hab]
      · exact ((pairLaw (fun _ => μ) a b hab).quasiMeasurePreserving.ae h).mono fun _ hx _ => hx
    filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (hs a)] with x hx
    exact fun a b he => by_contra fun hn => hx a b hn he
  have spread (c : ℝ) : 0 < ∑ a, (g a - c)^2 := by
    obtain ⟨a,b,hab⟩ := offdiag
    have witness : ∃ t, g t ≠ c := by by_contra! h; exact hab ((h a).trans (h b).symm)
    obtain ⟨t,ht⟩ := witness
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨t, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr ht)⟩
  -- Delete the other test position from each pooled rank. A second copy of
  -- the diagonal records the reverse orientation of adjacent test positions.
  let positions := {p : Fin (N+1) × Fin (N+1) // p.1 ≠ p.2}
  let gaps := (Fin N × Fin N) ⊕ Fin N
  let encode : positions → gaps := fun ⟨(a,b),hab⟩ =>
    have hn : a.val ≠ b.val := fun e => hab (Fin.ext e)
    if h : a.val < b.val then
      Sum.inl (⟨a.val, by omega⟩, ⟨b.val-1, by omega⟩)
    else if h' : a.val = b.val + 1 then Sum.inr ⟨b.val, by omega⟩
    else Sum.inl (⟨a.val-1, by omega⟩, ⟨b.val, by omega⟩)
  let decode : gaps → positions
    | Sum.inl (a,b) =>
      if h : a.val ≤ b.val then ⟨(a.castSucc,b.succ), by
        intro e; have := congrArg Fin.val e; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega⟩
      else ⟨(a.succ,b.castSucc), by
        intro e; have := congrArg Fin.val e; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega⟩
    | Sum.inr a => ⟨(a.succ,a.castSucc), by
        intro e; have := congrArg Fin.val e; simp at this⟩
  let rankEquiv : positions ≃ gaps := by
    refine ⟨encode,decode,?_,?_⟩
    · rintro ⟨⟨a,b⟩,hab⟩
      have hn : a.val ≠ b.val := fun e => hab (Fin.ext e)
      apply Subtype.ext
      dsimp [encode]
      split <;> (try split) <;> dsimp [decode] <;> (try split) <;>
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · rintro (⟨a,b⟩|a)
      · dsimp [decode]
        split <;> dsimp [encode] <;> split <;> (try split) <;>
          first | rfl | (congr 2 <;> apply Fin.ext <;> dsimp <;> omega) | omega
      · dsimp [decode, encode]
        simp
  have reorder {d : ℕ} (σ : Equiv.Perm (Fin d)) :
      MeasurePreserving (fun x : Fin d → ℝ => x ∘ σ)
        (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
    refine ⟨by fun_prop, ?_⟩
    convert (measurePreserving_piCongrLeft (α := fun _ => ℝ) (fun _ => μ) σ.symm).map_eq using 2
    ext z k
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ.symm z (σ k)).symm
  have chamberMeas (d : ℕ) : MeasurableSet {x : Fin d → ℝ | StrictMono x} := by
    change MeasurableSet {x : Fin d → ℝ | ∀ a b, a < b → x a < x b}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  have chamberMass {d : ℕ} (σ : Equiv.Perm (Fin d)) :
      (Measure.pi fun _ => μ) {x : Fin d → ℝ | StrictMono (x ∘ σ)} =
      (Measure.pi fun _ => μ) {x : Fin d → ℝ | StrictMono x} :=
    (reorder σ).measure_preimage (chamberMeas d).nullMeasurableSet
  have uniformOrder {d : ℕ} (σ : Equiv.Perm (Fin d)) :
      (Measure.pi fun _ => μ) {x : Fin d → ℝ | StrictMono (x ∘ σ)} =
        (d.factorial : ENNReal)⁻¹ := by
    let P := Measure.pi fun _ : Fin d => μ
    let C (τ : Equiv.Perm (Fin d)) := {x : Fin d → ℝ | StrictMono (x ∘ τ)}
    have hm (τ) : MeasurableSet (C τ) := (chamberMeas d).preimage (reorder τ).measurable
    have unique (x : Fin d → ℝ) (τ : Equiv.Perm (Fin d)) (h : x ∈ C τ) :
        τ = Tuple.sort x := Tuple.eq_sort_iff.mpr
          ⟨h.monotone, fun _ _ hab he => ((h hab).ne he).elim⟩
    have hd : Pairwise (fun a b => Disjoint (C a) (C b)) := by
      intro a b hab
      exact Set.disjoint_left.mpr fun x ha hb => hab ((unique x a ha).trans (unique x b hb).symm)
    have full : P (⋃ τ, C τ) = 1 := by
      apply (prob_compl_eq_zero_iff (MeasurableSet.iUnion hm)).mp
      apply ae_iff.mp
      filter_upwards [noTies d] with x hx
      exact Set.mem_iUnion.mpr ⟨Tuple.sort x,
        (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)⟩
    rw [measure_iUnion hd hm, tsum_fintype] at full
    have he (τ) : P (C τ) = P (C σ) := (chamberMass τ).trans (chamberMass σ).symm
    rw [Finset.sum_congr rfl (fun τ _ => he τ)] at full
    rw [← one_div]
    apply (ENNReal.eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero d) (by simp)).2
    simpa [Fintype.card_perm, nsmul_eq_mul] using full
  have peel (d : ℕ) : MeasurePreserving (fun x : Fin (d+1) → ℝ => (x 0,fun a => x a.succ))
      (Measure.pi fun _ => μ) (μ.prod (Measure.pi fun _ : Fin d => μ)) := by
    convert measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) 0 using 1
    ext x <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
  have pooled : MeasurePreserving (fun x : Fin (n+2) → ℝ =>
      ((fun a : Fin n => x a.succ.succ), (x 0,x 1))) (Measure.pi fun _ => μ)
      ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)) := by
    exact Measure.measurePreserving_swap.comp <|
      ((measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin n => μ)).symm).comp <|
      ((MeasurePreserving.id μ).prod (peel n)).comp (peel (n+1))
  have pooledCount {d : ℕ} (x : Fin d → ℝ) (σ : Equiv.Perm (Fin d))
      (hs : StrictMono (x ∘ σ)) (r : Fin d) :
      (Finset.univ.filter fun k => x k ≤ x (σ r)).card = r.val + 1 := by
    calc
      _ = ∑ k, (if x k ≤ x (σ r) then 1 else 0 : ℕ) := by simp
      _ = ∑ k, (if x (σ k) ≤ x (σ r) then 1 else 0 : ℕ) :=
        (Equiv.sum_comp σ (fun k => (if x k ≤ x (σ r) then 1 else 0 : ℕ))).symm
      _ = ∑ k, (if k ≤ r then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [show x (σ k) ≤ x (σ r) ↔ k ≤ r from hs.le_iff_le]
      _ = _ := by
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [show (Finset.univ.filter fun k => k ≤ r) = Finset.Iic r by ext; simp]
        exact Fin.card_Iic r
  let calRank (x : Fin (n+2) → ℝ) (t : ℝ) :=
    (Finset.univ.filter fun a : Fin n => x a.succ.succ ≤ t).card
  have eraseTests (x : Fin (n+2) → ℝ) (t : ℝ) :
      (Finset.univ.filter fun a => x a ≤ t).card =
        (if x 0 ≤ t then 1 else 0) + (if x 1 ≤ t then 1 else 0) + calRank x t := by
    calc
      _ = ∑ a, (if x a ≤ t then 1 else 0 : ℕ) := by simp
      _ = _ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        rw [Fin.succ_zero_eq_one]
        simp [calRank, Nat.add_assoc]
  have firstGap (x : Fin (n+2) → ℝ) (σ : Equiv.Perm (Fin (n+2)))
      (hs : StrictMono (x ∘ σ)) (u v : Fin (n+2)) (hu : σ u = 0) (hv : σ v = 1) :
      calRank x (x 0) = if v < u then u.val - 1 else u.val := by
    have e := pooledCount x σ hs u
    rw [hu, eraseTests] at e
    have hne : u ≠ v := by intro h; rw [h,hv] at hu; exact one_ne_zero hu
    have cmp : x 1 ≤ x 0 ↔ v ≤ u := by simpa only [Function.comp_apply,hu,hv] using
      (hs.le_iff_le (a := v) (b := u))
    by_cases h : v < u
    · simp [cmp,h,h.le] at e ⊢; omega
    · have hn : ¬v ≤ u := fun hle => h (lt_of_le_of_ne hle hne.symm)
      simp [cmp,h,hn] at e ⊢; omega
  have secondGap (x : Fin (n+2) → ℝ) (σ : Equiv.Perm (Fin (n+2)))
      (hs : StrictMono (x ∘ σ)) (u v : Fin (n+2)) (hu : σ u = 0) (hv : σ v = 1) :
      calRank x (x 1) = if u < v then v.val - 1 else v.val := by
    have e := pooledCount x σ hs v
    rw [hv, eraseTests] at e
    have hne : u ≠ v := by intro h; rw [h,hv] at hu; exact one_ne_zero hu
    have cmp : x 0 ≤ x 1 ↔ u ≤ v := by simpa only [Function.comp_apply,hu,hv] using
      (hs.le_iff_le (a := u) (b := v))
    by_cases h : u < v
    · simp [cmp,h,h.le] at e ⊢; omega
    · have hn : ¬u ≤ v := fun hle => h (lt_of_le_of_ne hle hne)
      simp [cmp,h,hn] at e ⊢; omega
  let loc (σ : Equiv.Perm (Fin (n+2))) : positions :=
    ⟨(σ.symm 0, σ.symm 1), fun h => zero_ne_one (σ.symm.injective h)⟩
  have move (p q : positions) : ∃ τ : Equiv.Perm (Fin (n+2)),
      τ p.val.1 = q.val.1 ∧ τ p.val.2 = q.val.2 := by
    let s := Equiv.swap p.val.1 q.val.1
    have ha : s p.val.1 = q.val.1 := Equiv.swap_apply_left ..
    have hb : s p.val.2 ≠ q.val.1 := fun h => p.property (s.injective (ha.trans h.symm))
    refine ⟨s.trans (Equiv.swap (s p.val.2) q.val.2), ?_, ?_⟩
    · simp only [Equiv.trans_apply,ha]
      exact Equiv.swap_apply_of_ne_of_ne hb.symm q.property
    · exact Equiv.swap_apply_left ..
  let perms := Equiv.Perm (Fin (n+2))
  let weight (p : positions) := ∑ σ : perms, (if loc σ = p then 1 else 0 : ℝ)
  have equalWeight (p q : positions) : weight p = weight q := by
    obtain ⟨τ,h1,h2⟩ := move p q
    let e : perms ≃ perms :=
      ⟨fun σ => τ.symm.trans σ, fun σ => τ.trans σ,
       fun σ => by ext a; simp, fun σ => by ext a; simp⟩
    change _ = ∑ σ : perms, (if loc σ = q then 1 else 0 : ℝ)
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro σ _
    have iffEq : loc (e σ) = q ↔ loc σ = p := by
      change _ = _ ↔ _ = _
      rw [Subtype.ext_iff, Subtype.ext_iff, Prod.ext_iff, Prod.ext_iff]
      change (τ (σ.symm 0) = q.val.1 ∧ τ (σ.symm 1) = q.val.2) ↔ _
      rw [← h1, ← h2, τ.injective.eq_iff, τ.injective.eq_iff]
    simp only [iffEq]
  have sumLoc (F : positions → ℝ) (p : positions) :
      (∑ σ : perms, F (loc σ)) = weight p * ∑ q, F q := by
    classical
    calc
      _ = ∑ σ : perms, ∑ q : positions, (if loc σ = q then 1 else 0 : ℝ) * F q := by classical
        apply Finset.sum_congr rfl
        intro σ _
        rw [Finset.sum_eq_single (loc σ)] <;> simp_all only [ite_true,one_mul,Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
        intro b _ hb; simp [Ne.symm hb]
      _ = ∑ q : positions, weight q * F q := by
        rw [Finset.sum_comm]; simp only [weight, Finset.sum_mul]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => congrArg (· * F q) (equalWeight q p)
  let P := Measure.pi fun _ : Fin (n+2) => μ
  let chamber (σ : perms) := {x : Fin (n+2) → ℝ | StrictMono (x ∘ σ)}
  let p0 := loc (Equiv.refl _)
  let c := ((n+2).factorial : ℝ)⁻¹ * weight p0
  have chamberAvg (f : (Fin (n+2) → ℝ) → ℝ) (F : positions → ℝ)
      (hf : ∀ σ : perms, ∀ x ∈ chamber σ, f x = F (loc σ)) :
      ∫ x, f x ∂P = c * ∑ p, F p := by
    have hm (σ : perms) : MeasurableSet (chamber σ) := (chamberMeas _).preimage (reorder σ).measurable
    let U (σ : perms) := (chamber σ).indicator (fun _ => F (loc σ))
    calc
      _ = ∫ x, ∑ σ, U σ x ∂P := by
        apply integral_congr_ae
        filter_upwards [noTies (n+2)] with x hx
        let τ := Tuple.sort x
        have ht : x ∈ chamber τ := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp τ.injective)
        rw [Finset.sum_eq_single τ, hf τ x ht]
        · exact (Set.indicator_of_mem ht (fun _ => F (loc τ))).symm
        · intro σ _ hστ
          apply Set.indicator_of_notMem
          intro h
          exact hστ (Tuple.eq_sort_iff.mpr ⟨h.monotone,fun _ _ hab he => ((h hab).ne he).elim⟩)
        · simp
      _ = ∑ σ : perms, P.real (chamber σ) * F (loc σ) := by
        rw [integral_finsetSum _ (fun σ _ => (integrable_const _).indicator (hm σ))]
        exact Finset.sum_congr rfl fun σ _ => integral_indicator_const _ (hm σ)
      _ = _ := by
        have hr (σ : perms) : P.real (chamber σ) = ((n+2).factorial : ℝ)⁻¹ := by
          simpa [measureReal_def,P,chamber] using congrArg ENNReal.toReal (uniformOrder σ)
        simp only [hr, ← Finset.mul_sum, sumLoc F p0, c, mul_assoc]
  let grid : gaps → Fin N × Fin N := Sum.elim id (fun a => (a,a))
  have evalGap (σ : perms) (x : Fin (n+2) → ℝ) (hx : x ∈ chamber σ) :
      let ab := grid (encode (loc σ))
      calRank x (x 0) = ab.1.val ∧ calRank x (x 1) = ab.2.val := by
    have h0 := firstGap x σ hx _ _ (σ.apply_symm_apply 0) (σ.apply_symm_apply 1)
    have h1 := secondGap x σ hx _ _ (σ.apply_symm_apply 0) (σ.apply_symm_apply 1)
    rw [h0,h1]
    dsimp [grid,encode,loc]
    have hn : (σ.symm 0).val ≠ (σ.symm 1).val := fun e => zero_ne_one (σ.symm.injective (Fin.ext e))
    simp only [Fin.lt_def]
    split_ifs <;> dsimp <;> constructor <;> omega
  let R (s : Fin n → ℝ) (t : ℝ) := (Finset.univ.filter fun a => s a ≤ t).card
  have statMeas (H : ℕ → ℕ → ℝ) : Measurable (fun z : (Fin n → ℝ) × ℝ × ℝ =>
      H (R z.1 z.2.1) (R z.1 z.2.2)) := by
    have hR {α : Type} [MeasurableSpace α] (s : α → Fin n → ℝ) (t : α → ℝ)
        (hs : Measurable s) (ht : Measurable t) : Measurable (fun z => R (s z) (t z)) := by
      have eq (z) : R (s z) (t z) = ∑ a, (if s z a ≤ t z then 1 else 0 : ℕ) := by simp [R]
      simp_rw [eq]
      exact Finset.measurable_sum _ fun a _ => Measurable.ite
        (measurableSet_le ((measurable_pi_apply a).comp hs) ht) measurable_const measurable_const
    exact (Measurable.of_discrete (f := fun z : ℕ × ℕ => H z.1 z.2)).comp
      ((hR _ _ measurable_fst (measurable_fst.comp measurable_snd)).prodMk
        (hR _ _ measurable_fst (measurable_snd.comp measurable_snd)))
  let L := scoreLaw (n := n) μ ν
  let ri (ω : (Fin n → ℝ) × (Fin m → ℝ)) := R ω.1 (ω.2 i)
  let rj (ω : (Fin n → ℝ) × (Fin m → ℝ)) := R ω.1 (ω.2 j)
  have moments (H : ℕ → ℕ → ℝ) :
      (∫ ω, H (ri ω) (rj ω) ∂L) =
        c * ((∑ a : Fin N, ∑ b : Fin N, H a.val b.val) + ∑ a : Fin N, H a.val a.val) := by
    let h := fun z : (Fin n → ℝ) × ℝ × ℝ => H (R z.1 z.2.1) (R z.1 z.2.2)
    have transfer {α : Type} [MeasurableSpace α] {M : Measure α}
        {f : α → (Fin n → ℝ) × ℝ × ℝ}
        (hp : MeasurePreserving f M ((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ))) :
        ∫ x, h (f x) ∂M = ∫ z, h z ∂((Measure.pi fun _ : Fin n => μ).prod (μ.prod μ)) := by
      conv_rhs => rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable (statMeas H).aestronglyMeasurable).symm
    calc
      _ = ∫ x, H (calRank x (x 0)) (calRank x (x 1)) ∂P := (transfer selected).trans (transfer pooled).symm
      _ = c * ∑ p : positions, H (grid (encode p)).1.val (grid (encode p)).2.val := by
        apply chamberAvg
        intro σ x hx; obtain ⟨h0,h1⟩ := evalGap σ x hx; rw [h0,h1]
      _ = _ := by
        congr 1
        change (∑ p : positions, (fun z : gaps => H (grid z).1.val (grid z).2.val) (rankEquiv p)) = _
        rw [Equiv.sum_comp rankEquiv (fun z : gaps => H (grid z).1.val (grid z).2.val)]
        change (∑ z : (Fin N × Fin N) ⊕ Fin N, H (grid z).1.val (grid z).2.val) = _
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        rfl
  have hN : (0:ℝ) < N := by dsimp [N]; positivity
  have hN1 : (0:ℝ) < (N:ℝ)+1 := by positivity
  haveI : IsProbabilityMeasure L := by dsimp [L,scoreLaw]; infer_instance
  have norm := moments (fun _ _ => 1)
  simp only [integral_const,probReal_univ,one_smul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at norm
  have scale : c * ((N:ℝ)+1) = 1/(N:ℝ) := by
    apply (eq_div_iff hN.ne').2
    linarith only [norm, show c * ((N:ℝ) + 1) * N = c * (N * N + N) by ring]
  let v (k : ℕ) := G ((1 + (k:ℝ)) / (n+1))
  have vg (a : Fin N) : v a.val = g a := by simp [v,g,N,add_comm]
  have marg1 (f : ℕ → ℝ) : (∫ ω, f (ri ω) ∂L) = (∑ a : Fin N, f a.val) / N := by
    rw [moments (fun a _ => f a)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    rw [show c * ((N:ℝ) * (∑ a : Fin N, f a.val) + ∑ a : Fin N, f a.val) =
      c * ((N:ℝ)+1) * (∑ a : Fin N, f a.val) by ring,scale]; ring
  have marg2 (f : ℕ → ℝ) : (∫ ω, f (rj ω) ∂L) = (∑ a : Fin N, f a.val) / N := by
    rw [moments (fun _ b => f b)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show c * ((N:ℝ) * (∑ a : Fin N, f a.val) + ∑ a : Fin N, f a.val) =
      c * ((N:ℝ)+1) * (∑ a : Fin N, f a.val) by ring,scale]; ring
  let M := (∑ a : Fin N, v a.val) / N
  let w (k : ℕ) := v k - M
  let Q := ∑ a : Fin N, (w a.val)^2
  have wsum : ∑ a : Fin N, w a.val = 0 := by
    simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,M]
    field_simp <;> ring
  have qpos : 0 < Q := by simpa [Q,w,vg] using spread M
  have Xi : AEMeasurable (fun ω => v (ri ω)) L := ((statMeas (fun a _ => v a)).comp selected.measurable).aemeasurable
  have Xj : AEMeasurable (fun ω => v (rj ω)) L := ((statMeas (fun _ b => v b)).comp selected.measurable).aemeasurable
  change corr L (fun ω => v (ri ω)) (fun ω => v (rj ω)) = _
  unfold corr covariance
  rw [variance_eq_integral Xi,variance_eq_integral Xj,marg1 v,marg2 v]
  change (∫ ω, w (ri ω) * w (rj ω) ∂L) /
    Real.sqrt ((∫ ω, (w (ri ω))^2 ∂L) * (∫ ω, (w (rj ω))^2 ∂L)) = _
  rw [marg1 (fun a => (w a)^2), marg2 (fun a => (w a)^2), moments (fun a b => w a * w b)]
  simp only [← Finset.mul_sum,wsum,mul_zero,Finset.sum_const_zero,zero_add,← sq]
  change c * Q / Real.sqrt ((Q / N)^2) = _
  rw [Real.sqrt_sq (div_pos qpos hN).le]
  have hc : c = 1 / ((N:ℝ) * (N+1)) := by
    apply (eq_div_iff (mul_pos hN hN1).ne').2
    calc
      _ = c * ((N:ℝ)+1) * N := by ring
      _ = _ := by rw [scale]; field_simp
  rw [hc]
  have hn2 : (n:ℝ)+2 = (N:ℝ)+1 := by simp [N]; ring
  rw [hn2]
  field_simp

end ConformalOutlierTesting
