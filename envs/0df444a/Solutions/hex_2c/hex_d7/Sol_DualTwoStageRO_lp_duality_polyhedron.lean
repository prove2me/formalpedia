-- Prove2me | solution 1 for DualTwoStageRO.lp_duality_polyhedron
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T08:00:52.323736+00:00
-- url     : https://prove2.me/submissions/b8e9a41c-80cd-499e-a490-30fceb39d674

import Mathlib

open Matrix

private abbrev Euc (p : ℕ) := EuclideanSpace ℝ (Fin (p + 1))

private noncomputable def mkEuc {p : ℕ} (u : Fin p → ℝ) (z : ℝ) : Euc p :=
  (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm (Fin.snoc u z)

private lemma euc_sum_apply {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Euc p) (i : Fin (p + 1)) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma mkEuc_castSucc {p : ℕ} (u : Fin p → ℝ) (z : ℝ) (k : Fin p) :
    mkEuc u z (Fin.castSucc k) = u k := by
  simp [mkEuc, EuclideanSpace.equiv, Fin.snoc_castSucc]

private lemma mkEuc_last {p : ℕ} (u : Fin p → ℝ) (z : ℝ) :
    mkEuc u z (Fin.last p) = z := by
  simp [mkEuc, EuclideanSpace.equiv, Fin.snoc_last]

private lemma inner_mkEuc_right {p : ℕ} (u : Fin p → ℝ) (z : ℝ) (y : Euc p) :
    inner ℝ (mkEuc u z) y = (∑ k : Fin p, u k * y (Fin.castSucc k)) + z * y (Fin.last p) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.inner_apply, mkEuc_castSucc, mul_comm]
  · rw [Real.inner_apply, mkEuc_last, mul_comm]

private def coneSet {E : Type*} [AddCommMonoid E] [Module ℝ E] {m : ℕ} (v : Fin m → E) : Set E :=
  {x | ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = x}

private lemma coneSet_caratheodory {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (v : Fin m → E) {x : E} (hx : x ∈ coneSet v) :
    ∃ (s : Finset (Fin m)) (w : Fin m → ℝ),
      LinearIndependent ℝ (fun i : s => v i) ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i ∉ s, w i = 0) ∧ ∑ i, w i • v i = x := by
  have hmain : ∀ k : ℕ, ∀ (w : Fin m → ℝ),
      (∀ i, 0 ≤ w i) → (Finset.univ.filter (fun i => w i ≠ 0)).card = k → ∑ i, w i • v i = x →
      ∃ (s : Finset (Fin m)) (w' : Fin m → ℝ),
        LinearIndependent ℝ (fun i : s => v i) ∧
        (∀ i, 0 ≤ w' i) ∧ (∀ i ∉ s, w' i = 0) ∧ ∑ i, w' i • v i = x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro w hw0 hcard hsum
      set s : Finset (Fin m) := Finset.univ.filter (fun i => w i ≠ 0)
      by_cases hli : LinearIndependent ℝ (fun i : s => v i)
      · refine ⟨s, w, hli, hw0, fun i hi => ?_, hsum⟩
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      · obtain ⟨a0, ha0_sum, i0, hi0_ne⟩ := Fintype.not_linearIndependent_iff.mp hli
        have hpos_ex : ∃ (a : s → ℝ), (∑ i : s, a i • v i = 0) ∧ ∃ i₀ : s, 0 < a i₀ := by
          rcases lt_or_gt_of_ne hi0_ne with hneg | hpos
          · refine ⟨-a0, ?_, i0, neg_pos.mpr hneg⟩
            simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ha0_sum, neg_zero]
          · exact ⟨a0, ha0_sum, i0, hpos⟩
        rcases hpos_ex with ⟨a, ha_sum, ⟨i0, hi0_s⟩, hi0_pos⟩
        let a' : Fin m → ℝ := fun i => if hi : i ∈ s then a ⟨i, hi⟩ else 0
        have ha'_sum : ∑ i, a' i • v i = 0 := by
          have h1 : ∑ i, a' i • v i = ∑ i ∈ s, a' i • v i := by
            refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
            simp [a', hi]
          have h2 : ∑ i ∈ s, a' i • v i = ∑ i : s, a i • v i := by
            rw [← Finset.sum_coe_sort s (fun i => a' i • v i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [a', i.2]
          rw [h1, h2, ha_sum]
        let tset : Finset (Fin m) := s.filter (fun i => 0 < a' i)
        have htset_ne : tset.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0_s, by simp [a', hi0_s, hi0_pos]⟩⟩
        let vals : Finset ℝ := tset.image (fun i => w i / a' i)
        have hvals_ne : vals.Nonempty := htset_ne.image _
        set t : ℝ := vals.min' hvals_ne
        obtain ⟨idrop, hidrop_mem, hidrop_eq⟩ := Finset.mem_image.mp (vals.min'_mem hvals_ne)
        have hidrop_s : idrop ∈ s := (Finset.mem_filter.mp hidrop_mem).1
        have hidrop_apos : 0 < a' idrop := (Finset.mem_filter.mp hidrop_mem).2
        have hidrop_wpos : 0 < w idrop :=
          lt_of_le_of_ne (hw0 idrop) (Ne.symm (Finset.mem_filter.mp hidrop_s).2)
        have ht_eq : t = w idrop / a' idrop := hidrop_eq.symm
        have ht_pos : 0 < t := by
          rw [ht_eq]
          exact div_pos hidrop_wpos hidrop_apos
        let w' : Fin m → ℝ := fun i => w i - t * a' i
        have hw'0 : ∀ i, 0 ≤ w' i := fun i => by
          dsimp [w']
          by_cases his : i ∈ s
          · by_cases hia : 0 < a' i
            · have hit : i ∈ tset := Finset.mem_filter.mpr ⟨his, hia⟩
              have ht_le : t ≤ w i / a' i := Finset.min'_le vals _ (Finset.mem_image_of_mem _ hit)
              have hmul : t * a' i ≤ w i := (le_div_iff₀ hia).mp ht_le
              linarith
            · have hia' : a' i ≤ 0 := le_of_not_gt hia
              have hmul : t * a' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hia'
              linarith [hw0 i]
          · have hwi0 : w i = 0 := by
              by_contra hne
              exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [a', his, hwi0]
        have hw'_drop : w' idrop = 0 := by
          dsimp [w']
          rw [ht_eq]
          field_simp [hidrop_apos.ne']
          ring
        have hs'_sub : Finset.univ.filter (fun i => w' i ≠ 0) ⊆ s.erase idrop := by
          intro i hi
          have hi_ne : w' i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hi_neq_drop : i ≠ idrop := by
            intro heq; subst heq; exact hi_ne hw'_drop
          refine Finset.mem_erase.mpr ⟨hi_neq_drop, ?_⟩
          by_contra his
          have hwi0 : w i = 0 := by
            by_contra hne
            exact his (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          exact hi_ne (by simp [w', a', his, hwi0])
        have hcard_lt : (Finset.univ.filter (fun i => w' i ≠ 0)).card < k := by
          have h1 : (Finset.univ.filter (fun i => w' i ≠ 0)).card ≤ (s.erase idrop).card :=
            Finset.card_le_card hs'_sub
          have h2 : (s.erase idrop).card < s.card := Finset.card_erase_lt_of_mem hidrop_s
          exact lt_of_le_of_lt h1 (hcard ▸ h2)
        have hsum' : ∑ i, w' i • v i = x := by
          calc ∑ i, w' i • v i
              = ∑ i, (w i • v i - (t * a' i) • v i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                dsimp [w']; rw [sub_smul]
            _ = (∑ i, w i • v i) - ∑ i, t • (a' i • v i) := by
                rw [Finset.sum_sub_distrib]
                congr 1
                refine Finset.sum_congr rfl fun i _ => (smul_smul t (a' i) (v i)).symm
            _ = x - t • ∑ i, a' i • v i := by
                rw [hsum, ← Finset.smul_sum]
            _ = x := by rw [ha'_sum, smul_zero, sub_zero]
        exact ih _ hcard_lt w' hw'0 rfl hsum'
  rcases hx with ⟨w, hw0, hsum⟩
  exact hmain _ w hw0 rfl hsum

private lemma isClosed_coneSet {p m : ℕ} (v : Fin m → Euc p) : IsClosed (coneSet v) := by
  classical
  let good : Finset (Finset (Fin m)) :=
    Finset.univ.filter (fun s : Finset (Fin m) => LinearIndependent ℝ (fun i : s => v i))
  let piece : Finset (Fin m) → Set (Euc p) := fun s =>
    (fun u : s → ℝ => ∑ i : s, u i • v i) '' {u : s → ℝ | ∀ i, 0 ≤ u i}
  have hpiece_closed : ∀ s ∈ good, IsClosed (piece s) := by
    intro s hs
    have hli : LinearIndependent ℝ (fun i : s => v i) := (Finset.mem_filter.mp hs).2
    let L : (s → ℝ) →ₗ[ℝ] Euc p :=
      { toFun := fun u => ∑ i : s, u i • v i
        map_add' := fun u₁ u₂ => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r u => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hker : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro u hu
      ext i
      exact Fintype.linearIndependent_iff.mp hli u hu i
    have hcl_map : IsClosedMap L := (LinearMap.isClosedEmbedding_of_injective hker).isClosedMap
    have hO_closed : IsClosed ({u : s → ℝ | ∀ i, 0 ≤ u i}) := by
      rw [show {u : s → ℝ | ∀ i, 0 ≤ u i} = ⋂ i : s, {u : s → ℝ | 0 ≤ u i} by ext; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact hcl_map _ hO_closed
  have heq : coneSet v = ⋃ s ∈ good, piece s := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, w, hli, hw0, hzero, hsum⟩ := coneSet_caratheodory v hx
      refine Set.mem_iUnion₂.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hli⟩, ?_⟩
      refine ⟨fun i : s => w i.1, fun i => hw0 i.1, ?_⟩
      have h1 : ∑ i : s, w i.1 • v i.1 = ∑ i ∈ s, w i • v i := Finset.sum_coe_sort s (fun i => w i • v i)
      have h2 : ∑ i ∈ s, w i • v i = ∑ i, w i • v i :=
        Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hzero i hi]
      dsimp only
      rw [h1, h2, hsum]
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨s, _hs, u, hu0, rfl⟩
      refine ⟨fun i => if hi : i ∈ s then u ⟨i, hi⟩ else 0, fun i => ?_, ?_⟩
      · dsimp only
        split_ifs with hi
        · exact hu0 ⟨i, hi⟩
        · exact le_rfl
      have h1 : ∑ i, (if hi : i ∈ s then u ⟨i, hi⟩ else 0) • v i =
          ∑ i ∈ s, (if hi : i ∈ s then u ⟨i, hi⟩ else 0) • v i := by
        refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
        simp [hi]
      rw [h1, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
  rw [heq]
  exact good.finite_toSet.isClosed_biUnion hpiece_closed

theorem solution {nζ p : ℕ} (D : Matrix (Fin p) (Fin nζ) ℝ) (d : Fin p → ℝ)
    (hU : {ζ : Fin nζ → ℝ | 0 ≤ ζ ∧ D *ᵥ ζ = d}.Nonempty) (c : Fin nζ → ℝ) :
    (⨆ ζ ∈ {ζ : Fin nζ → ℝ | 0 ≤ ζ ∧ D *ᵥ ζ = d}, ((c ⬝ᵥ ζ : ℝ) : EReal)) =
      ⨅ lam ∈ {lam : Fin p → ℝ | ∀ j, c j ≤ ∑ k, D k j * lam k}, ((d ⬝ᵥ lam : ℝ) : EReal) := by
  let U : Set (Fin nζ → ℝ) := {ζ | 0 ≤ ζ ∧ D *ᵥ ζ = d}
  let V : Set (Fin p → ℝ) := {lam | ∀ j, c j ≤ ∑ k, D k j * lam k}
  have hweak : ∀ ζ ∈ U, ∀ lam ∈ V, c ⬝ᵥ ζ ≤ d ⬝ᵥ lam := by
    intro ζ hζ lam hlam
    calc c ⬝ᵥ ζ = ∑ j, c j * ζ j := rfl
      _ ≤ ∑ j, (∑ k, D k j * lam k) * ζ j := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlam j) (hζ.1 j)
      _ = ∑ j, ∑ k, (D k j * ζ j) * lam k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ j, (D k j * ζ j) * lam k := Finset.sum_comm
      _ = ∑ k, (D *ᵥ ζ) k * lam k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul]; rfl
      _ = ∑ k, d k * lam k := by rw [hζ.2]
      _ = d ⬝ᵥ lam := rfl
  have hle : (⨆ ζ ∈ U, ((c ⬝ᵥ ζ : ℝ) : EReal)) ≤ ⨅ lam ∈ V, ((d ⬝ᵥ lam : ℝ) : EReal) :=
    iSup₂_le fun ζ hζ => le_iInf₂ fun lam hlam => EReal.coe_le_coe_iff.mpr (hweak ζ hζ lam hlam)
  refine le_antisymm hle ?_
  set LHS : EReal := ⨆ ζ ∈ U, ((c ⬝ᵥ ζ : ℝ) : EReal)
  set RHS : EReal := ⨅ lam ∈ V, ((d ⬝ᵥ lam : ℝ) : EReal)
  by_cases htop : LHS = ⊤
  · rw [htop]; exact le_top
  obtain ⟨ζ₀, hζ₀⟩ := hU
  have hbot : LHS ≠ ⊥ := by
    have hmem : ((c ⬝ᵥ ζ₀ : ℝ) : EReal) ≤ LHS := le_biSup (fun ζ => ((c ⬝ᵥ ζ : ℝ) : EReal)) hζ₀
    intro heq
    rw [heq] at hmem
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hmem)
  set α : ℝ := LHS.toReal
  have hLHS_eq : LHS = (α : EReal) := (EReal.coe_toReal htop hbot).symm
  have hα_ub : ∀ ζ ∈ U, c ⬝ᵥ ζ ≤ α := fun ζ hζ => by
    have hmem : ((c ⬝ᵥ ζ : ℝ) : EReal) ≤ (α : EReal) := by
      rw [← hLHS_eq]
      exact le_biSup (fun ζ' => ((c ⬝ᵥ ζ' : ℝ) : EReal)) hζ
    exact EReal.coe_le_coe_iff.mp hmem
  let v : Fin (nζ + 1) → Euc p := Fin.lastCases (mkEuc 0 (-1)) (fun j => mkEuc (fun k => D k j) (c j))
  have hv_cast : ∀ j : Fin nζ, v (Fin.castSucc j) = mkEuc (fun k => D k j) (c j) := fun j => by
    simp [v]
  have hv_last : v (Fin.last nζ) = mkEuc 0 (-1) := by simp [v]
  let K : ProperCone ℝ (Euc p) :=
    { carrier := coneSet v
      add_mem' := fun {a b} ⟨w₁, hw₁, hsum₁⟩ ⟨w₂, hw₂, hsum₂⟩ =>
        ⟨fun i => w₁ i + w₂ i, fun i => add_nonneg (hw₁ i) (hw₂ i), by
          simp only [add_smul, Finset.sum_add_distrib, hsum₁, hsum₂]⟩
      zero_mem' := ⟨0, fun _ => le_rfl, by simp⟩
      smul_mem' := fun r {x} ⟨w, hw0, hsum⟩ =>
        ⟨fun i => (r : ℝ) * w i, fun i => mul_nonneg r.2 (hw0 i), by
          change (∑ i, ((r : ℝ) * w i) • v i) = (r : ℝ) • x
          rw [← hsum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => (smul_smul (r : ℝ) (w i) (v i)).symm⟩
      isClosed' := isClosed_coneSet v }
  have hdual_eps : ∀ ε : ℝ, 0 < ε → ∃ lam ∈ V, d ⬝ᵥ lam < α + ε := by
    intro ε hε
    let bε : Euc p := mkEuc d (α + ε)
    have hb_not_mem : bε ∉ K := by
      change bε ∉ coneSet v
      rintro ⟨w, hw0, hsum⟩
      let ζ : Fin nζ → ℝ := fun j => w (Fin.castSucc j)
      let t : ℝ := w (Fin.last nζ)
      have hζ0 : 0 ≤ ζ := fun j => hw0 (Fin.castSucc j)
      have ht0 : 0 ≤ t := hw0 (Fin.last nζ)
      have hsum_split : ∑ i : Fin (nζ + 1), w i • v i =
          (∑ j : Fin nζ, ζ j • v (Fin.castSucc j)) + t • v (Fin.last nζ) :=
        Fin.sum_univ_castSucc (fun i => w i • v i)
      rw [hsum_split] at hsum
      have hDζ : D *ᵥ ζ = d := by
        ext k
        have hcoord := congrArg (fun x : Euc p => x (Fin.castSucc k)) hsum
        have hlhs : ((∑ j : Fin nζ, ζ j • v (Fin.castSucc j)) + t • v (Fin.last nζ))
            (Fin.castSucc k) = (D *ᵥ ζ) k := by
          rw [PiLp.add_apply, euc_sum_apply]
          simp only [PiLp.smul_apply, smul_eq_mul, hv_cast, hv_last, mkEuc_castSucc,
            Pi.zero_apply, mul_zero, add_zero]
          simp only [mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hrhs : bε (Fin.castSucc k) = d k := mkEuc_castSucc d (α + ε) k
        linarith
      have hcζ : c ⬝ᵥ ζ - t = α + ε := by
        have hcoord := congrArg (fun x : Euc p => x (Fin.last p)) hsum
        have hlhs : ((∑ j : Fin nζ, ζ j • v (Fin.castSucc j)) + t • v (Fin.last nζ))
            (Fin.last p) = c ⬝ᵥ ζ - t := by
          rw [PiLp.add_apply, euc_sum_apply]
          simp only [PiLp.smul_apply, smul_eq_mul, hv_cast, hv_last, mkEuc_last]
          have hcdot : ∑ j : Fin nζ, ζ j * c j = c ⬝ᵥ ζ := by
            unfold dotProduct; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hcdot]; ring
        have hrhs : bε (Fin.last p) = α + ε := mkEuc_last d (α + ε)
        linarith
      have hle_α : c ⬝ᵥ ζ ≤ α := hα_ub ζ ⟨hζ0, hDζ⟩
      linarith
    obtain ⟨y, hyK, hyb⟩ := ProperCone.hyperplane_separation' K hb_not_mem
    let μ : Fin p → ℝ := fun k => y (Fin.castSucc k)
    let γ : ℝ := y (Fin.last p)
    have hv_last_mem : v (Fin.last nζ) ∈ K := by
      change v (Fin.last nζ) ∈ coneSet v
      refine ⟨Pi.single (Fin.last nζ) 1, fun i => ?_, by simp⟩
      by_cases hi : i = Fin.last nζ <;> simp [hi]
    have hγ_le0 : γ ≤ 0 := by
      have h0 := hyK _ hv_last_mem
      rw [hv_last, inner_mkEuc_right] at h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul,
        Left.nonneg_neg_iff] at h0
      exact h0
    have hv_cast_mem : ∀ j : Fin nζ, v (Fin.castSucc j) ∈ K := fun j => by
      change v (Fin.castSucc j) ∈ coneSet v
      refine ⟨Pi.single (Fin.castSucc j) 1, fun i => ?_, by simp⟩
      by_cases hi : i = Fin.castSucc j <;> simp [hi]
    have hγ_lt0 : γ < 0 := by
      refine lt_of_le_of_ne hγ_le0 ?_
      intro hγ0
      have hx0_mem : (∑ j : Fin nζ, ζ₀ j • v (Fin.castSucc j)) ∈ K := by
        change (∑ j : Fin nζ, ζ₀ j • v (Fin.castSucc j)) ∈ coneSet v
        refine ⟨Fin.lastCases 0 ζ₀, fun i => ?_, ?_⟩
        · cases i using Fin.lastCases with
          | last => simp
          | cast j => simp; exact hζ₀.1 j
        · rw [Fin.sum_univ_castSucc]
          simp
      have hx0_eq : (∑ j : Fin nζ, ζ₀ j • v (Fin.castSucc j)) = mkEuc d (c ⬝ᵥ ζ₀) := by
        apply PiLp.ext
        intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [euc_sum_apply, mkEuc_last]
          simp only [PiLp.smul_apply, smul_eq_mul, hv_cast, mkEuc_last]
          unfold dotProduct
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        · intro k
          rw [euc_sum_apply, mkEuc_castSucc]
          simp only [PiLp.smul_apply, smul_eq_mul, hv_cast, mkEuc_castSucc]
          have hk : ∑ x : Fin nζ, ζ₀ x * D k x = (D *ᵥ ζ₀) k := by
            simp only [mulVec, dotProduct]
            exact Finset.sum_congr rfl fun x _ => mul_comm _ _
          rw [hk, hζ₀.2]
      have hx0_inn : 0 ≤ inner ℝ (mkEuc d (c ⬝ᵥ ζ₀)) y := hx0_eq ▸ hyK _ hx0_mem
      rw [inner_mkEuc_right] at hx0_inn
      rw [inner_mkEuc_right] at hyb
      have hγ' : y (Fin.last p) = 0 := hγ0
      rw [hγ', mul_zero, add_zero] at hx0_inn hyb
      linarith
    have hmγ_pos : 0 < -γ := neg_pos.mpr hγ_lt0
    let lam : Fin p → ℝ := fun k => μ k / (-γ)
    refine ⟨lam, fun j => ?_, ?_⟩
    · have hj := hyK _ (hv_cast_mem j)
      rw [hv_cast, inner_mkEuc_right] at hj
      have hj' : -(c j * γ) ≤ ∑ k : Fin p, D k j * μ k := by linarith
      have hmul : c j * (-γ) ≤ ∑ k : Fin p, D k j * μ k := by linarith
      have hdiv : c j ≤ (∑ k : Fin p, D k j * μ k) / (-γ) := (le_div_iff₀ hmγ_pos).mpr hmul
      refine hdiv.trans_eq ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by dsimp [lam]; ring
    · rw [inner_mkEuc_right] at hyb
      have hdot : d ⬝ᵥ lam = (∑ k : Fin p, d k * μ k) / (-γ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by dsimp [lam, μ]; ring
      rw [hdot, div_lt_iff₀ hmγ_pos]
      change ∑ k : Fin p, d k * y (Fin.castSucc k) < (α + ε) * (-y (Fin.last p))
      linarith
  obtain ⟨lam₁, hlam₁_mem, hlam₁_lt⟩ := hdual_eps 1 zero_lt_one
  have hRHS_ne_top : RHS ≠ ⊤ := by
    have hmem : RHS ≤ ((d ⬝ᵥ lam₁ : ℝ) : EReal) :=
      biInf_le (fun lam => ((d ⬝ᵥ lam : ℝ) : EReal)) hlam₁_mem
    intro heq
    rw [heq] at hmem
    exact EReal.coe_ne_top _ (top_le_iff.mp hmem)
  by_cases hRHS_bot : RHS = ⊥
  · rw [hRHS_bot]; exact bot_le
  have hRHS_eq : RHS = (RHS.toReal : EReal) := (EReal.coe_toReal hRHS_ne_top hRHS_bot).symm
  rw [hRHS_eq, hLHS_eq, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨lam, hlam_mem, hlam_lt⟩ := hdual_eps ε hε
  have hmem : (RHS.toReal : EReal) ≤ ((d ⬝ᵥ lam : ℝ) : EReal) := by
    rw [← hRHS_eq]
    exact biInf_le (fun lam' => ((d ⬝ᵥ lam' : ℝ) : EReal)) hlam_mem
  exact (EReal.coe_le_coe_iff.mp hmem).trans hlam_lt.le
