-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T15:00:03.235367+00:00
-- url     : https://prove2.me/submissions/68ae9686-2fdd-4e48-a4b5-79215e92bd56

import Definitions.hex_7b.hex_88.Def_AlmostLinSubsetSum_Main_Geometry

set_option autoImplicit false


open AlmostLinSubsetSum.Main MeasureTheory
open scoped BigOperators Pointwise ENNReal

private theorem line_boundary {K : Set ℝ} (hK : IsCompact K) (hcv : Convex ℝ K)
    (s : ℝ) (hs : 0 ≤ s) :
    volume {x | x ∈ K ∧ ¬ (x - s ∈ K ∧ x + s ∈ K)} ≤ ENNReal.ofReal (2 * s) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlo := hK.sInf_mem hne
  have hhi := hK.sSup_mem hne
  have hbound : {x | x ∈ K ∧ ¬ (x - s ∈ K ∧ x + s ∈ K)} ⊆
      Set.Icc (sInf K) (sInf K + s) ∪ Set.Icc (sSup K - s) (sSup K) := by
    rintro x ⟨hx, hn⟩
    have hl := csInf_le hK.bddBelow hx
    have hh := le_csSup hK.bddAbove hx
    by_cases h₁ : x ≤ sInf K + s
    · exact Or.inl ⟨hl, h₁⟩
    by_cases h₂ : sSup K - s ≤ x
    · exact Or.inr ⟨h₂, hh⟩
    exfalso
    apply hn
    constructor
    · exact hcv.ordConnected.out hlo hhi ⟨by linarith, by linarith⟩
    · exact hcv.ordConnected.out hlo hhi ⟨by linarith, by linarith⟩
  calc
    _ ≤ _ := measure_mono hbound
    _ ≤ volume (Set.Icc (sInf K) (sInf K + s)) +
        volume (Set.Icc (sSup K - s) (sSup K)) := measure_union_le _ _
    _ = _ := by
      rw [Real.volume_Icc, Real.volume_Icc]
      rw [show sInf K + s - sInf K = s by ring, show sSup K - (sSup K - s) = s by ring,
        ← ENNReal.ofReal_add hs hs]
      congr 1
      ring

private theorem coordinate_boundary {n : ℕ} (K : Set (Fin (n + 1) → ℝ))
    (hc : IsClosed K) (hcv : Convex ℝ K)
    (a b : Fin (n + 1) → ℝ) (hbox : K ⊆ Set.Icc a b) (j : Fin (n + 1))
    (s : ℝ) (hs : 0 ≤ s) :
    volume {x | x ∈ K ∧ ¬ (x - Pi.single j s ∈ K ∧ x + Pi.single j s ∈ K)} ≤
      ENNReal.ofReal (2 * s) * ∏ i : Fin n, ENNReal.ofReal (b (j.succAbove i) - a (j.succAbove i)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  let T : Set (Fin (n + 1) → ℝ) :=
    {x | x ∈ K ∧ ¬ (x - Pi.single j s ∈ K ∧ x + Pi.single j s ∈ K)}
  have hT : MeasurableSet T := by
    have hs₁ : Continuous (fun x : Fin (n + 1) → ℝ => x - Pi.single j s) :=
      continuous_id.sub continuous_const
    have hs₂ : Continuous (fun x : Fin (n + 1) → ℝ => x + Pi.single j s) :=
      continuous_id.add continuous_const
    change MeasurableSet (K \ ((fun x => x - Pi.single j s) ⁻¹' K ∩
      (fun x => x + Pi.single j s) ⁻¹' K))
    exact hc.measurableSet.diff ((hc.preimage hs₁).inter (hc.preimage hs₂)).measurableSet
  have hvol : volume T = (volume.prod volume) (e.symm ⁻¹' T) :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm e
      |>.measure_preimage hT.nullMeasurableSet).symm
  rw [hvol, Measure.prod_apply_symm (e.symm.measurable hT)]
  let Q : Set (Fin n → ℝ) := Set.Icc (fun i => a (j.succAbove i)) (fun i => b (j.succAbove i))
  have hQ : MeasurableSet Q := measurableSet_Icc
  let f (z : Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ := j.insertNth (α := fun _ => ℝ) t z
  have he (z : Fin n → ℝ) (t : ℝ) : e.symm (t, z) = f z t := rfl
  have hadd (z : Fin n → ℝ) (t r : ℝ) : f z (t + r) = f z t + Pi.single j r := by
    ext i
    refine j.succAboveCases ?_ (fun k => ?_) i
    · simp [f]
    · simp [f, Pi.single_eq_of_ne (j.succAbove_ne k)]
  have hsub (z : Fin n → ℝ) (t : ℝ) : f z (t - s) = f z t - Pi.single j s := by
    ext i
    refine j.succAboveCases ?_ (fun k => ?_) i
    · simp [f]
    · simp [f, Pi.single_eq_of_ne (j.succAbove_ne k)]
  have bound (z : Fin n → ℝ) :
      volume ((fun t : ℝ => (t, z)) ⁻¹' (e.symm ⁻¹' T)) ≤
        Q.indicator (fun _ => ENNReal.ofReal (2 * s)) z := by
    let L := f z ⁻¹' K
    have heL : ((fun t : ℝ => (t, z)) ⁻¹' (e.symm ⁻¹' T)) =
        {t | t ∈ L ∧ ¬ (t - s ∈ L ∧ t + s ∈ L)} := by
      ext t
      change (f z t ∈ K ∧ ¬ (f z t - Pi.single j s ∈ K ∧ f z t + Pi.single j s ∈ K)) ↔
        (f z t ∈ K ∧ ¬ (f z (t - s) ∈ K ∧ f z (t + s) ∈ K))
      rw [hsub, hadd]
    rw [heL]
    by_cases hz : z ∈ Q
    · rw [Set.indicator_of_mem hz]
      have hLsub : L ⊆ Set.Icc (a j) (b j) := by
        intro t ht
        have ht' := hbox ht
        exact ⟨by simpa [f] using ht'.1 j, by simpa [f] using ht'.2 j⟩
      have hLf : Continuous (f z) := by
        apply continuous_pi
        intro i
        refine j.succAboveCases ?_ (fun k => ?_) i
        · change Continuous (fun t : ℝ => j.insertNth (α := fun _ => ℝ) t z j)
          simp only [Fin.insertNth_apply_same]
          change Continuous (id : ℝ → ℝ)
          exact continuous_id
        · simpa [f] using (continuous_const : Continuous fun _ : ℝ => z k)
      have hLc : Convex ℝ L := by
        intro x hx y hy t u ht hu htu
        change f z (t • x + u • y) ∈ K
        have h := hcv hx hy ht hu htu
        have heq : f z (t • x + u • y) = t • f z x + u • f z y := by
          ext i
          refine j.succAboveCases ?_ (fun k => ?_) i
          · simp [f]
          · simp only [f, Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← add_mul, htu, one_mul]
        rwa [heq]
      exact line_boundary (isCompact_Icc.of_isClosed_subset (hc.preimage hLf) hLsub) hLc s hs
    · rw [Set.indicator_of_notMem hz]
      have empty : L = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ht
        apply hz
        have hb' := hbox ht
        exact ⟨fun k => by simpa [f] using hb'.1 (j.succAbove k),
          fun k => by simpa [f] using hb'.2 (j.succAbove k)⟩
      simp [empty]
  calc
    _ ≤ ∫⁻ z, Q.indicator (fun _ => ENNReal.ofReal (2 * s)) z := lintegral_mono bound
    _ = _ := by rw [lintegral_indicator_const hQ, Real.volume_Icc_pi]

private def perturbations {n : ℕ} (δ : Fin n → ℝ) (S : Finset (Fin n)) :
    Set (Fin n → ℝ) := {v | (∀ j ∈ S, |v j| ≤ δ j) ∧ ∀ j ∉ S, v j = 0}

private def erode {n : ℕ} (K : Set (Fin n → ℝ)) (δ : Fin n → ℝ) (S : Finset (Fin n)) :
    Set (Fin n → ℝ) := {x | ∀ v ∈ perturbations δ S, x + v ∈ K}

private theorem erode_closed {n : ℕ} {K : Set (Fin n → ℝ)} (hc : IsClosed K)
    (δ : Fin n → ℝ) (S : Finset (Fin n)) : IsClosed (erode K δ S) := by
  have he : erode K δ S = ⋂ v : perturbations δ S, (fun x => x + v.val) ⁻¹' K := by
    ext x
    simp [erode]
  rw [he]
  exact isClosed_iInter fun v => hc.preimage (by fun_prop)

private theorem erode_convex {n : ℕ} {K : Set (Fin n → ℝ)} (hc : Convex ℝ K)
    (δ : Fin n → ℝ) (S : Finset (Fin n)) : Convex ℝ (erode K δ S) := by
  intro x hx y hy a b ha hb hab v hv
  have h := hc (hx v hv) (hy v hv) ha hb hab
  have he : a • (x + v) + b • (y + v) = (a • x + b • y) + v := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  exact he ▸ h

private theorem erode_subset {n : ℕ} (K : Set (Fin n → ℝ)) (δ : Fin n → ℝ)
    (hd : ∀ j, 0 ≤ δ j) (S : Finset (Fin n)) : erode K δ S ⊆ K := by
  intro x hx
  simpa using hx 0 ⟨fun j _ => by simpa using hd j, fun _ _ => rfl⟩

private theorem erode_insert {n : ℕ} (K : Set (Fin n → ℝ)) (hc : Convex ℝ K)
    (δ : Fin n → ℝ) (hd : ∀ j, 0 < δ j) (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) :
    ∀ x : Fin n → ℝ, x - Pi.single j (δ j) ∈ erode K δ S →
      x + Pi.single j (δ j) ∈ erode K δ S → x ∈ erode K δ (insert j S) := by
  intro x hm hp v hv
  let t := v j
  let a := (δ j - t) / (2 * δ j)
  let b := (δ j + t) / (2 * δ j)
  have ht := abs_le.mp (hv.1 j (Finset.mem_insert_self j S))
  have hD : 0 < 2 * δ j := mul_pos (by norm_num) (hd j)
  have ha : 0 ≤ a := div_nonneg (by linarith [ht.2]) hD.le
  have hb : 0 ≤ b := div_nonneg (by linarith [ht.1]) hD.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, show δ j - t + (δ j + t) = 2 * δ j by ring, div_self hD.ne']
  let u := v - Pi.single j t
  have hu : u ∈ perturbations δ S := by
    constructor
    · intro k hk
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simpa [u, Pi.single_eq_of_ne hkj] using hv.1 k (Finset.mem_insert_of_mem hk)
    · intro k hk
      by_cases hkj : k = j
      · subst k
        simp [u, t]
      · have h' := hv.2 k (by simp [hkj, hk])
        simp [u, h', Pi.single_eq_of_ne hkj]
  have h := erode_convex hc δ S hm hp ha hb hab
  have he : a • (x - Pi.single j (δ j)) + b • (x + Pi.single j (δ j)) = x + Pi.single j t := by
    ext k
    by_cases hkj : k = j
    · subst k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      dsimp [a, b]
      field_simp [hD.ne', (hd j).ne']
      <;> ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hkj, sub_zero, add_zero]
      rw [← add_mul, hab, one_mul]
  rw [he] at h
  have hw := h u hu
  have heq : x + Pi.single j t + u = x + v := by simp [u]
  exact heq ▸ hw

private theorem box_dilate {n : ℕ} (q : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    dilate c (box q) = Set.Icc (fun j => -(c * q j)) (fun j => c * q j) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun j => by
      change -(c * q j) ≤ c * y j
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (abs_le.mp (hy j)).1 hc.le,
      fun j => mul_le_mul_of_nonneg_left (abs_le.mp (hy j)).2 hc.le⟩
  · rintro ⟨hl, hr⟩
    refine ⟨fun j => x j / c, fun j => ?_, ?_⟩
    · rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
      exact abs_le.mpr ⟨by simpa [mul_comm] using hl j, by simpa [mul_comm] using hr j⟩
    · ext j
      change c * (x j / c) = x j
      field_simp

private theorem zonotope_compact_convex {ι : Type*} {d : ℕ}
    (I : Finset ι) (v : ι → Fin d → ℝ) :
    IsCompact (zonotope I v) ∧ Convex ℝ (zonotope I v) := by
  classical
  let L : (I → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.mulVecLin (fun j (i : I) => v i j)
  have hL (c : I → ℝ) : L c = ∑ i : I, c i • v i := by
    ext j
    change (∑ i : I, v i j * c i) = (∑ i : I, c i • v i) j
    simp [Finset.sum_apply, Pi.smul_apply, mul_comm]
  have he : zonotope I v = L '' Set.Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => c i, ⟨fun i => (hc i i.property).1, fun i => (hc i i.property).2⟩, ?_⟩
      rw [hL]
      exact I.sum_finset_coe (fun i => c i • v i)
    · rintro ⟨c, ⟨h₁, h₂⟩, rfl⟩
      let b := Subtype.val.extend c 0
      refine ⟨b, fun i hi => ?_, ?_⟩
      · rw [show b i = c ⟨i, hi⟩ from Subtype.val_injective.extend_apply c 0 ⟨i, hi⟩]
        exact ⟨h₁ _, h₂ _⟩
      · rw [hL, ← I.sum_finset_coe (fun i => b i • v i)]
        apply Finset.sum_congr rfl
        intro i _
        rw [show b i = c i from Subtype.val_injective.extend_apply c 0 i]
  rw [he]
  exact ⟨isCompact_Icc.image L.continuous_of_finiteDimensional, (convex_Icc _ _).linear_image L⟩


theorem solution {ι : Type*} {d : ℕ} (hd : 1 ≤ d) (I : Finset ι) (v : ι → Fin d → ℤ)
    (q : Fin d → ℝ) (hq : ∀ j, 1 ≤ q j) (τ : ℕ) (hτ : 1 ≤ τ) (o : Fin d → ℤ)
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 10)
    (B : Set (Fin d → ℝ))
    (hB : ∀ p ∈ B, IsBoundaryCenter (zonotope I (fun i => toReal (v i))) q o η τ p) :
    MeasureTheory.volume (⋃ p ∈ B,
        AlmostLinSubsetSum.Main.translate p (macbeathM (shellBody (zonotope I (fun i => toReal (v i))) q o η τ) p)) ≤
      ENNReal.ofReal (50 * d * 3 ^ (d - 1) * η) *
        MeasureTheory.volume (dilate (τ : ℝ) (box q)) := by
  classical
  rcases d with _ | n
  · omega
  let Z := zonotope I (fun i => toReal (v i))
  let K := shellBody Z q o η τ
  let R (j : Fin (n + 1)) := (τ : ℝ) * q j
  let δ (j : Fin (n + 1)) := 50 * η * R j
  let small := dilate (10 * η * (τ : ℝ)) (box q)
  let a (j : Fin (n + 1)) := toReal o j - 3 * R j
  let b (j : Fin (n + 1)) := toReal o j + 3 * R j
  have ht : 0 < (τ : ℝ) := by exact_mod_cast (show 0 < τ by omega)
  have hR (j : Fin (n + 1)) : 0 < R j := mul_pos ht (lt_of_lt_of_le zero_lt_one (hq j))
  have hδ (j : Fin (n + 1)) : 0 < δ j := by
    exact mul_pos (by positivity) (hR j)
  have hr : K = (Z + small) ∩ Set.Icc a b := by
    have htrans : AlmostLinSubsetSum.Main.translate (toReal o) (dilate (3 * (τ : ℝ)) (box q)) = Set.Icc a b := by
      rw [box_dilate q (by positivity)]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨fun j => by have := hy.1 j; dsimp [a, R] at *; change _ ≤ toReal o j + y j; linarith,
          fun j => by have := hy.2 j; dsimp [b, R] at *; change toReal o j + y j ≤ _; linarith⟩
      · rintro ⟨hl, hh⟩
        refine ⟨x - toReal o, ⟨fun j => ?_, fun j => ?_⟩, by abel⟩
        · have h := hl j
          change -(3 * (τ : ℝ) * q j) ≤ x j - toReal o j
          dsimp [a, R] at h
          linarith
        · have h := hh j
          change x j - toReal o j ≤ 3 * (τ : ℝ) * q j
          dsimp [b, R] at h
          linarith
    unfold K shellBody
    rw [htrans]
    ext x
    exact (and_congr (by
      constructor
      · rintro ⟨u, hu, v, hv, eq⟩
        exact Set.mem_add.mpr ⟨u, hu, v, hv, eq.symm⟩
      · rintro ⟨u, hu, v, hv, eq⟩
        exact ⟨u, hu, v, hv, eq.symm⟩) Iff.rfl)
  obtain ⟨hZk, hZv⟩ := zonotope_compact_convex I (fun i => toReal (v i))
  have hsbox : small = Set.Icc (fun j => -(10 * η * τ * q j)) (fun j => 10 * η * τ * q j) :=
    box_dilate q (by positivity)
  have hsk : IsCompact small := hsbox ▸ isCompact_Icc
  have hsc : Convex ℝ small := hsbox ▸ convex_Icc _ _
  have hKc : IsClosed K := by rw [hr]; exact (hZk.add hsk).isClosed.inter isClosed_Icc
  have hKv : Convex ℝ K := by rw [hr]; exact (hZv.add hsc).inter (convex_Icc _ _)
  have hKb : K ⊆ Set.Icc a b := by rw [hr]; exact Set.inter_subset_right
  let ν := volume (dilate (τ : ℝ) (box q))
  have hν : ν = ∏ j, ENNReal.ofReal (2 * R j) := by
    dsimp only [ν]
    rw [box_dilate q ht, Real.volume_Icc_pi]
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    dsimp [R]
    ring
  let c := ENNReal.ofReal (50 * η * 3 ^ n) * ν
  have step (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (hj : j ∉ S) :
      volume (erode K δ S \ erode K δ (insert j S)) ≤ c := by
    apply le_trans (measure_mono ?_) (coordinate_boundary _ (erode_closed hKc δ S)
      (erode_convex hKv δ S) a b ((erode_subset K δ (fun j => (hδ j).le) S).trans hKb) j
      (δ j) (hδ j).le |>.trans ?_)
    · rintro x ⟨hx, hn⟩
      exact ⟨hx, fun hh => hn (erode_insert K hKv δ hδ S j hj x hh.1 hh.2)⟩
    · have hjv : ENNReal.ofReal (2 * δ j) =
          ENNReal.ofReal (50 * η) * ENNReal.ofReal (2 * R j) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [δ]
        ring
      have hv (i : Fin n) : ENNReal.ofReal (b (j.succAbove i) - a (j.succAbove i)) =
          ENNReal.ofReal 3 * ENNReal.ofReal (2 * R (j.succAbove i)) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        dsimp [a, b]
        ring
      simp_rw [hjv, hv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      apply le_of_eq
      dsimp [c]
      rw [hν, j.prod_univ_succAbove]
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (50 * η : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (50 : ℝ)),
        ENNReal.ofReal_pow (by norm_num : 0 ≤ (3 : ℝ))]
      ac_rfl
  have shell (S : Finset (Fin (n + 1))) :
      volume (K \ erode K δ S) ≤ (S.card : ℝ≥0∞) * c := by
    induction S using Finset.induction_on with
    | empty =>
      have he : erode K δ ∅ = K := by
        apply Set.Subset.antisymm (erode_subset K δ (fun j => (hδ j).le) ∅)
        intro x hx v hv
        have : v = 0 := funext fun j => hv.2 j (by simp)
        simpa [this] using hx
      simp [he]
    | insert j S hj ih =>
      have hss : K \ erode K δ (insert j S) ⊆
          (K \ erode K δ S) ∪ (erode K δ S \ erode K δ (insert j S)) := by
        intro x hx
        by_cases h : x ∈ erode K δ S
        · exact Or.inr ⟨h, hx.2⟩
        · exact Or.inl ⟨hx.1, h⟩
      calc
        _ ≤ _ := measure_mono hss
        _ ≤ _ := measure_union_le _ _
        _ ≤ _ := add_le_add ih (step S j hj)
        _ = _ := by rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have subshell :
      (⋃ p ∈ B, AlmostLinSubsetSum.Main.translate p (macbeathM K p)) ⊆ K \ erode K δ Finset.univ := by
    intro y hy
    obtain ⟨p, hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hp, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    have hz' : p + z ∈ K ∧ p - z ∈ K := hz
    refine ⟨hz'.1, ?_⟩
    obtain ⟨hpZ, _, hbad⟩ := hB p hp
    obtain ⟨x, hx, hnx⟩ := Set.not_subset.mp hbad
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨f, w, hwZ, hwX⟩ := geometric_hahn_banach_closed_point hZv hZk.isClosed hnx
    have hfn : (f '' small).Nonempty := ⟨f v, v, hv, rfl⟩
    have hfc := hsk.image f.continuous
    obtain ⟨u, hu, huF⟩ := hfc.sSup_mem hfn
    have hfmax (l : Fin (n + 1) → ℝ) (hl : l ∈ small) : f l ≤ f u := by
      rw [huF]
      exact le_csSup hfc.bddAbove ⟨l, hl, rfl⟩
    have hfpos : 0 < f u := by
      rw [map_add] at hwX
      linarith [hwZ p hpZ, hfmax v hv]
    have hfK (r : Fin (n + 1) → ℝ) (hrK : r ∈ K) : f r < f p + 2 * f u := by
      rw [hr] at hrK
      obtain ⟨x, hx, l, hl, rfl⟩ := Set.mem_add.mp hrK.1
      rw [map_add] at hwX ⊢
      linarith [hwZ x hx, hfmax v hv, hfmax l hl]
    have hu5 : (5 : ℝ) • u ∈ perturbations δ Finset.univ := by
      rw [hsbox] at hu
      refine ⟨fun j _ => ?_, by simp⟩
      have ha := abs_le.mpr ⟨hu.1 j, hu.2 j⟩
      change |5 * u j| ≤ δ j
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (5 : ℝ))]
      dsimp [δ, R]
      linarith [mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 5)]
    intro hin
    have hlast := hfK _ (hin _ hu5)
    have hd := hfK _ hz'.2
    rw [map_add, map_smul, smul_eq_mul, map_add] at hlast
    rw [map_sub] at hd
    linarith
  refine (measure_mono subshell).trans ((shell Finset.univ).trans ?_)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  dsimp [c, ν]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 2
  ring


