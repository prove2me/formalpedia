-- Prove2me | solution 1 for ProperEqExtensive.Sec5.efg_planMixture_local_search
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:07:47.092034+00:00
-- url     : https://prove2.me/submissions/4bad22f7-8880-433e-9d58-0ce37f1ce332

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_2e.hex_a7.Thm_ProperEqExtensive_Sec5_symbolic_local_max_nash
import Theorems.hex_db.hex_20.Thm_ProperEqExtensive_Sec5_planMixture_seqProperBR
import Theorems.hex_5f.hex_c4.Thm_ProperEqExtensive_Sec5_planMixture_improve
import Theorems.hex_bf.hex_cb.Thm_ProperEqExtensive_Sec5_potential_multilinear
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U
import Theorems.hex_f0.hex_1e.Thm_ProperEqExtensive_Sec21_U_eq_ip_uvec
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2

namespace ProperEqExtensive.EPL

open ProperEqExtensive Polynomial Filter Topology Classical

variable (Γ : EFG)

lemma hdecL (n : ℕ) : (fun a b => Classical.propDecidable (a = b)) = instDecidableEqFin n := by
  funext x y; exact Subsingleton.elim _ _

/-- pure plans of player `i` -/
abbrev Pl (i : Fin Γ.n) : Type := ↥(Γ.toVGame.V i)

/-- plan-mixture vertices: a ranking and one pure plan through each sequence -/
abbrev Vx (i : Fin Γ.n) : Type :=
  {p : (Fin (Γ.T i).m ≃ Fin (Γ.T i).m) × (Fin (Γ.T i).m → Pl Γ i) //
    ∀ σ, (p.2 σ : Fin (Γ.T i).m → ℝ) σ = 1}


/-- symbolic weight of a pure plan -/
noncomputable def W {i : Fin Γ.n} (a : Vx Γ i) (s : Pl Γ i) : ℝ[X] :=
  ∑ σ, if a.1.2 σ = s then X ^ (a.1.1 σ : ℕ) else 0

lemma eval_W {i : Fin Γ.n} (a : Vx Γ i) (s : Pl Γ i) (η : ℝ) :
    (W Γ a s).eval η = ∑ σ, if a.1.2 σ = s then η ^ (a.1.1 σ : ℕ) else 0 := by
  unfold W; rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

lemma sum_eval_W {i : Fin Γ.n} (a : Vx Γ i) (η : ℝ) :
    ∑ s, (W Γ a s).eval η = ∑ k : Fin (Γ.T i).m, η ^ (k : ℕ) := by
  simp_rw [eval_W]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Equiv.sum_comp a.1.1 (fun k => η ^ (k : ℕ))

/-- the normalized plan mixture -/
noncomputable def xv {i : Fin Γ.n} (a : Vx Γ i) (η : ℝ) : Fin (Γ.T i).m → ℝ := fun τ =>
  (∑ σ, η ^ (a.1.1 σ : ℕ) * (a.1.2 σ : Fin (Γ.T i).m → ℝ) τ) / ∑ σ, η ^ (a.1.1 σ : ℕ)

lemma Z_eq {i : Fin Γ.n} (a : Vx Γ i) (η : ℝ) :
    ∑ σ, η ^ (a.1.1 σ : ℕ) = ∑ k : Fin (Γ.T i).m, η ^ (k : ℕ) :=
  Equiv.sum_comp a.1.1 (fun k => η ^ (k : ℕ))

lemma Zpos (i : Fin Γ.n) (η : ℝ) (hη : 0 < η) : 0 < ∑ k : Fin (Γ.T i).m, η ^ (k : ℕ) :=
  Finset.sum_pos (fun k _ => pow_pos hη _) ⟨(Γ.T i).root, Finset.mem_univ _⟩

lemma expect_W {i : Fin Γ.n} (a : Vx Γ i) (η : ℝ) (hη : 0 < η) :
    (∑ s : Pl Γ i, (W Γ a s).eval η • (s : Fin (Γ.T i).m → ℝ)) =
      fun τ => (∑ k : Fin (Γ.T i).m, η ^ (k : ℕ)) * xv Γ a η τ := by
  have hsum : (∑ s : Pl Γ i, (W Γ a s).eval η • (s : Fin (Γ.T i).m → ℝ)) =
      ∑ σ, η ^ (a.1.1 σ : ℕ) • ((a.1.2 σ : Pl Γ i) : Fin (Γ.T i).m → ℝ) := by
    simp_rw [eval_W, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_eq]; simp
  rw [hsum]
  funext τ
  have hZ := Zpos Γ i η hη
  rw [xv, ← Z_eq Γ a η, mul_div_cancel₀ _ (by rw [Z_eq]; exact hZ.ne'), Finset.sum_apply]
  simp

lemma U_scale (i : Fin Γ.n) (c : Fin Γ.n → ℝ) (x : Γ.Profile) :
    Γ.U i (fun j τ => c j * x j τ) = (∏ j, c j) * Γ.U i x := by
  unfold EFG.U
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma uvec_update (i : Fin Γ.n) (x : Γ.Profile) (z : Fin (Γ.T i).m → ℝ) :
    Γ.uvec i (Function.update x i z) = Γ.uvec i x := by
  funext σ
  unfold EFG.uvec
  congr 1
  refine List.map_congr_left fun t _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma ip_xv {i : Fin Γ.n} (u : Fin (Γ.T i).m → ℝ) (a : Vx Γ i) (η : ℝ) :
    ip u (xv Γ a η) = (∑ σ, η ^ (a.1.1 σ : ℕ) * ip u (a.1.2 σ : Fin (Γ.T i).m → ℝ)) /
      ∑ k : Fin (Γ.T i).m, η ^ (k : ℕ) := by
  rw [← Z_eq Γ a η]
  simp only [ip, xv, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- utility polynomials of plan-mixture profiles -/
noncomputable def uP (i : Fin Γ.n) (a : ∀ j, Vx Γ j) : ℝ[X] :=
  ∑ s : (∀ j, Pl Γ j), (∏ j, W Γ (a j) (s j)) * C (Γ.toVGame.toNF.u i s)

noncomputable def ΦP (Φ : (∀ j, Pl Γ j) → ℝ) (a : ∀ j, Vx Γ j) : ℝ[X] :=
  ∑ s : (∀ j, Pl Γ j), (∏ j, W Γ (a j) (s j)) * C (Φ s)

lemma eval_uP (i : Fin Γ.n) (a : ∀ j, Vx Γ j) (η : ℝ) :
    (uP Γ i a).eval η = Γ.toVGame.toNF.expUtil i (fun j s => (W Γ (a j) s).eval η) := by
  unfold uP NFGame.expUtil
  rw [eval_finsetSum, ← hdecL Γ.n]
  exact Finset.sum_congr rfl (fun s _ => by simp [eval_prod])

lemma eval_ΦP (Φ : (∀ j, Pl Γ j) → ℝ) (a : ∀ j, Vx Γ j) (η : ℝ) :
    (ΦP Γ Φ a).eval η = ∑ s : (∀ j, Pl Γ j), (∏ j, (W Γ (a j) (s j)).eval η) * Φ s := by
  unfold ΦP
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_prod, eval_C]

lemma eval_uP_U (i : Fin Γ.n) (a : ∀ j, Vx Γ j) (η : ℝ) (hη : 0 < η) :
    (uP Γ i a).eval η =
      (∏ j, ∑ k : Fin (Γ.T j).m, η ^ (k : ℕ)) * Γ.U i (fun j => xv Γ (a j) η) := by
  rw [eval_uP, Sec21.expUtil_eq_U]
  have : (fun j => Γ.toVGame.expect (fun j s => (W Γ (a j) s).eval η) j) =
      fun j τ => (∑ k : Fin (Γ.T j).m, η ^ (k : ℕ)) * xv Γ (a j) η τ := by
    funext j
    exact expect_W Γ (a j) η hη
  rw [this, U_scale]

theorem main (hΓ : Γ.IsPotential) :
    ∃ (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
      (∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ) ∧
      (∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
        Γ.IsEpsSeqProperEq (2 * η)
          (fun i τ => (∑ σ, η ^ (π i σ : ℕ) * b i σ τ) / ∑ σ, η ^ (π i σ : ℕ))) ∧
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) := by
  obtain ⟨Φ0, hΦ⟩ := hΓ
  set Φ : (∀ j, Pl Γ j) → ℝ := fun s => Φ0 s with hΦdef
  have hdec : (fun a b => Classical.propDecidable (a = b)) = instDecidableEqFin Γ.n := by
    funext x y; exact Subsingleton.elim _ _
  have : ∀ i, Nonempty (Vx Γ i) := fun i => by
    obtain ⟨-, π, b, hb, -⟩ := Sec5.planMixture_seqProperBR (Γ.T i) 0
    exact ⟨⟨(π, fun σ => ⟨b σ, (Finset.mem_filter.1 (hb σ).1).1⟩),
      fun σ => (Finset.mem_filter.1 (hb σ).1).2⟩⟩
  have hpotP : ∀ i a c, uP Γ i (Function.update a i c) - uP Γ i a =
      ΦP Γ Φ (Function.update a i c) - ΦP Γ Φ a := by
    intro i a c
    apply Polynomial.funext; intro η
    simp only [eval_sub, eval_uP]
    have hw : (fun j s => (W Γ (Function.update a i c j) s).eval η) =
        Function.update (fun j s => (W Γ (a j) s).eval η) i (fun s => (W Γ c s).eval η) := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hw]
    have key := Sec5.potential_multilinear Γ.toVGame.toNF Φ (by rw [hdec]; exact hΦ) i
      (fun j s => (W Γ (a j) s).eval η) (fun s => (W Γ c s).eval η)
      (by rw [sum_eval_W, sum_eval_W])
    rw [hdec] at key
    rw [key, eval_ΦP, eval_ΦP]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  obtain ⟨hloc, a, ha⟩ := Sec5.symbolic_local_max_nash (uP Γ) (ΦP Γ Φ) (by rw [hdec]; exact hpotP)
  have hev := hloc a ha
  rw [hdec] at hev
  obtain ⟨η1, hη1, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set η0 := min η1 (1 / 2) with hη0def
  have hη0 : 0 < η0 := lt_min hη1 (by norm_num)
  -- the sequentially proper property at every small η
  have hprop : ∀ η : ℝ, 0 < η → η < η0 → Γ.IsEpsSeqProperEq (2 * η) (fun i => xv Γ (a i) η) := by
    intro η hη hηlt i
    have hηlt1 : η < η1 := lt_of_lt_of_le hηlt (min_le_left _ _)
    have hηhalf : η ≤ 1 / 2 := (lt_of_lt_of_le hηlt (min_le_right _ _)).le
    set x : Γ.Profile := fun j => xv Γ (a j) η with hx
    set u := Γ.uvec i x with hu
    have hZall : 0 < ∏ j, ∑ k : Fin (Γ.T j).m, η ^ (k : ℕ) :=
      Finset.prod_pos fun j _ => Zpos Γ j η hη
    have hZi := Zpos Γ i η hη
    -- every plan-mixture deviation is weakly worse
    have hdev : ∀ c : Vx Γ i, ip u (xv Γ c η) ≤ ip u (xv Γ (a i) η) := by
      intro c
      have h := (hsub ⟨hη, hηlt1⟩ : _) i c
      rw [eval_uP_U Γ i _ η hη, eval_uP_U Γ i _ η hη] at h
      have h' := le_of_mul_le_mul_left h hZall
      have hupd : (fun j => xv Γ (Function.update a i c j) η) = Function.update x i (xv Γ c η) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hx]
        · simp [hx, Function.update_of_ne hj]
      rw [hupd, (Sec21.U_eq_ip_uvec Γ i x (xv Γ c η)).1, (Sec21.U_eq_ip_uvec Γ i x (xv Γ c η)).2] at h'
      exact h'
    have hdev' : ∀ c : Vx Γ i,
        ∑ σ, η ^ (c.1.1 σ : ℕ) * ip u (c.1.2 σ : Fin (Γ.T i).m → ℝ) ≤
          ∑ σ, η ^ ((a i).1.1 σ : ℕ) * ip u ((a i).1.2 σ : Fin (Γ.T i).m → ℝ) := by
      intro c
      have := hdev c
      rw [ip_xv, ip_xv] at this
      exact (div_le_div_iff_of_pos_right hZi).1 this
    have hb : ∀ σ, ((a i).1.2 σ : Fin (Γ.T i).m → ℝ) ∈ (Γ.T i).pureThrough σ := fun σ =>
      Finset.mem_filter.2 ⟨((a i).1.2 σ).2, (a i).2 σ⟩
    have hgood : (∀ σ, ip u ((a i).1.2 σ : Fin (Γ.T i).m → ℝ) = (Γ.T i).ustar u σ) ∧
        ∀ σ σ', (Γ.T i).ustar u σ < (Γ.T i).ustar u σ' → (a i).1.1 σ' < (a i).1.1 σ := by
      by_contra hnot
      obtain ⟨π', b', hb', hlt⟩ := Sec5.planMixture_improve (Γ.T i) u (a i).1.1
        (fun σ => ((a i).1.2 σ : Fin (Γ.T i).m → ℝ)) hb hnot
      let c : Vx Γ i := ⟨(π', fun σ => ⟨b' σ, (Finset.mem_filter.1 (hb' σ)).1⟩),
        fun σ => (Finset.mem_filter.1 (hb' σ)).2⟩
      have h1 := hdev' c
      have h2 := hlt η hη (by linarith)
      exact absurd h1 (not_le.2 h2)
    have hbr := (Sec5.planMixture_seqProperBR (Γ.T i) u).1 (a i).1.1
      (fun σ => ((a i).1.2 σ : Fin (Γ.T i).m → ℝ))
      (fun σ => ⟨hb σ, hgood.1 σ⟩) hgood.2 (2 * η) (by positivity) (by linarith)
    have h2 : 2 * η / 2 = η := by ring
    rw [h2] at hbr
    exact hbr
  refine ⟨fun i => (a i).1.1, fun i σ => ((a i).1.2 σ : Fin (Γ.T i).m → ℝ),
    fun i σ => Finset.mem_filter.2 ⟨((a i).1.2 σ).2, (a i).2 σ⟩, ⟨η0, hη0, hprop⟩, ?_⟩
  -- the limit of the plan mixtures as η → 0⁺ is the top-ranked pure profile
  apply ((theorem_4_2).2 Γ _).1
  set ηt : ℕ → ℝ := fun t => η0 / ((t + 2 : ℕ) : ℝ) with hηt
  have hηt_pos : ∀ t, 0 < ηt t := fun t => div_pos hη0 (by positivity)
  have hηt_lt : ∀ t, ηt t < η0 := fun t => by
    rw [hηt]; simp only
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < ((t + 2 : ℕ) : ℝ) := by push_cast; linarith [(t.cast_nonneg : (0:ℝ) ≤ t)]
    nlinarith
  have hηt_tend : Tendsto ηt atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat η0).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun t => ?_
    simp [hηt, Function.comp]
  refine ⟨fun t => fun i => xv Γ (a i) (ηt t), fun t => 2 * ηt t, fun t => by linarith [hηt_pos t],
    ?_, ?_, fun t => hprop (ηt t) (hηt_pos t) (hηt_lt t)⟩
  · simpa using hηt_tend.const_mul 2
  · rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro τ
    have hden : ∑ k : Fin (Γ.T i).m, (0:ℝ) ^ (k : ℕ) = 1 := by
      rw [Finset.sum_eq_single ⟨0, Fin.pos (Γ.T i).root⟩ (fun k _ hk => by
          have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
          exact zero_pow this) (by simp)]
      simp
    have hcont : ContinuousAt (fun η : ℝ => xv Γ (a i) η τ) 0 := by
      unfold xv
      apply ContinuousAt.div
      · exact (continuous_finset_sum _ fun σ _ => (continuous_pow _).mul continuous_const).continuousAt
      · exact (continuous_finset_sum _ fun σ _ => continuous_pow _).continuousAt
      · rw [Z_eq, hden]; norm_num
    have hval : xv Γ (a i) 0 τ = ((a i).1.2 ((a i).1.1.symm ⟨0, Fin.pos (Γ.T i).root⟩) :
        Fin (Γ.T i).m → ℝ) τ := by
      unfold xv
      rw [Z_eq, hden, div_one]
      rw [Finset.sum_eq_single ((a i).1.1.symm ⟨0, Fin.pos (Γ.T i).root⟩)]
      · simp
      · intro σ _ hσ
        have : ((a i).1.1 σ : ℕ) ≠ 0 := by
          intro h
          apply hσ
          rw [Equiv.eq_symm_apply]; exact Fin.ext h
        rw [zero_pow this, zero_mul]
      · simp
    have := hcont.tendsto.comp hηt_tend
    rw [hval] at this
    exact this

end ProperEqExtensive.EPL

open ProperEqExtensive in
theorem solution (Γ : EFG) (hΓ : Γ.IsPotential) :
    ∃ (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
      (∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ) ∧
      (∃ η0 : ℝ, 0 < η0 ∧ ∀ η : ℝ, 0 < η → η < η0 →
        Γ.IsEpsSeqProperEq (2 * η)
          (fun i τ => (∑ σ, η ^ (π i σ : ℕ) * b i σ τ) / ∑ σ, η ^ (π i σ : ℕ))) ∧
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) :=
  ProperEqExtensive.EPL.main Γ hΓ
