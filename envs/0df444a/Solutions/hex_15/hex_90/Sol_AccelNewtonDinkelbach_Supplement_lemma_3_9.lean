-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.lemma_3_9
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:47:37.384013+00:00
-- url     : https://prove2.me/submissions/0908c697-3b59-449f-8adc-cb88c7c4d4ee

import Mathlib
import Definitions.hex_0b.hex_22.Def_AccelNewtonDinkelbach_Supplement_LinearFractionalProgram

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

open LinearFractionalProgram

set_option autoImplicit false

/-- **Lemma 3.9 (largest root and attainment).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Lemma 3.9, p.10.

The hypothesis records exactly the attained, nonpositive finite parametric value at `δ'`.
If a root exists, the root set has a greatest member, the fractional value equals it, and a
feasible point attains it.  If no root exists, the fractional value is `−∞`. -/
theorem solution {m : ℕ} (P : LinearFractionalProgram m) (hpoly : P.IsPolyhedron)
    (hfeas : ∃ x, P.Feasible x) (δ' : ℝ) (x' : Fin m → ℝ)
    (hδ' : δ' ∈ P.paramDom) (hx'D : x' ∈ P.D) (hden : 0 < dot P.d x')
    (hatt : P.paramValue δ' = ((dot P.c x' - δ' * dot P.d x' : ℝ) : EReal))
    (hnonpos : dot P.c x' - δ' * dot P.d x' ≤ 0) :
    ((P.roots.Nonempty →
        ∃ δstar : ℝ, IsGreatest P.roots δstar ∧ P.value = (δstar : EReal) ∧
          ∃ x, P.Attains x ∧ dot P.c x / dot P.d x = δstar) ∧
      (¬ P.roots.Nonempty → P.value = ⊥)) := by
        classical
        have hdot_lin : ∀ (n : ℕ) (a x y : Fin n → ℝ) (α β : ℝ),
            dot a (fun i => α * x i + β * y i) = α * dot a x + β * dot a y := by
          intro n a x y α β
          unfold dot
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        have hdot_smul : ∀ (n : ℕ) (a x : Fin n → ℝ) (s : ℝ),
            dot a (fun i => s * x i) = s * dot a x := by
          intro n a x s
          unfold dot
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        have hdot_line : ∀ (n : ℕ) (a x y : Fin n → ℝ) (t : ℝ),
            dot a (fun i => x i + t * (y i - x i)) = dot a x + t * (dot a y - dot a x) := by
          intro n a x y t
          have h := hdot_lin n a x y (1 - t) t
          have e : (fun i => x i + t * (y i - x i)) = (fun i => (1 - t) * x i + t * y i) := by
            funext i; ring
          rw [e, h]; ring
        have hdot_snoc : ∀ (n : ℕ) (a : Fin n → ℝ) (s : ℝ) (z : Fin (n+1) → ℝ),
            dot (Fin.snoc (α := fun _ => ℝ) a s) z
              = dot a (fun i => z (Fin.castSucc i)) + s * z (Fin.last n) := by
          intro n a s z
          unfold dot
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        -- LP attainment over polyhedra intersected with affine sets
        have key : ∀ (n q : ℕ) (S : Set (Fin n → ℝ)),
            (∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, (fun i => x i + t * (y i - x i)) ∈ S) →
            ∀ (A : Fin q → Fin n → ℝ) (b : Fin q → ℝ) (w : Fin n → ℝ) (M : ℝ),
            (∃ x ∈ S, ∀ i, b i ≤ dot (A i) x) →
            (∀ x ∈ S, (∀ i, b i ≤ dot (A i) x) → M ≤ dot w x) →
            ∃ x ∈ S, (∀ i, b i ≤ dot (A i) x) ∧
              ∀ y ∈ S, (∀ i, b i ≤ dot (A i) y) → dot w x ≤ dot w y := by
          intro n q
          induction q with
          | zero =>
            intro S hS A b w M hne hbdd
            obtain ⟨x0, hx0, -⟩ := hne
            refine ⟨x0, hx0, fun i => Fin.elim0 i, ?_⟩
            intro y hy _
            by_contra hlt
            push_neg at hlt
            have hpos : 0 < dot w x0 - dot w y := by linarith
            have hmem := hS x0 hx0 y hy ((dot w x0 - M + 1) / (dot w x0 - dot w y))
            have h1 := hbdd _ hmem (fun i => Fin.elim0 i)
            rw [hdot_line] at h1
            have : (dot w x0 - M + 1) / (dot w x0 - dot w y) * (dot w y - dot w x0)
                = -(dot w x0 - M + 1) := by
              field_simp; ring
            linarith
          | succ q ih =>
            intro S hS A b w M hne hbdd
            by_cases hdone : ∃ x ∈ S, (∀ i, b i ≤ dot (A i) x) ∧
                ∀ y ∈ S, (∀ i, b i ≤ dot (A i) y) → dot w x ≤ dot w y
            · exact hdone
            have hsplit : ∀ x, b 0 ≤ dot (A 0) x → (∀ i : Fin q, b i.succ ≤ dot (A i.succ) x) →
                ∀ i, b i ≤ dot (A i) x := fun x h0 hs => Fin.forall_fin_succ.mpr ⟨h0, hs⟩
            have hclaim : ∀ y ∈ S, (∀ i, b i ≤ dot (A i) y) → ∃ x1 ∈ S,
                (∀ i : Fin q, b i.succ ≤ dot (A i.succ) x1) ∧ dot (A 0) x1 < b 0 ∧
                  dot w x1 ≤ dot w y := by
              intro y hy hyc
              by_cases hb : ∃ M' : ℝ, ∀ x ∈ S, (∀ i : Fin q, b i.succ ≤ dot (A i.succ) x) →
                  M' ≤ dot w x
              · obtain ⟨M', hM'⟩ := hb
                obtain ⟨x0, hx0S, hx0c, hx0min⟩ := ih S hS (fun i => A i.succ) (fun i => b i.succ) w M'
                  ⟨y, hy, fun i => hyc i.succ⟩ hM'
                refine ⟨x0, hx0S, hx0c, ?_, hx0min y hy (fun i => hyc i.succ)⟩
                by_contra hge
                push_neg at hge
                apply hdone
                exact ⟨x0, hx0S, hsplit x0 hge hx0c, fun z hz hzc => hx0min z hz (fun j => hzc j.succ)⟩
              · push_neg at hb
                obtain ⟨x1, hx1S, hx1c, hx1lt⟩ := hb M
                refine ⟨x1, hx1S, hx1c, ?_, le_of_lt (lt_of_lt_of_le hx1lt (hbdd y hy hyc))⟩
                by_contra hge
                push_neg at hge
                have := hbdd x1 hx1S (hsplit x1 hge hx1c)
                linarith
            have hcross : ∀ y ∈ S, (∀ i, b i ≤ dot (A i) y) → ∀ x1 ∈ S,
                (∀ i : Fin q, b i.succ ≤ dot (A i.succ) x1) → dot (A 0) x1 < b 0 →
                dot w x1 ≤ dot w y →
                ∃ u ∈ S ∩ {u | dot (A 0) u = b 0}, (∀ i : Fin q, b i.succ ≤ dot (A i.succ) u) ∧
                  dot w u ≤ dot w y := by
              intro y hy hyc x1 hx1 hx1c hlt hw
              have h0 := hyc 0
              have hden : 0 < dot (A 0) y - dot (A 0) x1 := by linarith
              set t : ℝ := (dot (A 0) y - b 0) / (dot (A 0) y - dot (A 0) x1) with ht
              have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
              have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
              have htm : t * (dot (A 0) x1 - dot (A 0) y) = b 0 - dot (A 0) y := by
                rw [ht]; field_simp; ring
              refine ⟨_, ⟨hS y hy x1 hx1 t, ?_⟩, ?_, ?_⟩
              · show dot (A 0) _ = b 0
                rw [hdot_line]; linarith
              · intro i
                rw [hdot_line]
                have h1 := hyc i.succ
                have h2 := hx1c i
                nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h1),
                  mul_nonneg ht0 (sub_nonneg.mpr h2)]
              · rw [hdot_line]
                nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hw)]
            have hS2 : ∀ x ∈ S ∩ {u | dot (A 0) u = b 0}, ∀ y ∈ S ∩ {u | dot (A 0) u = b 0},
                ∀ t : ℝ, (fun i => x i + t * (y i - x i)) ∈ S ∩ {u | dot (A 0) u = b 0} := by
              intro x hx y hy t
              refine ⟨hS x hx.1 y hy.1 t, ?_⟩
              show dot (A 0) _ = b 0
              rw [hdot_line]
              have e1 : dot (A 0) x = b 0 := hx.2
              have e2 : dot (A 0) y = b 0 := hy.2
              rw [e1, e2]; ring
            obtain ⟨y0, hy0S, hy0c⟩ := hne
            obtain ⟨x1, hx1S, hx1c, hx1lt, hx1w⟩ := hclaim y0 hy0S hy0c
            obtain ⟨u0, hu0S, hu0c, -⟩ := hcross y0 hy0S hy0c x1 hx1S hx1c hx1lt hx1w
            obtain ⟨z, hzS, hzc, hzmin⟩ := ih (S ∩ {u | dot (A 0) u = b 0}) hS2
              (fun i => A i.succ) (fun i => b i.succ) w M ⟨u0, hu0S, hu0c⟩
              (fun x hx hxc => hbdd x hx.1 (hsplit x (le_of_eq hx.2.symm) hxc))
            refine ⟨z, hzS.1, hsplit z (le_of_eq hzS.2.symm) hzc, ?_⟩
            intro y hy hyc
            obtain ⟨x2, hx2S, hx2c, hx2lt, hx2w⟩ := hclaim y hy hyc
            obtain ⟨u, huS, huc, huw⟩ := hcross y hy hyc x2 hx2S hx2c hx2lt hx2w
            exact le_trans (hzmin u huS huc) huw
        obtain ⟨q, A, b, hD⟩ := hpoly
        have hmemD : ∀ x, x ∈ P.D ↔ ∀ i, b i ≤ dot (A i) x := by
          intro x; rw [hD]; rfl
        have hval_le : ∀ x, P.Feasible x → P.value ≤ ((dot P.c x / dot P.d x : ℝ) : EReal) :=
          fun x hx => sInf_le ⟨x, hx, rfl⟩
        have hle_val : ∀ r : ℝ, (∀ x, P.Feasible x → r ≤ dot P.c x / dot P.d x) →
            (r : EReal) ≤ P.value := by
          intro r h
          apply le_sInf
          rintro _ ⟨x, hx, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (h x hx)
        have hpv_le : ∀ δ x, x ∈ P.D →
            P.paramValue δ ≤ ((dot P.c x - δ * dot P.d x : ℝ) : EReal) :=
          fun δ x hx => sInf_le ⟨x, hx, rfl⟩
        have hpv_ge : ∀ δ (r : ℝ), (∀ x ∈ P.D, r ≤ dot P.c x - δ * dot P.d x) →
            (r : EReal) ≤ P.paramValue δ := by
          intro δ r h
          apply le_sInf
          rintro _ ⟨x, hx, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (h x hx)
        have hx'feas : P.Feasible x' := ⟨hx'D, hden⟩
        -- Lemma V
        have hV : ∀ v : ℝ, P.value = (v : EReal) → ∀ x ∈ P.D, v * dot P.d x ≤ dot P.c x := by
          intro v hv x hx
          by_contra hlt
          push_neg at hlt
          have hκpos : 0 < v * dot P.d x - dot P.c x := by linarith
          have hKpos : 0 < 1 + |dot P.d x| := by positivity
          have hKd : 0 < 1 + |dot P.d x| + dot P.d x := by
            have := neg_abs_le (dot P.d x); linarith
          set K := 1 + |dot P.d x| with hK
          set κ := v * dot P.d x - dot P.c x with hκ
          have hεpos : 0 < κ / (2 * K) := by positivity
          have hεK : K * (κ / (2 * K)) < κ := by
            have : K * (κ / (2 * K)) = κ / 2 := by field_simp
            rw [this]; linarith
          set ε := κ / (2 * K) with hε
          have hlt' : P.value < ((v + ε : ℝ) : EReal) := by
            rw [hv]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
          obtain ⟨_, ⟨p, hp, rfl⟩, hplt⟩ := sInf_lt_iff.mp hlt'
          have hpr : dot P.c p / dot P.d p < v + ε := EReal.coe_lt_coe_iff.mp hplt
          have hpd := hp.2
          have hpc : dot P.c p < (v + ε) * dot P.d p := (div_lt_iff₀ hpd).mp hpr
          have hs : 0 < dot P.d p + K := by linarith
          set s := dot P.d p + K with hsdef
          have hzD : (fun i => K / s * p i + dot P.d p / s * x i) ∈ P.D := by
            rw [hmemD]; intro i; rw [hdot_lin]
            have h1 := (hmemD p).mp hp.1 i
            have h2 := (hmemD x).mp hx i
            have e : K / s * dot (A i) p + dot P.d p / s * dot (A i) x
                = (K * dot (A i) p + dot P.d p * dot (A i) x) / s := by field_simp
            rw [e, le_div_iff₀ hs]
            nlinarith [mul_le_mul_of_nonneg_left h1 hKpos.le, mul_le_mul_of_nonneg_left h2 hpd.le]
          have hzd : dot P.d (fun i => K / s * p i + dot P.d p / s * x i)
              = dot P.d p * (K + dot P.d x) / s := by
            rw [hdot_lin]; field_simp; try ring
          have hzc : dot P.c (fun i => K / s * p i + dot P.d p / s * x i)
              = (K * dot P.c p + dot P.d p * dot P.c x) / s := by
            rw [hdot_lin]; field_simp
          have hzdpos : 0 < dot P.d (fun i => K / s * p i + dot P.d p / s * x i) := by
            rw [hzd]; exact div_pos (mul_pos hpd hKd) hs
          have hfz := hval_le _ ⟨hzD, hzdpos⟩
          rw [hv] at hfz
          have hfz' := EReal.coe_le_coe_iff.mp hfz
          rw [le_div_iff₀ hzdpos, hzd, hzc] at hfz'
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hs] at hfz'
          have h1 : K * (dot P.c p - v * dot P.d p) < K * (ε * dot P.d p) :=
            mul_lt_mul_of_pos_left (by linarith) hKpos
          have h2 : K * ε * dot P.d p < κ * dot P.d p := mul_lt_mul_of_pos_right hεK hpd
          nlinarith
        have main : P.value ≠ ⊥ → ∃ r : ℝ, ∃ xh, P.Feasible xh ∧ dot P.c xh / dot P.d xh = r ∧
            ∀ x ∈ P.D, r * dot P.d x ≤ dot P.c x := by
          intro hbot
          have htop : P.value ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hval_le x' hx'feas)
          have hv : P.value = (P.value.toReal : EReal) := (EReal.coe_toReal htop hbot).symm
          set v := P.value.toReal with hvdef
          have hVv := hV v hv
          let dd : Fin (m+1) → ℝ := Fin.snoc (α := fun _ => ℝ) P.d 0
          let S : Set (Fin (m+1) → ℝ) := {z | dot dd z = 1}
          let A' : Fin (q+1) → Fin (m+1) → ℝ := Fin.cons (α := fun _ => Fin (m+1) → ℝ)
            (Fin.snoc (α := fun _ => ℝ) 0 1) (fun i => Fin.snoc (α := fun _ => ℝ) (A i) (-b i))
          let b' : Fin (q+1) → ℝ := fun _ => 0
          let w : Fin (m+1) → ℝ := Fin.snoc (α := fun _ => ℝ) P.c 0
          have hSiff : ∀ z, z ∈ S ↔ dot P.d (fun i => z (Fin.castSucc i)) = 1 := by
            intro z
            show dot dd z = 1 ↔ _
            simp only [dd, hdot_snoc, zero_mul, add_zero]
          have hCiff : ∀ z, (∀ j, b' j ≤ dot (A' j) z) ↔ (0 ≤ z (Fin.last m) ∧
              ∀ i, b i * z (Fin.last m) ≤ dot (A i) (fun i => z (Fin.castSucc i))) := by
            intro z
            rw [Fin.forall_fin_succ]
            have e0 : dot (A' 0) z = z (Fin.last m) := by
              simp only [A', Fin.cons_zero, hdot_snoc, one_mul]
              unfold dot; simp
            have es : ∀ i, dot (A' i.succ) z = dot (A i) (fun i => z (Fin.castSucc i)) - b i * z (Fin.last m) := by
              intro i
              simp only [A', Fin.cons_succ, hdot_snoc]; ring
            simp only [b', e0, es, sub_nonneg]
          have hw : ∀ z, dot w z = dot P.c (fun i => z (Fin.castSucc i)) := by
            intro z; simp only [w, hdot_snoc, zero_mul, add_zero]
          have hSline : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, (fun i => x i + t * (y i - x i)) ∈ S := by
            intro x hx y hy t
            show dot dd _ = 1
            rw [hdot_line]
            have e1 : dot dd x = 1 := hx
            have e2 : dot dd y = 1 := hy
            rw [e1, e2]; ring
          -- embedding of feasible points
          let zf : (Fin m → ℝ) → Fin (m+1) → ℝ := fun x =>
            Fin.snoc (α := fun _ => ℝ) (fun i => (dot P.d x)⁻¹ * x i) (dot P.d x)⁻¹
          have hzf_y : ∀ x, (fun i => zf x (Fin.castSucc i)) = fun i => (dot P.d x)⁻¹ * x i := by
            intro x; funext i; simp [zf, Fin.snoc_castSucc]
          have hzf_t : ∀ x, zf x (Fin.last m) = (dot P.d x)⁻¹ := by
            intro x; simp [zf, Fin.snoc_last]
          have hzf : ∀ x, P.Feasible x → zf x ∈ S ∧ (∀ j, b' j ≤ dot (A' j) (zf x)) ∧
              dot w (zf x) = dot P.c x / dot P.d x := by
            intro x hx
            have hxd := hx.2
            refine ⟨?_, ?_, ?_⟩
            · rw [hSiff, hzf_y, hdot_smul]; field_simp
            · rw [hCiff, hzf_y, hzf_t]
              refine ⟨inv_nonneg.mpr hxd.le, fun i => ?_⟩
              rw [hdot_smul, mul_comm]
              exact mul_le_mul_of_nonneg_left ((hmemD x).mp hx.1 i) (inv_nonneg.mpr hxd.le)
            · rw [hw, hzf_y, hdot_smul]; field_simp
          have hbdd : ∀ z ∈ S, (∀ j, b' j ≤ dot (A' j) z) → v ≤ dot w z := by
            intro z hz hzc
            rw [hSiff] at hz
            rw [hCiff] at hzc
            obtain ⟨ht0, hcon⟩ := hzc
            rw [hw]
            set y := fun i => z (Fin.castSucc i) with hy
            set t := z (Fin.last m) with ht
            rcases ht0.lt_or_eq with htpos | htz
            · have hxD : (fun i => t⁻¹ * y i) ∈ P.D := by
                rw [hmemD]; intro i; rw [hdot_smul, le_inv_mul_iff₀ htpos]; linarith [hcon i]
              have h1 := hVv _ hxD
              rw [hdot_smul, hdot_smul, hz] at h1
              by_contra hc
              push_neg at hc
              have := mul_lt_mul_of_pos_left hc (inv_pos.mpr htpos)
              linarith
            · have hrec : ∀ i, 0 ≤ dot (A i) y := by
                intro i; have := hcon i; rw [← htz, mul_zero] at this; exact this
              by_contra hc
              push_neg at hc
              have hx'V := hVv x' hx'D
              set s := (dot P.c x' - v * dot P.d x' + 1) / (v - dot P.c y) with hs
              have hpos : 0 < v - dot P.c y := by linarith
              have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
              have hsm : s * (v - dot P.c y) = dot P.c x' - v * dot P.d x' + 1 := by
                rw [hs]; field_simp
              have hxD : (fun i => 1 * x' i + s * y i) ∈ P.D := by
                rw [hmemD]; intro i; rw [hdot_lin]
                have h1 := (hmemD x').mp hx'D i
                nlinarith [mul_nonneg hs0 (hrec i)]
              have h1 := hVv _ hxD
              rw [hdot_lin, hdot_lin, hz] at h1
              nlinarith
          obtain ⟨zs, hzsS, hzsC, hzsmin⟩ := key (m+1) (q+1) S hSline A' b' w v
            ⟨zf x', (hzf x' hx'feas).1, (hzf x' hx'feas).2.1⟩ hbdd
          have hge := hbdd zs hzsS hzsC
          have hle : dot w zs ≤ v := by
            have h1 : ((dot w zs : ℝ) : EReal) ≤ P.value := hle_val _ (fun x hx => by
              have := hzsmin (zf x) (hzf x hx).1 (hzf x hx).2.1
              rwa [(hzf x hx).2.2] at this)
            rw [hv] at h1
            exact EReal.coe_le_coe_iff.mp h1
          have hcy : dot P.c (fun i => zs (Fin.castSucc i)) = v := by rw [← hw]; linarith
          have hzs1 := (hSiff zs).mp hzsS
          obtain ⟨ht0, hcon⟩ := (hCiff zs).mp hzsC
          set y := fun i => zs (Fin.castSucc i) with hy
          set t := zs (Fin.last m) with ht
          rcases ht0.lt_or_eq with htpos | htz
          · have hxD : (fun i => t⁻¹ * y i) ∈ P.D := by
              rw [hmemD]; intro i; rw [hdot_smul, le_inv_mul_iff₀ htpos]; linarith [hcon i]
            have hd : dot P.d (fun i => t⁻¹ * y i) = t⁻¹ := by rw [hdot_smul, hzs1, mul_one]
            refine ⟨v, _, ⟨hxD, by rw [hd]; exact inv_pos.mpr htpos⟩, ?_, hVv⟩
            rw [hd, hdot_smul, hcy]; field_simp
          · have hrec : ∀ i, 0 ≤ dot (A i) y := by
              intro i; have := hcon i; rw [← htz, mul_zero] at this; exact this
            have hxD : (fun i => 1 * x' i + 1 * y i) ∈ P.D := by
              rw [hmemD]; intro i; rw [hdot_lin]
              have h1 := (hmemD x').mp hx'D i
              linarith [hrec i]
            have h1 := hpv_le δ' _ hxD
            rw [hatt, hdot_lin, hdot_lin, hzs1, hcy] at h1
            have h2 := EReal.coe_le_coe_iff.mp h1
            have hδv : δ' ≤ v := by linarith
            have hx'V := hVv x' hx'D
            have hcx : dot P.c x' = v * dot P.d x' := by nlinarith
            refine ⟨v, x', hx'feas, ?_, hVv⟩
            rw [hcx]; field_simp
        have conseq : ∀ r xh, P.Feasible xh → dot P.c xh / dot P.d xh = r →
            (∀ x ∈ P.D, r * dot P.d x ≤ dot P.c x) →
            IsGreatest P.roots r ∧ P.value = (r : EReal) ∧
              ∃ x, P.Attains x ∧ dot P.c x / dot P.d x = r := by
          intro r xh hxh hrat hall
          have hcx : dot P.c xh = r * dot P.d xh := by
            rw [← hrat]; field_simp [hxh.2.ne']
          have hvalr : P.value = (r : EReal) := by
            apply le_antisymm
            · have := hval_le xh hxh; rwa [hrat] at this
            · exact hle_val r (fun x hx => (le_div_iff₀ hx.2).mpr (hall x hx.1))
          refine ⟨⟨?_, ?_⟩, hvalr, xh, ⟨hxh, by rw [hvalr, hrat]⟩, hrat⟩
          · show P.paramValue r = 0
            apply le_antisymm
            · have := hpv_le r xh hxh.1
              rw [hcx, sub_self, EReal.coe_zero] at this
              exact this
            · have := hpv_ge r 0 (fun x hx => by linarith [hall x hx])
              simpa using this
          · intro δ hδ
            have hδ0 : P.paramValue δ = 0 := hδ
            have := hpv_le δ xh hxh.1
            rw [hδ0] at this
            have h0 : (0:ℝ) ≤ dot P.c xh - δ * dot P.d xh := by exact_mod_cast this
            rw [hcx] at h0
            by_contra hc
            push_neg at hc
            have := mul_pos (sub_pos.mpr hc) hxh.2
            nlinarith
        refine ⟨?_, ?_⟩
        · rintro ⟨δ1, hδ1⟩
          have hbot : P.value ≠ ⊥ := by
            have hge : (δ1 : EReal) ≤ P.value := hle_val δ1 (fun x hx => by
              have := hpv_le δ1 x hx.1
              rw [show P.paramValue δ1 = 0 from hδ1] at this
              have h0 : (0:ℝ) ≤ dot P.c x - δ1 * dot P.d x := by exact_mod_cast this
              rw [le_div_iff₀ hx.2]; linarith)
            intro h
            rw [h] at hge
            exact absurd hge (by simp)
          obtain ⟨r, xh, hxh, hrat, hall⟩ := main hbot
          exact ⟨r, conseq r xh hxh hrat hall⟩
        · intro hno
          by_contra hbot
          obtain ⟨r, xh, hxh, hrat, hall⟩ := main hbot
          exact hno ⟨r, (conseq r xh hxh hrat hall).1.1⟩
