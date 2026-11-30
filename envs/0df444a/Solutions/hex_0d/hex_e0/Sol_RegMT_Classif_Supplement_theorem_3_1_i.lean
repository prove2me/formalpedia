-- Prove2me | solution 1 for RegMT.Classif.Supplement.theorem_3_1_i
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:27:44.019807+00:00
-- url     : https://prove2.me/submissions/6fbdcf8a-63bb-48d1-9425-140178cba8f2

import Mathlib
import Definitions.hex_a0.hex_5f.Def_RegMT_Classif_Supplement_Linear

open scoped ENNReal

open RegMT
open RegMT.Classif
open RegMT.Classif.Supplement

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n N J : ℕ}
    (e : E ≃L[ℝ] (Fin n → ℝ) × ℝ) (hN : 0 < N) (hJ : 0 < J)
    (S : Set E) (hclosed : IsClosed S) (hconvex : Convex ℝ S)
    (z : Fin N → E) (hz : ∀ i, z i ∈ S) (a b : Fin J → ℝ)
    (L : ℝ → ℝ) (hL : Piecewise a b L) (hnonneg : ∀ t, 0 ≤ L t) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ w : Fin n → ℝ,
      (normRisk S z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) : EReal) =
        value5 e S z a b ρ w) ∧
    (⨅ w : Fin n → ℝ, (normRisk S z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) : EReal)) =
      ⨅ w : Fin n → ℝ, value5 e S z a b ρ w := by
        classical
        let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        let : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
        have hSne : S.Nonempty := ⟨z ⟨0, hN⟩, hz _⟩
        have hpiece : ∀ t j, a j * t + b j ≤ L t := by
          intro t j
          exact EReal.coe_le_coe_iff.mp ((le_iSup (fun j => ((a j * t + b j : ℝ) : EReal)) j).trans_eq (hL t).symm)
        have hmax : ∀ t, ∃ j, L t = a j * t + b j := by
          intro t
          obtain ⟨j, hj⟩ := Finite.exists_max (fun j => a j * t + b j)
          refine ⟨j, le_antisymm ?_ (hpiece t j)⟩
          apply EReal.coe_le_coe_iff.mp
          rw [hL t]
          exact iSup_le fun k => EReal.coe_le_coe_iff.mpr (hj k)
        have hsupport : ∀ (v : E →L[ℝ] ℝ) ξ, ξ ∈ S → (v ξ : EReal) ≤ support S v := by
          intro v ξ hξ
          exact le_iSup_of_le ξ (le_iSup_of_le hξ le_rfl)
        have hzero : support S (0 : E →L[ℝ] ℝ) = 0 := by
          apply le_antisymm
          · exact iSup_le fun ξ => iSup_le fun _ => by simp
          · obtain ⟨ξ, hξ⟩ := hSne
            simpa using hsupport (0 : E →L[ℝ] ℝ) ξ hξ
        have hpointwise : ∀ w (q : Program5 E N J), feasible5 e S z a b w q →
            ∀ i ξ, ξ ∈ S → L (RegMT.Regress.pairing e w ξ) ≤
              q.slack i + q.lam * ‖ξ - z i‖ := by
          intro w q hq i ξ hξ
          obtain ⟨j, hj⟩ := hmax (RegMT.Regress.pairing e w ξ)
          have hs := (hq.2 i j).1
          have hv := hsupport (a j • RegMT.Regress.pairing e w - q.dual i j) ξ hξ
          have hb := add_le_add_left hv ((b j + q.dual i j (z i) : ℝ) : EReal)
          have hc : a j * RegMT.Regress.pairing e w ξ - q.dual i j ξ +
              (b j + q.dual i j (z i)) ≤ q.slack i := by
            apply EReal.coe_le_coe_iff.mp
            simpa only [sub_apply, smul_apply,
              smul_eq_mul, EReal.coe_add] using hb.trans hs
          have hd := (q.dual i j).le_opNorm (ξ - z i)
          have he : q.dual i j (ξ - z i) ≤ q.lam * ‖ξ - z i‖ := by
            calc
              q.dual i j (ξ - z i) ≤ ‖q.dual i j (ξ - z i)‖ := le_abs_self _
              _ ≤ ‖q.dual i j‖ * ‖ξ - z i‖ := hd
              _ ≤ q.lam * ‖ξ - z i‖ := mul_le_mul_of_nonneg_right (hq.2 i j).2 (norm_nonneg _)
          rw [map_sub] at he
          rw [hj]
          linarith
        have hsample : ∀ w (q : Program5 E N J), feasible5 e S z a b w q →
            ∀ i, L (RegMT.Regress.pairing e w (z i)) ≤ q.slack i := by
          intro w q hq i
          simpa using hpointwise w q hq i (z i) (hz i)
        have hLsup : L = fun t => Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin J => a j * t + b j) := by
          funext t
          apply le_antisymm
          · obtain ⟨j, hj⟩ := hmax t
            rw [hj]
            exact Finset.le_sup' (f := fun j : Fin J => a j * t + b j) (Finset.mem_univ j)
          · exact Finset.sup'_le _ _ (fun j _ => hpiece t j)
        have hLcont : Continuous L := by
          rw [hLsup]
          apply Continuous.finset_sup'_apply
          intro j _
          fun_prop
        have hweak : ∀ w, (normRisk S z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) : EReal) ≤
            value5 e S z a b ρ w := by
          intro w
          apply le_iInf
          intro q
          apply le_iInf
          intro hq
          have hslack : ∀ i, 0 ≤ q.slack i := fun i =>
            (hnonneg _).trans (hsample w q hq i)
          let g : E → ℝ := fun y => Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin N => q.slack i + q.lam * ‖y - z i‖)
          have hgcont : Continuous g := by
            apply Continuous.finset_inf'_apply
            intro i _
            fun_prop
          have hgle : ∀ y i, g y ≤ q.slack i + q.lam * ‖y - z i‖ := by
            intro y i
            exact Finset.inf'_le _ (Finset.mem_univ i)
          have hgnonneg : ∀ y, 0 ≤ g y := by
            intro y
            exact Finset.le_inf' _ _ fun i _ => add_nonneg (hslack i)
              (mul_nonneg hq.1 (norm_nonneg _))
          have hgpoint : ∀ x ∈ S, ∀ y, L (RegMT.Regress.pairing e w x) ≤
              g y + q.lam * ‖x - y‖ := by
            intro x hx y
            obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
              (fun i : Fin N => q.slack i + q.lam * ‖y - z i‖)
            change _ ≤ Finset.univ.inf' Finset.univ_nonempty _ + _
            rw [heq]
            calc
              L (RegMT.Regress.pairing e w x) ≤ q.slack i + q.lam * ‖x - z i‖ :=
                hpointwise w q hq i x hx
              _ ≤ q.slack i + q.lam * (‖x - y‖ + ‖y - z i‖) := by
                exact add_le_add_right (mul_le_mul_of_nonneg_left
                  (norm_sub_le_norm_sub_add_norm_sub x y (z i)) hq.1) _
              _ = _ := by ring
          let P := WassersteinDRO.Duality.empiricalDistribution z
          let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (L (RegMT.Regress.pairing e w x))
          have hf : Measurable f := (hLcont.comp (RegMT.Regress.pairing e w).continuous).measurable.ennreal_ofReal
          let C : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ * ∑ i, ENNReal.ofReal (q.slack i)
          have hgP : (∫⁻ y, ENNReal.ofReal (g y) ∂P) ≤ C := by
            dsimp [P, WassersteinDRO.Duality.empiricalDistribution, C]
            rw [MeasureTheory.lintegral_smul_measure]
            simp only [smul_eq_mul, MeasureTheory.lintegral_finsetSum_measure]
            gcongr with i
            rw [MeasureTheory.lintegral_dirac]
            apply ENNReal.ofReal_le_ofReal
            simpa using hgle (z i) i
          have hQbound : ∀ Q ∈ WassersteinDRO.Duality.ambiguitySet ρ 1 S P,
              expected Q (fun ξ => L (RegMT.Regress.pairing e w ξ)) ≤
                C + ENNReal.ofReal q.lam * ENNReal.ofReal ρ := by
            intro Q hQ
            have hcoupling : ∀ π : MeasureTheory.Measure (E × E),
                π.map Prod.fst = Q ∧ π.map Prod.snd = P →
                (∫⁻ x, f x ∂Q) ≤ C + ENNReal.ofReal q.lam *
                  (∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) := by
              intro π hπ
              have hae : ∀ᵐ x ∂π, x.1 ∈ S := by
                apply MeasureTheory.ae_of_ae_map measurable_fst.aemeasurable
                rw [hπ.1]
                exact MeasureTheory.ae_iff.mpr hQ.2.1
              calc
                (∫⁻ x, f x ∂Q) = ∫⁻ x : E × E, f x.1 ∂π := by
                  rw [← hπ.1, MeasureTheory.lintegral_map hf measurable_fst]
                _ ≤ ∫⁻ x : E × E, ENNReal.ofReal (g x.2) +
                    ENNReal.ofReal q.lam * ENNReal.ofReal ‖x.1 - x.2‖ ∂π := by
                  apply MeasureTheory.lintegral_mono_ae
                  filter_upwards [hae] with x hx
                  dsimp [f]
                  calc
                    ENNReal.ofReal (L (RegMT.Regress.pairing e w x.1)) ≤
                        ENNReal.ofReal (g x.2 + q.lam * ‖x.1 - x.2‖) :=
                      ENNReal.ofReal_le_ofReal (hgpoint x.1 hx x.2)
                    _ = _ := by
                      rw [ENNReal.ofReal_add (hgnonneg _) (mul_nonneg hq.1 (norm_nonneg _)),
                        ENNReal.ofReal_mul hq.1]
                _ = (∫⁻ x : E × E, ENNReal.ofReal (g x.2) ∂π) + ENNReal.ofReal q.lam *
                    (∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) := by
                  rw [MeasureTheory.lintegral_add_left (show Measurable
                      (fun x : E × E => ENNReal.ofReal (g x.2)) from
                      (hgcont.measurable.comp measurable_snd).ennreal_ofReal) _,
                    MeasureTheory.lintegral_const_mul' _ _ (by simp)]
                _ ≤ C + ENNReal.ofReal q.lam *
                    (∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) := by
                  gcongr
                  rw [← MeasureTheory.lintegral_map hgcont.measurable.ennreal_ofReal measurable_snd, hπ.2]
                  exact hgP
            have hdist : WassersteinDRO.Duality.wassersteinDistance 1 Q P =
                ⨅ (π : MeasureTheory.Measure (E × E)) (_ : π.map Prod.fst = Q ∧ π.map Prod.snd = P),
                  ∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π := by
              simp [WassersteinDRO.Duality.wassersteinDistance]
            have hbound : (∫⁻ x, f x ∂Q) ≤ C + ENNReal.ofReal q.lam *
                WassersteinDRO.Duality.wassersteinDistance 1 Q P := by
              by_cases hlam : q.lam = 0
              · have hfin : WassersteinDRO.Duality.wassersteinDistance 1 Q P < ⊤ :=
                  lt_of_le_of_lt hQ.2.2 ENNReal.ofReal_lt_top
                rw [hdist, iInf_lt_iff] at hfin
                obtain ⟨π, hπ⟩ := hfin
                rw [iInf_lt_iff] at hπ
                obtain ⟨hπ, _⟩ := hπ
                simpa [hlam] using hcoupling π hπ
              · rw [hdist, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hq.1 (Ne.symm hlam))) (by simp), ENNReal.add_iInf]
                apply le_iInf
                intro π
                rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hq.1 (Ne.symm hlam))) (by simp), ENNReal.add_iInf]
                exact le_iInf (fun hπ => hcoupling π hπ)
            apply hbound.trans
            gcongr
            exact hQ.2.2
          have hnr : normRisk S z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) ≤
              C + ENNReal.ofReal q.lam * ENNReal.ofReal ρ :=
            iSup_le fun Q => iSup_le fun hQ => hQbound Q hQ
          have hobj : ((C + ENNReal.ofReal q.lam * ENNReal.ofReal ρ : ℝ≥0∞) : EReal) =
              ((q.lam * ρ + (N : ℝ)⁻¹ * ∑ i, q.slack i : ℝ) : EReal) := by
            have hC : C = ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i, q.slack i) := by
              dsimp [C]
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
                ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast,
                ENNReal.ofReal_sum_of_nonneg (fun i _ => hslack i)]
            rw [hC, ← ENNReal.ofReal_mul hq.1, ← ENNReal.ofReal_add
              (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg (fun i _ => hslack i)))
              (mul_nonneg hq.1 hρ), EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg
                (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg (fun i _ => hslack i)))
                (mul_nonneg hq.1 hρ))]
            congr 1
            ring
          exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hnr).trans_eq hobj
        have hminimax : ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
            [NormedAddCommGroup Y] [NormedSpace ℝ Y]
            (D : Set X) (T : Set Y), D.Nonempty → Convex ℝ D → IsCompact D → Convex ℝ T →
            ∀ (F : X → Y → ℝ),
            (∀ y ∈ T, Continuous (fun x => F x y)) →
            (∀ x ∈ D, Continuous (F x)) →
            (∀ y ∈ T, ConvexOn ℝ D (fun x => F x y)) →
            (∀ x ∈ D, ConcaveOn ℝ T (F x)) →
            ∀ R : EReal, (∀ y ∈ T, ∃ x ∈ D, (F x y : EReal) ≤ R) →
            ∃ x ∈ D, ∀ y ∈ T, (F x y : EReal) ≤ R := by
          intro X Y _ _ _ _ D T hDne hDc hDk hTc F hFx hFy hFcx hFcy R hR
          let G : X → EReal := fun x => ⨆ y ∈ T, (F x y : EReal)
          have hGc : LowerSemicontinuousOn G D := by
            intro x hx
            apply lowerSemicontinuousWithinAt_iSup
            intro y
            apply lowerSemicontinuousWithinAt_iSup
            intro hy
            exact ((continuous_coe_real_ereal.comp (hFx y hy)).continuousWithinAt).lowerSemicontinuousWithinAt
          obtain ⟨x, hx, hxmin⟩ := hGc.exists_isMinOn hDne hDk
          refine ⟨x, hx, fun y hy => (show (F x y : EReal) ≤ G x from
            le_iSup_of_le y (le_iSup_of_le hy le_rfl)).trans ?_⟩
          have hmin : G x ≤ ⨅ x ∈ D, G x := le_iInf fun x' => le_iInf fun hx' => hxmin hx'
          apply hmin.trans
          change (⨅ x ∈ D, ⨆ y ∈ T, (F x y : EReal)) ≤ R
          rw [Sion.minimax' (f := fun x y => (F x y : EReal)) hDne hDc hDk
            (fun y hy => (continuous_coe_real_ereal.comp (hFx y hy)).lowerSemicontinuous.lowerSemicontinuousOn D)
            (fun y hy => QuasiconvexOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone (hFcx y hy).quasiconvexOn) hTc
            (fun x hx => (continuous_coe_real_ereal.comp (hFy x hx)).upperSemicontinuous.upperSemicontinuousOn T)
            (fun x hx => QuasiconcaveOn.monotone_comp (g := Real.toEReal) EReal.coe_strictMono.monotone (hFcy x hx).quasiconcaveOn)]
          apply iSup_le
          intro y
          apply iSup_le
          intro hy
          obtain ⟨x, hx, hxy⟩ := hR y hy
          exact (iInf_le_of_le x (iInf_le_of_le hx le_rfl)).trans hxy
        have hstrong : ∀ w, value5 e S z a b ρ w ≤
            (normRisk S z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) : EReal) := by
          intro w
          let ℓ := RegMT.Regress.pairing e w
          let f : E → ℝ := fun x => L (ℓ x)
          let K : ℝ := ∑ j, ‖a j • ℓ‖
          have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
          have hjK : ∀ j, ‖a j • ℓ‖ ≤ K := by
            intro j
            exact Finset.single_le_sum (f := fun j : Fin J => ‖a j • ℓ‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          have hfK : ∀ x y, f x ≤ f y + K * ‖x - y‖ := by
            intro x y
            obtain ⟨j, hj⟩ := hmax (ℓ x)
            have hy := hpiece (ℓ y) j
            have hd : (a j • ℓ) (x - y) ≤ K * ‖x - y‖ := by
              calc
                (a j • ℓ) (x - y) ≤ ‖(a j • ℓ) (x - y)‖ := le_abs_self _
                _ ≤ ‖a j • ℓ‖ * ‖x - y‖ := (a j • ℓ).le_opNorm _
                _ ≤ _ := mul_le_mul_of_nonneg_right (hjK j) (norm_nonneg _)
            simp only [map_sub, smul_apply, smul_eq_mul] at hd
            dsimp [f]
            rw [hj]
            linarith
          let q0 : Program5 E N J := ⟨K, fun i => f (z i), fun _ j => a j • ℓ⟩
          have hq0 : feasible5 e S z a b w q0 := by
            refine ⟨hK, fun i j => ⟨?_, hjK j⟩⟩
            change support S (a j • ℓ - a j • ℓ) +
              ((b j + (a j • ℓ) (z i) : ℝ) : EReal) ≤ (f (z i) : EReal)
            rw [sub_self, hzero, zero_add]
            apply EReal.coe_le_coe_iff.mpr
            simpa [f, ℓ, add_comm] using hpiece (ℓ (z i)) j
          let B : ℝ := (N : ℝ)⁻¹ * ∑ i, f (z i)
          have hB : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun i _ => hnonneg _)
          let R : EReal := normRisk S z ρ f
          have hRnonneg : 0 ≤ R := EReal.coe_ennreal_nonneg _
          have hRfinite : R ≠ ⊤ := by
            have hu : R ≤ ((K * ρ + B : ℝ) : EReal) :=
              (hweak w).trans (iInf_le_of_le q0 (iInf_le_of_le hq0 le_rfl))
            exact ne_of_lt (hu.trans_lt (EReal.coe_lt_top _))
          let r : ℝ := R.toReal
          have hr : (r : EReal) = R := EReal.coe_toReal hRfinite (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hRnonneg))
          let H : (Fin N → S) → ℝ × ℝ := fun ξ =>
            ((N : ℝ)⁻¹ * ∑ i, ‖(ξ i : E) - z i‖, (N : ℝ)⁻¹ * ∑ i, f (ξ i))
          let A : Set (ℝ × ℝ) := convexHull ℝ (Set.range H)
          have hAc : Convex ℝ A := convex_convexHull _ _
          have hbase : (0, B) ∈ A := by
            apply subset_convexHull ℝ _
            refine ⟨fun i => ⟨z i, hz i⟩, ?_⟩
            simp [H, B]
          have hAtransport : ∀ y ∈ A, 0 ≤ y.1 ∧ 0 ≤ y.2 ∧
              ∃ π : MeasureTheory.Measure (E × E),
                π Set.univ = 1 ∧ π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z ∧
                (π.map Prod.fst) Sᶜ = 0 ∧
                (∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) = ENNReal.ofReal y.1 ∧
                (∫⁻ x : E × E, ENNReal.ofReal (f x.1) ∂π) = ENNReal.ofReal y.2 := by
            let T : Set (ℝ × ℝ) := {y | 0 ≤ y.1 ∧ 0 ≤ y.2 ∧
              ∃ π : MeasureTheory.Measure (E × E), π Set.univ = 1 ∧
                π.map Prod.snd = WassersteinDRO.Duality.empiricalDistribution z ∧
                (π.map Prod.fst) Sᶜ = 0 ∧
                (∫⁻ x : E × E, ENNReal.ofReal ‖x.1 - x.2‖ ∂π) = ENNReal.ofReal y.1 ∧
                (∫⁻ x : E × E, ENNReal.ofReal (f x.1) ∂π) = ENNReal.ofReal y.2}
            change A ⊆ T
            apply convexHull_min
            · rintro y ⟨ξ, rfl⟩
              refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
                (Finset.sum_nonneg fun _ _ => norm_nonneg _),
                mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
                (Finset.sum_nonneg fun _ _ => hnonneg _), ?_⟩
              let π : MeasureTheory.Measure (E × E) :=
                (N : ℝ≥0∞)⁻¹ • ∑ i, MeasureTheory.Measure.dirac ((ξ i : E), z i)
              refine ⟨π, ?_, ?_, ?_, ?_, ?_⟩
              · simp [π, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.finsetSum_apply,
                  hN.ne', ENNReal.inv_mul_cancel]
              · dsimp [π, WassersteinDRO.Duality.empiricalDistribution]
                rw [MeasureTheory.Measure.map_smul]
                congr 1
                rw [MeasureTheory.Measure.map_finset_sum measurable_snd.aemeasurable]
                simp [MeasureTheory.Measure.map_dirac]
              · rw [MeasureTheory.Measure.map_apply measurable_fst hclosed.measurableSet.compl]
                simp [π, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.finsetSum_apply,
                  MeasureTheory.Measure.dirac_apply, (ξ _).property]
              · dsimp [π, H]
                rw [MeasureTheory.lintegral_smul_measure]
                simp only [smul_eq_mul, MeasureTheory.lintegral_finsetSum_measure,
                  MeasureTheory.lintegral_dirac]
                rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
                  ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
              · dsimp [π, H]
                rw [MeasureTheory.lintegral_smul_measure]
                simp only [smul_eq_mul, MeasureTheory.lintegral_finsetSum_measure,
                  MeasureTheory.lintegral_dirac]
                rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
                  ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg _)]
            · intro x hx y hy a b ha hb hab
              obtain ⟨hx0, hx1, π, hπ1, hπ2, hπS, hπc, hπf⟩ := hx
              obtain ⟨hy0, hy1, τ, hτ1, hτ2, hτS, hτc, hτf⟩ := hy
              have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
                rw [← ENNReal.ofReal_add ha hb, hab]; simp
              have hcomb : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v →
                  ENNReal.ofReal a * ENNReal.ofReal u + ENNReal.ofReal b * ENNReal.ofReal v =
                    ENNReal.ofReal (a * u + b * v) := by
                intro u v hu hv
                rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
                  ← ENNReal.ofReal_add (mul_nonneg ha hu) (mul_nonneg hb hv)]
              change 0 ≤ a*x.1+b*y.1 ∧ 0 ≤ a*x.2+b*y.2 ∧ _
              refine ⟨by positivity, by positivity,
                ENNReal.ofReal a • π + ENNReal.ofReal b • τ, ?_, ?_, ?_, ?_, ?_⟩
              · simp [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
                  hπ1, hτ1, hab']
              · rw [MeasureTheory.Measure.map_add _ _ measurable_snd,
                  MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_smul, hπ2, hτ2,
                  ← add_smul, hab', one_smul]
              · rw [MeasureTheory.Measure.map_add _ _ measurable_fst,
                  MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_smul]
                simp [MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply, hπS, hτS]
              · rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
                  MeasureTheory.lintegral_smul_measure, smul_eq_mul, smul_eq_mul, hπc, hτc]
                exact hcomb _ _ hx0 hy0
              · rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
                  MeasureTheory.lintegral_smul_measure, smul_eq_mul, smul_eq_mul, hπf, hτf]
                exact hcomb _ _ hx1 hy1
          have hbudget : ∀ y ∈ A, y.1 ≤ ρ → y.2 ≤ r := by
            intro y hy hc
            obtain ⟨hc0, hv0, π, hπ1, hπ2, hπS, hπc, hπf⟩ := hAtransport y hy
            have hQ : π.map Prod.fst ∈ WassersteinDRO.Duality.ambiguitySet ρ 1 S
                (WassersteinDRO.Duality.empiricalDistribution z) := by
              refine ⟨?_, hπS, ?_⟩
              · rw [MeasureTheory.Measure.map_apply measurable_fst MeasurableSet.univ]
                simpa using hπ1
              · simp only [WassersteinDRO.Duality.wassersteinDistance, Real.rpow_one,
                  one_div_one, ENNReal.rpow_one]
                apply (iInf_le_of_le π (iInf_le_of_le ⟨rfl, hπ2⟩ le_rfl)).trans
                rw [hπc]
                exact ENNReal.ofReal_le_ofReal hc
            have hfcont : Continuous f := hLcont.comp ℓ.continuous
            have hexp : expected (π.map Prod.fst) f = ENNReal.ofReal y.2 := by
              rw [expected, MeasureTheory.lintegral_map hfcont.measurable.ennreal_ofReal measurable_fst]
              exact hπf
            have hv : ENNReal.ofReal y.2 ≤ normRisk S z ρ f := by
              rw [← hexp]
              exact le_iSup_of_le (π.map Prod.fst) (le_iSup_of_le hQ le_rfl)
            apply EReal.coe_le_coe_iff.mp
            rw [hr]
            simpa [EReal.coe_ennreal_ofReal, max_eq_left hv0] using EReal.coe_ennreal_le_coe_ennreal_iff.mpr hv
          have hAK : ∀ y ∈ A, 0 ≤ y.1 ∧ y.2 ≤ B + K * y.1 := by
            apply convexHull_min
            · rintro y ⟨ξ, rfl⟩
              refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
                (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
              dsimp [H, B]
              have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hfK (ξ i) (z i))
              rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
              nlinarith [mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg N))]
            · intro x hx y hy a b ha hb hab
              change 0 ≤ x.1 ∧ x.2 ≤ B + K * x.1 at hx
              change 0 ≤ y.1 ∧ y.2 ≤ B + K * y.1 at hy
              change 0 ≤ a * x.1 + b * y.1 ∧
                a * x.2 + b * y.2 ≤ B + K * (a * x.1 + b * y.1)
              constructor
              · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
              · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2),
                  mul_nonneg hb (sub_nonneg.mpr hy.2)]
          have hpenalty : ∀ y ∈ A, ∃ lam ∈ Set.Icc 0 K,
              lam * ρ + y.2 - lam * y.1 ≤ r := by
            intro y hy
            by_cases hc : y.1 ≤ ρ
            · exact ⟨0, ⟨le_rfl, hK⟩, by simpa using hbudget y hy hc⟩
            · have hcp : 0 < y.1 := lt_of_le_of_lt hρ (lt_of_not_ge hc)
              let t := ρ / y.1
              have ht0 : 0 ≤ t := div_nonneg hρ hcp.le
              have ht1 : t ≤ 1 := (div_le_one hcp).mpr (le_of_lt (lt_of_not_ge hc))
              have htc : t * y.1 = ρ := div_mul_cancel₀ _ (ne_of_gt hcp)
              have hm : t • y + (1-t) • (0, B) ∈ A := hAc hy hbase ht0 (sub_nonneg.mpr ht1) (by ring)
              have hmc : (t • y + (1-t) • (0, B)).1 ≤ ρ := by simpa using htc.le
              have hmb := hbudget _ hm hmc
              have hk := (hAK y hy).2
              refine ⟨K, ⟨hK, le_rfl⟩, ?_⟩
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hmb
              nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hk)]
          obtain ⟨lam, hlam, hlambound⟩ := hminimax (Set.Icc 0 K) A
            ⟨0, le_rfl, hK⟩ (convex_Icc 0 K) isCompact_Icc hAc
            (fun (lam : ℝ) (y : ℝ × ℝ) => lam * ρ + y.2 - lam * y.1)
            (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
            (fun y hy => ⟨convex_Icc 0 K, by
              intro x hx y hy a b ha hb hab
              simp only [smul_eq_mul]
              apply le_of_eq
              rw [show b = 1 - a by linarith]
              ring⟩)
            (fun lam hlam => ⟨hAc, by
              intro x hx y hy a b ha hb hab
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              apply le_of_eq
              rw [show b = 1 - a by linarith]
              ring⟩) R (by
                intro y hy
                obtain ⟨lam, hlam, hle⟩ := hpenalty y hy
                exact ⟨lam, hlam, by rw [← hr]; exact EReal.coe_le_coe_iff.mpr hle⟩)
          have hseparable : ∀ ξ : Fin N → S,
              lam * ρ + (N : ℝ)⁻¹ * ∑ i, (f (ξ i) - lam * ‖(ξ i : E) - z i‖) ≤ r := by
            intro ξ
            have hh := hlambound (H ξ) (subset_convexHull ℝ _ ⟨ξ, rfl⟩)
            rw [← hr] at hh
            have hh' := EReal.coe_le_coe_iff.mp hh
            dsimp [H] at hh'
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            nlinarith
          let ψ : Fin N → S → ℝ := fun i x => f x - lam * ‖(x : E) - z i‖
          have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hNinv : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hNreal
          let : Nonempty S := hSne.to_subtype
          have hψbdd : ∀ i, BddAbove (Set.range (ψ i)) := by
            intro i
            refine ⟨(N : ℝ) * (r - lam * ρ), ?_⟩
            rintro v ⟨x, rfl⟩
            let ξ : Fin N → S := fun k => if k = i then x else ⟨z k, hz k⟩
            have hsum := hseparable ξ
            have hlow : ψ i x ≤ ∑ k, ψ k (ξ k) := by
              rw [← Finset.add_sum_erase Finset.univ (fun k => ψ k (ξ k)) (Finset.mem_univ i)]
              have hz' : 0 ≤ ∑ k ∈ Finset.univ.erase i, ψ k (ξ k) := by
                apply Finset.sum_nonneg
                intro k hk
                have hki := (Finset.mem_erase.mp hk).1
                simpa [ψ, ξ, hki] using hnonneg (ℓ (z k))
              simpa [ξ] using le_add_of_nonneg_right (a := ψ i x) hz'
            change lam * ρ + (N : ℝ)⁻¹ * ∑ k, ψ k (ξ k) ≤ r at hsum
            have hsum' : (N : ℝ)⁻¹ * ∑ k, ψ k (ξ k) ≤ r - lam * ρ := by linarith
            have hh := mul_le_mul_of_nonneg_left hsum' hNreal.le
            rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hNreal), one_mul] at hh
            exact hlow.trans (by nlinarith [hh])
          let s : Fin N → ℝ := fun i => ⨆ x : S, ψ i x
          have hψs : ∀ i x, ψ i x ≤ s i := fun i x => le_ciSup (hψbdd i) x
          have hsobj : lam * ρ + (N : ℝ)⁻¹ * ∑ i, s i ≤ r := by
            by_contra hn
            have hgap : 0 < lam * ρ + (N : ℝ)⁻¹ * ∑ i, s i - r := by linarith
            let δ := (lam * ρ + (N : ℝ)⁻¹ * ∑ i, s i - r) / 2
            have hδ : 0 < δ := half_pos hgap
            have hex : ∀ i, ∃ x : S, s i - δ < ψ i x := by
              intro i
              exact exists_lt_of_lt_ciSup (show s i - δ < s i by linarith)
            choose ξ hξ using hex
            have hsum : ∑ i, (s i - δ) < ∑ i, ψ i (ξ i) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hξ i)
            have hb := hseparable ξ
            change lam * ρ + (N : ℝ)⁻¹ * ∑ i, ψ i (ξ i) ≤ r at hb
            have hmul := mul_lt_mul_of_pos_left hsum hNinv
            simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul] at hmul
            have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * δ) = δ := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNreal), one_mul]
            rw [mul_sub, hcancel] at hmul
            dsimp [δ] at hmul
            linarith
          have hdual : ∀ i j, ∃ v : E →L[ℝ] ℝ, ‖v‖ ≤ lam ∧
              ∀ x ∈ S, a j * ℓ x + b j - v (x - z i) ≤ s i := by
            intro i j
            let D : Set (E →L[ℝ] ℝ) := Metric.closedBall 0 lam
            let F : (E →L[ℝ] ℝ) → E → ℝ := fun v x => a j * ℓ x + b j - v (x - z i)
            have hDne : D.Nonempty := ⟨0, by simpa [D] using hlam.1⟩
            have hDc : Convex ℝ D := convex_closedBall _ _
            have hDk : IsCompact D := isCompact_closedBall _ _
            have hFx : ∀ x ∈ S, Continuous (fun v => F v x) := by
              intro x hx
              exact continuous_const.sub ((ContinuousLinearMap.apply ℝ ℝ (x - z i)).continuous)
            have hFy : ∀ v ∈ D, Continuous (F v) := by
              intro v hv
              dsimp [F]
              fun_prop
            have hFcx : ∀ x ∈ S, ConvexOn ℝ D (fun v => F v x) := by
              intro x hx
              refine ⟨hDc, ?_⟩
              intro u hu v hv c d hc hd hcd
              dsimp [F]
              simp only [add_apply, smul_apply, smul_eq_mul]
              apply le_of_eq
              rw [show d = 1 - c by linarith]
              ring
            have hFcy : ∀ v ∈ D, ConcaveOn ℝ S (F v) := by
              intro v hv
              refine ⟨hconvex, ?_⟩
              intro x hx y hy c d hc hd hcd
              dsimp [F]
              simp only [map_add, map_sub, map_smul, smul_eq_mul]
              apply le_of_eq
              rw [show d = 1 - c by linarith]
              ring
            have hforall : ∀ x ∈ S, ∃ v ∈ D, (F v x : EReal) ≤ (s i : EReal) := by
              intro x hx
              obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (x - z i)
              refine ⟨lam • g, ?_, ?_⟩
              · change dist (lam • g) 0 ≤ lam
                rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam.1]
                exact (mul_le_mul_of_nonneg_left hg hlam.1).trans_eq (mul_one _)
              · apply EReal.coe_le_coe_iff.mpr
                change a j * ℓ x + b j - (lam • g) (x - z i) ≤ s i
                simp only [smul_apply, smul_eq_mul, hgx]
                exact (sub_le_sub_right (hpiece (ℓ x) j) _).trans (hψs i ⟨x, hx⟩)
            let G : (E →L[ℝ] ℝ) → EReal := fun v => ⨆ x ∈ S, (F v x : EReal)
            have hGc : LowerSemicontinuousOn G D := by
              intro v hv
              apply lowerSemicontinuousWithinAt_iSup
              intro x
              apply lowerSemicontinuousWithinAt_iSup
              intro hx
              exact ((continuous_coe_real_ereal.comp (hFx x hx)).continuousWithinAt).lowerSemicontinuousWithinAt
            obtain ⟨v, hv, hvmin⟩ := hGc.exists_isMinOn hDne hDk
            have hmin : G v ≤ ⨅ v ∈ D, G v := le_iInf fun v' => le_iInf fun hv' => hvmin hv'
            have hgv : G v ≤ (s i : EReal) := by
              apply hmin.trans
              change (⨅ v ∈ D, ⨆ x ∈ S, (F v x : EReal)) ≤ (s i : EReal)
              rw [Sion.minimax' (f := fun v x => (F v x : EReal)) hDne hDc hDk
                (fun x hx => (continuous_coe_real_ereal.comp (hFx x hx)).lowerSemicontinuous.lowerSemicontinuousOn D)
                (fun x hx => QuasiconvexOn.monotone_comp (g := Real.toEReal)
                  EReal.coe_strictMono.monotone (hFcx x hx).quasiconvexOn) hconvex
                (fun v hv => (continuous_coe_real_ereal.comp (hFy v hv)).upperSemicontinuous.upperSemicontinuousOn S)
                (fun v hv => QuasiconcaveOn.monotone_comp (g := Real.toEReal)
                  EReal.coe_strictMono.monotone (hFcy v hv).quasiconcaveOn)]
              apply iSup_le
              intro x
              apply iSup_le
              intro hx
              obtain ⟨v, hv, hle⟩ := hforall x hx
              exact (iInf_le_of_le v (iInf_le_of_le hv le_rfl)).trans hle
            refine ⟨v, by simpa [D] using hv, fun x hx => ?_⟩
            exact EReal.coe_le_coe_iff.mp ((show (F v x : EReal) ≤ G v from
              le_iSup_of_le x (le_iSup_of_le hx le_rfl)).trans hgv)
          choose v hvnorm hvbound using hdual
          let q : Program5 E N J := ⟨lam, s, v⟩
          have hq : feasible5 e S z a b w q := by
            refine ⟨hlam.1, fun i j => ⟨?_, hvnorm i j⟩⟩
            change support S (a j • ℓ - v i j) +
              ((b j + v i j (z i) : ℝ) : EReal) ≤ (s i : EReal)
            have hs : support S (a j • ℓ - v i j) ≤
                ((s i - (b j + v i j (z i)) : ℝ) : EReal) := by
              apply iSup_le
              intro x
              apply iSup_le
              intro hx
              apply EReal.coe_le_coe_iff.mpr
              simp only [sub_apply, smul_apply, smul_eq_mul]
              have hb := hvbound i j x hx
              rw [map_sub] at hb
              linarith
            calc
              support S (a j • ℓ - v i j) + ((b j + v i j (z i) : ℝ) : EReal) ≤
                  ((s i - (b j + v i j (z i)) : ℝ) : EReal) +
                    ((b j + v i j (z i) : ℝ) : EReal) := add_le_add_left hs _
              _ = _ := by rw [← EReal.coe_add]; congr 1; ring
          apply (iInf_le_of_le q (iInf_le_of_le hq le_rfl)).trans
          change ((lam * ρ + (N : ℝ)⁻¹ * ∑ i, s i : ℝ) : EReal) ≤ R
          rw [← hr]
          exact EReal.coe_le_coe_iff.mpr hsobj
        have hmain : ∀ w : Fin n → ℝ,
            (normRisk S z ρ (fun ξ => L (RegMT.Regress.pairing e w ξ)) : EReal) =
              value5 e S z a b ρ w := by
          intro w
          apply le_antisymm
          · exact hweak w
          · exact hstrong w
        exact ⟨hmain, iInf_congr hmain⟩
