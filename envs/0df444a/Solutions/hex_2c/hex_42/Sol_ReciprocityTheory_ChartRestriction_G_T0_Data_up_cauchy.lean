-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.T0.Data.up_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:22:37.989764+00:00
-- url     : https://prove2.me/submissions/75ed931d-a80a-4979-b732-23a179b75750

import Definitions.hex_d0.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_IrreducibleFactorHeightBound
import Definitions.hex_57.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_CoeffEvWMem
import Definitions.hex_6a.hex_bc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_PTNonempty
import Definitions.hex_2e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormLineSectionPow
import Theorems.hex_4a.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_evc_eq
import Theorems.hex_55.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_w_eq_smul
import Theorems.hex_a7.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_lineSection_pow_mem
import Theorems.hex_1e.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_lineSection_pow_ne
import Theorems.hex_a6.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_norm_lineSection_pow
import Theorems.hex_95.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_map_evW_global
import Theorems.hex_fc.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_meanK_mono
import Theorems.hex_ff.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_meanK_affine
import Theorems.hex_c9.hex_7a.Thm_BlockPoly_translEquiv_apply
import Theorems.hex_45.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_T0_GaussGen_translSEquiv_apply
import Theorems.hex_98.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_T0_coeff_Ey_le
import Theorems.hex_83.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_T0_coeff_evW_mem
import Theorems.hex_70.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_T0_evW_factor
import Theorems.hex_28.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_T0_exists_embedding_over
import Theorems.hex_9f.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_T0_map_evW_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] BlockPoly.translEquiv_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.GaussGen.translSEquiv_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open NumberField
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
open ReciprocityTheory.ChartRestriction.G.T0.Data
variable (d : Data K ι Ω WT A)
namespace ReciprocityTheory.ChartRestriction.G.T0.Data
theorem _root_.solution (hd : d.AxH 𝒜) (hdel : 1 ≤ d.del) (c : ι) (F1 : MvPolynomial (UXVar d.D d.N) K)
    (deF : ℕ) (hxF : XHom deF F1)
    (hker : ∀ (n : ℕ) (Q : MvPolynomial (UXVar d.D d.N) K), XHom n Q → (d.evc c Q = 0 ↔ F1 ∣ Q))
    (Q : MvPolynomial (UXVar d.D d.N) (𝓞 K)) (hQx : XHom d.n96 (mapK Q))
    (hQu : UDegLE d.n96' (mapK Q)) (hQ : ¬ F1 ∣ mapK Q) :
    ∃ g ∈ Submodule.span (𝓞 K)
        (Set.range fun s : Fin d.n96 → Fin (d.N + 1) => ∏ k, d.w (s k)), g c ≠ 0 ∧
      meanK (fun sg => Real.log (d.supNc c sg (d.n96 • d.wL) (g c))) ≤
        meanK (fun σ => Real.log (qnorm σ F1 d.n96 d.n96' Q)) +
          1 / 2 * Real.log (cardUX d.D d.N d.n96 d.n96') +
          d.n96 * (d.laW + Real.log (d.N + 1 : ℕ)) := by
  classical
  have := hd.tower c
  have := hd.towerO c
  have hn1 : 1 ≤ d.n96 := by
    unfold n96
    have : 0 < d.N + 1 := Nat.succ_pos _
    have : 0 < (d.D + 2) * (d.N + 1) := by positivity
    have : 0 < 8 * ((d.D + 2) * (d.N + 1)) ^ 2 * (d.D + 1) * d.del * (1 + ⌈d.PO⌉₊) := by positivity
    omega
  set n := d.n96 with hn
  set n' := d.n96' with hn'
  set w0 := d.w (d.jc c) c with hw0
  set y : Fin (d.N + 1) → Ω c := fun j => ratio (Ω := Ω c) (d.w j c) w0 with hy
  have hwy : (fun j => d.w j c) = fun j => algebraMap (Ω c) (A c) (y j) * w0 :=
    funext fun j => by rw [← Algebra.smul_def]; exact d.w_eq_smul hd c j
  have hfac : ∀ (m : ℕ) (R : MvPolynomial (UXVar d.D d.N) K), XHom m R →
      d.evc c R = MvPolynomial.map (algebraMap (Ω c) (A c)) (evW (R := K) y R) *
        MvPolynomial.C (w0 ^ m) := by
    intro m R hR
    rw [d.evc_eq, hwy]
    exact evW_factor y w0 R hR
  have hcoef : ∀ (m : ℕ) (R : MvPolynomial (UXVar d.D d.N) K), XHom m R → ∀ β,
      MvPolynomial.coeff β (d.evc c R) = MvPolynomial.coeff β (evW (R := K) y R) • w0 ^ m := by
    intro m R hR β
    rw [hfac m R hR, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      Algebra.smul_def, mul_comm]

  have hF1 : evW (R := K) y F1 = 0 := by
    have h0 : d.evc c F1 = 0 := (hker deF F1 hxF).mpr dvd_rfl
    ext β
    have := hcoef deF F1 hxF β
    rw [h0, MvPolynomial.coeff_zero] at this
    rw [MvPolynomial.coeff_zero]
    exact (smul_eq_zero.mp this.symm).resolve_right (d.lineSection_pow_ne hd c deF)

  have hQk : d.evc c (mapK Q) ≠ 0 := fun h => hQ ((hker n _ hQx).mp h)
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.mp hQk
  have hQxO : XHom n Q := by
    intro s hs
    apply hQx s
    rwa [mapK, MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 K) K)]
  set g := MvPolynomial.coeff β (evW (R := 𝓞 K) (D := d.D) d.w Q) with hgdef
  have hgc : g c = MvPolynomial.coeff β (d.evc c (mapK Q)) := by
    rw [← d.map_evW_global hd c Q, MvPolynomial.coeff_map]; rfl
  set φ := MvPolynomial.coeff β (evW (R := K) y (mapK Q)) with hφdef
  have hgφ : g c = φ • w0 ^ n := by rw [hgc, hcoef n _ hQx β]
  have hgne : g c ≠ 0 := by rw [hgc]; exact hβ
  have hφ : φ ≠ 0 := by rintro h; apply hgne; rw [hgφ, h, zero_smul]
  have hgmem : g c ∈ 𝒜 c (n • d.wL) := by rw [hgφ]; exact Submodule.smul_mem _ φ (d.lineSection_pow_mem hd c n)
  refine ⟨g, by convert coeff_evW_mem d.w Q hQxO β <;> first | rfl | exact Module.ext' _ _ (fun r m => funext fun i => by haveI := hd.towerO i; simp only [Algebra.smul_def, Pi.smul_apply, Pi.mul_apply]; rw [IsScalarTower.algebraMap_apply (𝓞 K) K (A i) r]; rfl), hgne, ?_⟩

  set S : (K →+* ℂ) → ℝ := fun sg => ⨆ j, Real.log (d.supN sg d.wL (d.w j)) with hS
  have hcardpos : (0 : ℝ) < cardUX d.D d.N n n' := by
    unfold cardUX
    exact_mod_cast Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  set Cst : (K →+* ℂ) → ℝ := fun sg =>
    Real.sqrt (cardUX d.D d.N n n') * (((d.N + 1 : ℕ) : ℝ) * Real.exp (S sg)) ^ n with hCst
  have hCpos : ∀ sg, 0 < Cst sg := fun sg => by
    simp only [hCst]
    have : (0 : ℝ) < ((d.N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have := Real.sqrt_pos.mpr hcardpos
    positivity
  have hbound : ∀ (sg : K →+* ℂ) (P : PT (Ω := Ω c) sg),
      d.nrm c (n • d.wL) (g c) P ≤ qnorm sg F1 n n' Q * Cst sg := by
    intro sg P
    have hP : (P : Ω c →+* ℂ).comp (algebraMap K (Ω c)) = sg := P.2

    have hwj : ∀ j, ‖(P : Ω c →+* ℂ) (y j)‖ * d.nrm c d.wL w0 P ≤ Real.exp (S sg) := by
      intro j
      have hle : ‖(P : Ω c →+* ℂ) (y j)‖ * d.nrm c d.wL w0 P = d.nrm c d.wL (d.w j c) P := by
        by_cases hyj : y j = 0
        · have : d.w j c = 0 := by rw [d.w_eq_smul hd c j]; simp only [hy] at hyj; rw [hyj, zero_smul]
          rw [this, hd.nrm_zero, hyj, map_zero, norm_zero, zero_mul]
        · conv_rhs => rw [d.w_eq_smul hd c j]
          rw [hd.nrm_smul c P (y j) (hd.w_mem _ c) (hd.w_base c) hyj]
      rw [hle]
      have hmemW : d.w j ∈ d.WW := by rw [hd.WW_span]; exact Submodule.subset_span ⟨j, rfl⟩
      have hb := hd.bdd sg d.wL (d.w j) (Or.inl ⟨hmemW, rfl⟩)
      have h1 : d.nrm c d.wL (d.w j c) P ≤ d.supN sg d.wL (d.w j) :=
        le_ciSup hb (⟨c, P⟩ : Σ c, PT (Ω := Ω c) sg)
      by_cases hs : d.supN sg d.wL (d.w j) ≤ 0
      · exact h1.trans (hs.trans (Real.exp_pos _).le)
      · replace hs := not_le.mp hs
        refine h1.trans ?_
        rw [← Real.exp_log hs]
        exact Real.exp_le_exp.mpr
          (le_ciSup (f := fun j => Real.log (d.supN sg d.wL (d.w j))) (Finite.bddAbove_range _) j)
    have hnrm0 : 0 ≤ d.nrm c d.wL w0 P := (hd.nrm_pos c P (hd.w_mem _ c) (hd.w_base c)).le
    have hsum : (∑ j, ‖(P : Ω c →+* ℂ) (y j)‖) * d.nrm c d.wL w0 P ≤
        ((d.N + 1 : ℕ) : ℝ) * Real.exp (S sg) := by
      rw [Finset.sum_mul]
      calc ∑ j, ‖(P : Ω c →+* ℂ) (y j)‖ * d.nrm c d.wL w0 P ≤ ∑ _j : Fin (d.N + 1), Real.exp (S sg) :=
            Finset.sum_le_sum fun j _ => hwj j
        _ = _ := by simp

    have hval : d.nrm c (n • d.wL) (g c) P =
        ‖MvPolynomial.coeff β (Ey (D := d.D) (fun j => (P : Ω c →+* ℂ) (y j))
          (MvPolynomial.map sg (mapK Q)))‖ * d.nrm c d.wL w0 P ^ n := by
      rw [hgφ, hd.nrm_smul c P φ (d.lineSection_pow_mem hd c n) (d.lineSection_pow_ne hd c n) hφ,
        d.norm_lineSection_pow hd c P n hn1, ← map_evW_eq (P : Ω c →+* ℂ) sg hP, MvPolynomial.coeff_map]

    have hQ' : ∀ P' : {P' : MvPolynomial (UXVar d.D d.N) ℂ //
        XHom n (MvPolynomial.map sg F1 * P') ∧ UDegLE n' (MvPolynomial.map sg F1 * P')},
        d.nrm c (n • d.wL) (g c) P / Cst sg ≤
          ReciprocityTheory.MultiplicativeHeights.polyL2 (MvPolynomial.map (sg.comp (algebraMap (𝓞 K) K)) Q +
            MvPolynomial.map sg F1 * P'.1) := by
      intro P'
      set R := MvPolynomial.map (sg.comp (algebraMap (𝓞 K) K)) Q + MvPolynomial.map sg F1 * P'.1
      have hRQ : MvPolynomial.map (sg.comp (algebraMap (𝓞 K) K)) Q = MvPolynomial.map sg (mapK Q) := by
        rw [mapK, MvPolynomial.map_map]
      have hRx : XHom n R := by
        intro s hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
        · rw [hRQ] at h; exact hQx s (MvPolynomial.support_map_subset _ _ h)
        · exact P'.2.1 s h
      have hRu : UDegLE n' R := by
        intro s hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
        · rw [hRQ] at h; exact hQu s (MvPolynomial.support_map_subset _ _ h)
        · exact P'.2.2 s h
      have hER : Ey (D := d.D) (fun j => (P : Ω c →+* ℂ) (y j)) R =
          Ey (D := d.D) (fun j => (P : Ω c →+* ℂ) (y j)) (MvPolynomial.map sg (mapK Q)) := by
        simp only [R, map_add, map_mul, hRQ, ← map_evW_eq (P : Ω c →+* ℂ) sg hP, hF1, map_zero,
          zero_mul, add_zero]
      have hC := coeff_Ey_le R hRx hRu (fun j => (P : Ω c →+* ℂ) (y j)) β
      rw [hER] at hC
      rw [div_le_iff₀ (hCpos sg), hval]
      simp only [hCst]
      have hL2 : 0 ≤ ReciprocityTheory.MultiplicativeHeights.polyL2 R := by unfold ReciprocityTheory.MultiplicativeHeights.polyL2; positivity
      have hpow : (∑ j, ‖(P : Ω c →+* ℂ) (y j)‖) ^ n * d.nrm c d.wL w0 P ^ n ≤
          (((d.N + 1 : ℕ) : ℝ) * Real.exp (S sg)) ^ n := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hsum n
      calc ‖MvPolynomial.coeff β _‖ * d.nrm c d.wL w0 P ^ n
          ≤ (ReciprocityTheory.MultiplicativeHeights.polyL2 R * Real.sqrt (cardUX d.D d.N n n') *
              (∑ j, ‖(P : Ω c →+* ℂ) (y j)‖) ^ n) * d.nrm c d.wL w0 P ^ n := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simpa [cardUX] using hC
        _ = ReciprocityTheory.MultiplicativeHeights.polyL2 R * Real.sqrt (cardUX d.D d.N n n') *
              ((∑ j, ‖(P : Ω c →+* ℂ) (y j)‖) ^ n * d.nrm c d.wL w0 P ^ n) := by ring
        _ ≤ ReciprocityTheory.MultiplicativeHeights.polyL2 R * Real.sqrt (cardUX d.D d.N n n') *
              (((d.N + 1 : ℕ) : ℝ) * Real.exp (S sg)) ^ n := by gcongr
        _ = _ := by ring
    have hne : Nonempty {P' : MvPolynomial (UXVar d.D d.N) ℂ //
        XHom n (MvPolynomial.map sg F1 * P') ∧ UDegLE n' (MvPolynomial.map sg F1 * P')} :=
      ⟨⟨0, by simp [XHom], by simp [UDegLE]⟩⟩
    have := le_ciInf hQ'
    rw [div_le_iff₀ (hCpos sg)] at this
    exact this

  have hsg : ∀ sg : K →+* ℂ, Real.log (d.supNc c sg (n • d.wL) (g c)) ≤
      Real.log (qnorm sg F1 n n' Q) + 1 / 2 * Real.log (cardUX d.D d.N n n') +
        n * (S sg + Real.log (d.N + 1 : ℕ)) := by
    intro sg
    obtain ⟨P0, hP0⟩ := exists_embedding_over (hd.fg c) sg
    haveI : Nonempty (PT (Ω := Ω c) sg) := ⟨⟨P0, hP0⟩⟩
    have hsup : d.supNc c sg (n • d.wL) (g c) ≤ qnorm sg F1 n n' Q * Cst sg :=
      ciSup_le fun P => hbound sg P
    have hpos0 : 0 < d.nrm c (n • d.wL) (g c) P0 := hd.nrm_pos c P0 hgmem hgne
    have hsuppos : 0 < d.supNc c sg (n • d.wL) (g c) :=
      hpos0.trans_le (le_ciSup ⟨qnorm sg F1 n n' Q * Cst sg, by
        rintro _ ⟨P, rfl⟩; exact hbound sg P⟩ (⟨P0, hP0⟩ : PT (Ω := Ω c) sg))
    have hqpos : 0 < qnorm sg F1 n n' Q := by
      by_contra hq
      replace hq := not_lt.mp hq
      have := mul_nonpos_of_nonpos_of_nonneg hq (hCpos sg).le
      linarith
    have hexp : 0 < Real.exp (S sg) := Real.exp_pos _
    have hN : (0 : ℝ) < ((d.N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    calc Real.log (d.supNc c sg (n • d.wL) (g c)) ≤ Real.log (qnorm sg F1 n n' Q * Cst sg) :=
          Real.log_le_log hsuppos hsup
      _ = _ := by
          simp only [hCst]
          rw [Real.log_mul hqpos.ne' (hCpos sg).ne', Real.log_mul (Real.sqrt_pos.mpr hcardpos).ne'
            (by positivity), Real.log_sqrt hcardpos.le, Real.log_pow, Real.log_mul hN.ne' hexp.ne',
            Real.log_exp]
          ring
  calc meanK (fun sg => Real.log (d.supNc c sg (n • d.wL) (g c)))
      ≤ meanK (fun sg => Real.log (qnorm sg F1 n n' Q) + 1 / 2 * Real.log (cardUX d.D d.N n n') +
          n * (S sg + Real.log (d.N + 1 : ℕ))) := meanK_mono hsg
    _ = _ := by rw [meanK_affine]; rfl
end ReciprocityTheory.ChartRestriction.G.T0.Data
