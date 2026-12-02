-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.arithmeticPoincareLelong_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:34.661724+00:00
-- url     : https://prove2.me/submissions/5667d6ac-b9a0-4fa9-96ff-606c49eefc31

import Definitions.hex_a2.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedC
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsIntegral_eq_mInt
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_19.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSectionOn_inv_one
import Theorems.hex_ac.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSection_lift
import Theorems.hex_ba.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isSmoothHerm_inv
import Theorems.hex_3f.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_locDens_cons_congr
import Theorems.hex_4f.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNormSec_lift
import Theorems.hex_fc.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_logNorm_inv_one
import Theorems.hex_48.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mInt_congr
import Theorems.hex_a8.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_germ
import Theorems.hex_61.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_smooth_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.M
private theorem fin_cons_log_h_pot_eq_pot_fin_cons {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {n : ℕ} (C : HermLine ι) (L : Fin n → HermLine ι) :
    (Fin.cons (fun z => Real.log (C.h z)) (pot L) : Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) =
      pot (Fin.cons C L : Fin (n + 1) → HermLine ι) := by
  funext j z
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp [pot]
private theorem isSmoothHerm_fin_cons {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {n : ℕ} {C : HermLine ι} {L : Fin n → HermLine ι}
    (hC : IsSmoothHerm C) (hL : ∀ j, IsSmoothHerm (L j)) :
    ∀ j, IsSmoothHerm ((Fin.cons C L : Fin (n + 1) → HermLine ι) j) := by
  intro j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simpa using hC
  · simpa using hL i
private theorem potOf_fin_cons_eq_fin_cons_potOf {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e n : ℕ} (R : AnLogRes P J e)
    (C : HermLine ι) (L : Fin n → HermLine ι) :
    (fun j => potOf R ((Fin.cons C L : Fin (n + 1) → HermLine ι) j)) =
      (Fin.cons (potOf R C) fun i => potOf R (L i) : Fin (n + 1) → ReciprocityTheory.AnForm.M.LocPot R.X) := by
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
end ReciprocityTheory.ChartRestriction.G.Geo
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial ReciprocityTheory.AnForm.M
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement)
    (hG : GoodProjExistsStatement) (hPL : ReciprocityTheory.AnForm.M.PoincareLelongStatement)
    (hInd : ReciprocityTheory.AnForm.M.SNCInducedAtlasStatement) (hPush : ResDivPushStatement) :
    ArithmeticPoincareLelongFormula := by
  intro K _ ι _ P n L A B s hP hL hA hBs hB0 hs
  obtain ⟨-, ⟨hPr, -, -⟩, -, -⟩ := id hP
  obtain ⟨a, -, hsa, hsP⟩ := id hs
  have hJ : IsMultiHomogIdeal (Ideal.span {s}) := by
    refine ⟨{s}, ?_, rfl⟩
    rintro f rfl
    exact ⟨a, hsa⟩
  have hJP : ¬ Ideal.span {s} ≤ P := fun h => hsP (h (Ideal.mem_span_singleton_self s))
  obtain ⟨J, hJs, -, -, ⟨R⟩⟩ := hE K ι P (Ideal.span {s}) (n + 1) hP hJ hJP
  have hzero : ∀ z ∈ mcPts P, eval z (map (Int.castRingHom ℂ) s) = 0 → z ∈ mcPts J := by
    intro z hz h0
    simp only [mcPts, Set.mem_ofPred_eq] at hz ⊢
    refine ⟨hz.1, fun f hf => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp (hJs hf)
    rw [map_mul, map_mul, h0, mul_zero]
  obtain ⟨r, m, W, hsnc⟩ := R.snc s a hsP hsa hzero
  have hsnc' : ReciprocityTheory.AnForm.M.IsSNC R.A (potOf R A)
      (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) m W := hsnc
  have hLA : ReciprocityTheory.AnForm.M.IsPotential R.A (potOf R A) := isPotential_potOf R hA
  have hsec := isSection_lift R hs
  have hΦ : ∀ i, ReciprocityTheory.AnForm.M.IsPotential R.A (potOf R (L i)) := fun i => isPotential_potOf R (hL i)
  have hv : R.A.Smooth (fun x => Real.log (B.h (R.lift x x))) := smooth_diag R hBs hB0
  choose BW hBW using hInd R.A (potOf R A) _ m W hLA hsec hsnc'
  have hPLe := hPL R.A (potOf R A) _ m W BW hLA hsec hsnc' hBW _ hv (fun i => potOf R (L i)) hΦ
  have hPu := hPush K ι P J n R L A B s r m W BW hP hL hA hBs hB0 hs hsnc' hBW
  have e2 : ReciprocityTheory.AnForm.M.mInt R.A
      (fun j => potOf R ((Fin.cons B L : Fin (n + 1) → HermLine ι) j))
      (fun x => logNorm A s (R.lift x x)) =
      ReciprocityTheory.AnForm.M.mInt R.A
        (Fin.cons (ReciprocityTheory.AnForm.M.LocPot.ofFun fun x => Real.log (B.h (R.lift x x))) fun i => potOf R (L i))
        (ReciprocityTheory.AnForm.M.logNormSec (potOf R A) fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) :=
    mInt_congr R.A
      (fun j y hy => (congrArg (fun Φ => ReciprocityTheory.AnForm.M.locDens R.A Φ j y) (potOf_fin_cons_eq_fin_cons_potOf R B L)).trans
        (locDens_cons_congr R.A _ (fun j y hy => potOf_germ R hB0 j y hy) j y hy))
      (fun x => (logNormSec_lift R A s x).symm)
  have hgB : (fun z => Real.log (B.h z)) = logNorm B.inv 1 := funext fun z => (logNorm_inv_one B z).symm
  have e3 : ReciprocityTheory.AnForm.M.mInt R.A (Fin.cons (potOf R A) fun i => potOf R (L i))
      (fun x => Real.log (B.h (R.lift x x))) =
      ptsIntegral P (Fin.cons (fun z => Real.log (A.h z)) (pot L)) (fun z => Real.log (B.h z)) := by
    refine Eq.symm ((congrArg₂ (fun (φ : Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ) =>
      ptsIntegral P φ g) (fin_cons_log_h_pot_eq_pot_fin_cons A L) hgB).trans
      ((ptsIntegral_eq_mInt hE hB hG R hP (isSmoothHerm_fin_cons hA hL)
        (isSmoothHerm_inv hBs) (isSectionOn_inv_one hPr hB0)).trans ?_))
    exact mInt_congr R.A
      (fun j y _ => congrArg (fun Φ => ReciprocityTheory.AnForm.M.locDens R.A Φ j y) (potOf_fin_cons_eq_fin_cons_potOf R A L))
      (fun x => logNorm_inv_one B _)
  refine ((congrArg (fun (φ : Fin (n + 1) → ((Σ k, ι k) → ℂ) → ℝ) => ptsIntegral P φ (logNorm A s))
    (fin_cons_log_h_pot_eq_pot_fin_cons B L)).trans
    ((ptsIntegral_eq_mInt hE hB hG R hP (isSmoothHerm_fin_cons hBs hL) hA hs).trans
      (e2.trans hPLe))).trans ?_
  exact congrArg₂ (· - ·) hPu e3
end ReciprocityTheory.ChartRestriction.G.Geo
