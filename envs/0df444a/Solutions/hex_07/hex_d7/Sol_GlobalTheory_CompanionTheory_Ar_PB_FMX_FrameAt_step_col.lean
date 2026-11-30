-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.step_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:32:45.275389+00:00
-- url     : https://prove2.me/submissions/c9fdbe2a-8be0-4251-9768-18fbf0f8e935

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
import Theorems.hex_f5.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_sum_minor_single
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_posOf_injective
import Theorems.hex_21.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_step_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
theorem _root_.solution (R : Subring Ω) (F : FrameD n J₀ Ω p q) (hF : FrameIds A x₀ m F) (hR : BaseGood A x₀ R F)
    (r : Ψ × Fin (p + q)) (s : Ψ ⊕ Ψ) (i₀ : Fin (rk Ψ p q s)) (hi : (i₀ : ℕ) = 0) (hst : stepOf Ψ p q r = ⟨s, i₀⟩)
    (hpr : IsProperStep (p + q) p r.2) :
    ColFac R (detFac p r.2 (F.T r.1) • (A s * (F.T r.1).submatrix (posOf p q s) (posOf p q s)))
      (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') := by
  classical
  have hblk : blkF Ψ p q K₀ r = some (.inr ⟨s, i₀⟩) := by
    unfold blkF
    rw [if_pos hpr, hst]
  obtain ⟨hcols, hmem, hsame⟩ := step_facts r s i₀ hi hst
  have hrows : ∀ b, IsStepRows (p + q) p r.2 {posOf p q s b} := fun b =>
    ⟨by rw [hcols]; simp, Finset.singleton_subset_iff.2 (hmem b)⟩
  let ci : Fin (n s) → idx (p := p) (q := q) J₀ n (.inr ⟨s, i₀⟩) := fun j _ => j
  let U : Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω :=
    Matrix.of fun j b => F.u ⟨.inr ⟨s, i₀⟩, ci j⟩ {posOf p q s b}
  let U' : Matrix (Fin (rk Ψ p q s)) (Fin (n s)) Ω :=
    Matrix.of fun b j => F.u' {posOf p q s b} ⟨.inr ⟨s, i₀⟩, ci j⟩
  refine ⟨U, U', fun i j => (hR.2.1 _ _).1, fun i j => (hR.2.1 _ _).2, ?_, ?_⟩
  · ext b b'
    have hsum := hF.2.2.1 r _ hblk {posOf p q s b} {posOf p q s b'} (hrows b) (hrows b')
    let ev : idx (p := p) (q := q) J₀ n (.inr ⟨s, i₀⟩) → Fin (n s) := fun i =>
      (show Fin ((i₀ : ℕ) + 1) → Fin (n s) from i) ⟨0, by omega⟩
    let e : Fin (n s) ≃ idx (p := p) (q := q) J₀ n (.inr ⟨s, i₀⟩) :=
      { toFun := ci
        invFun := ev
        left_inv := fun _ => rfl
        right_inv := fun i => funext fun a => congrArg (show Fin ((i₀ : ℕ) + 1) → Fin (n s) from i)
          (Fin.ext (by
            have h' : (a : ℕ) < (i₀ : ℕ) + 1 := a.2
            show 0 = (a : ℕ)
            omega)) }
    have h1 : ∑ j, U' b j * U j b' = ∑ i : idx (p := p) (q := q) J₀ n (.inr ⟨s, i₀⟩),
        F.u' {posOf p q s b} ⟨.inr ⟨s, i₀⟩, i⟩ * F.u ⟨.inr ⟨s, i₀⟩, i⟩ {posOf p q s b'} :=
      Fintype.sum_equiv e _ _ fun j => rfl
    rw [Matrix.mul_apply, h1, hsum, Matrix.one_apply]
    simp only [Finset.singleton_inj, (posOf_injective s).eq_iff]
  · ext j b
    let h : Matrix (Fin (p + q)) (Fin (p + q)) Ω := Matrix.single (posOf p q s b) (posOf p q s i₀) 1
    have hh : ∀ a, h a (posOf p q s i₀) = if a = posOf p q s b then 1 else 0 := fun a => by
      simp [h, Matrix.single_apply, eq_comm]
    have hblock : IsBlockDiag p h := fun a c hac => by
      simp only [h, Matrix.single_apply]
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hac (hsame _ _)
    have hid := hF.2.1 r _ hblk (ci j) h hblock
    rw [hcols, sum_minor_single, sum_minor_single] at hid
    have hcoef : ∀ a, coefF A ⟨.inr ⟨s, i₀⟩, ci j⟩ {a} = aExt A s j a := fun a => by
      show (if e : ({a} : Finset (Fin (p + q))).card = (i₀ : ℕ) + 1 then
        ((aExt A s).submatrix (ci j) (({a} : Finset (Fin (p + q))).orderEmbOfFin e)).det else 0) = _
      rw [dif_pos (by simp [hi]), Matrix.det_eq_elem_of_card_eq_one (by simp [hi]) ⟨0, by omega⟩]
      show aExt A s j _ = _
      congr 1
      exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
    have hTh : ∀ a, (F.T r.1 * h) a (posOf p q s i₀) = F.T r.1 a (posOf p q s b) := fun a => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (posOf p q s b) (fun c _ hc => by rw [hh, if_neg hc, mul_zero])
        (by simp), hh, if_pos rfl, mul_one]
    have hL : ∑ a, coefF A ⟨.inr ⟨s, i₀⟩, ci j⟩ {a} * (F.T r.1 * h) a (posOf p q s i₀) =
        (A s * (F.T r.1).submatrix (posOf p q s) (posOf p q s)) j b := by
      simp only [hcoef, hTh, aExt, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    have hRr : ∑ a, F.u ⟨.inr ⟨s, i₀⟩, ci j⟩ {a} * h a (posOf p q s i₀) = U j b := by
      simp only [hh, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [U]
    rw [hL, hRr] at hid
    simpa [Matrix.smul_apply] using hid
end GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
