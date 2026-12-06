-- Prove2me | solution 1 for ProdMixedTomo.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:20.711015+00:00
-- url     : https://prove2.me/submissions/f84beb30-ef59-4896-a5d0-89ca93c638f0

import Mathlib
import Definitions.hex_04.hex_a8.Def_ProdMixedTomo_States
import Definitions.hex_9a.hex_a6.Def_ProdMixedTomo_TraceDistance

open scoped ComplexOrder
namespace ProdMixedTomo

open scoped Matrix ComplexOrder

/-- Arulandu, Diakonikolas, Kane, Li, *Agnostic Product Mixed State Tomography via Robust Statistics*, arXiv:2510.08472 (manuscript of Nov. 3, 2026, sha256 6c87a7ba…), Lemma 3.4, p.16 (PDF p.18). Measuring two density matrices `ρ, σ` with the same POVM `{Mᵢ}`
gives outcome distributions `p(i) = Re tr(ρ Mᵢ)`, `q(i) = Re tr(σ Mᵢ)` with
`d_tv(p, q) = ½ Σᵢ |p(i) − q(i)| ≤ d_tr(ρ, σ)`.

**Formalization Note.** Generalization: the Hilbert-space index is any finite type `κ` (the
paper's `ℂ^{2ⁿ×2ⁿ}` is `κ = Fin n → Bool`) and the POVM has any family of outcomes `ι` with
`Σᵢ Mᵢ = I` as an unconditional sum (finite POVMs are the case `ι` finite). -/
theorem _root_.solution {κ ι : Type*} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ)
    (M : ι → Matrix κ κ ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hM : ∀ i, (M i).PosSemidef) (hsum : HasSum M 1) :
    (∑' i, |(ρ * M i).trace.re - (σ * M i).trace.re|) / 2 ≤ dtr ρ σ := by
  classical
  let A := ρ-σ
  have H : A.IsHermitian := hρ.1.isHermitian.sub hσ.1.isHermitian
  let u := H.eigenvectorUnitary
  let U : Matrix κ κ ℂ := u
  let D := Matrix.diagonal fun j => (H.eigenvalues j : ℂ)
  let B (i : ι) := Uᴴ * M i * U
  let w (i : ι) (j : κ) := (B i j j).re
  have pos (i j) : 0 ≤ w i j := (Complex.nonneg_iff.mp ((hM i).conjTranspose_mul_mul_same U).diag_nonneg).1
  have bu : HasSum B 1 := by
    have e := (hsum.mul_left Uᴴ).mul_right U
    simpa [B,U,←Matrix.star_eq_conjTranspose] using e
  have total (j) : HasSum (fun i => w i j) 1 := by
    have e := RCLike.hasSum_re ℂ (bu.matrix_diag.map (Pi.evalAddMonoidHom (fun _ : κ => ℂ) j) (continuous_apply j))
    simpa [w] using e
  have val (i) : (ρ*M i).trace.re-(σ*M i).trace.re = ∑ j, H.eigenvalues j * w i j := by
    have h : A = U*D*Uᴴ := H.spectral_theorem
    rw [←Complex.sub_re,←Matrix.trace_sub,←sub_mul,←show A = ρ-σ from rfl,congrArg (fun X : Matrix κ κ ℂ => (X*M i).trace.re) h]
    have cyc : (U * D * Uᴴ * M i).trace = (D*B i).trace := by
      dsimp [B]; rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm U]; simp [Matrix.mul_assoc]
    rw [cyc]; simp [D,Matrix.trace,Matrix.diag,Complex.re_sum,w]
  let f (i : ι) := |(ρ*M i).trace.re-(σ*M i).trace.re|
  let g (i : ι) := ∑ j, |H.eigenvalues j| * w i j
  have bd (i) : f i ≤ g i := by
    dsimp only [f,g]; rw [val]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (pos i j)])
  have hg : HasSum g (∑ j, |H.eigenvalues j|) := by
    simpa [g] using hasSum_sum (s := Finset.univ) (fun j _ => (total j).mul_left |H.eigenvalues j|)
  have hf : Summable f := Summable.of_nonneg_of_le (fun i => abs_nonneg _) bd hg.summable
  have h := hf.tsum_le_tsum bd hg.summable
  rw [hg.tsum_eq] at h
  exact div_le_div_of_nonneg_right (by simpa [dtr,traceNormH,H,A] using h : ∑' i, f i ≤ traceNormH A) (by norm_num)

end ProdMixedTomo
