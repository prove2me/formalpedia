-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffAt_graphDbarJet_eq_comp_twoJet
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T10:10:52.349784+00:00
-- url     : https://prove2.me/submissions/6eb50c67-a1ba-440a-b01e-f4322d9d1e52

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod



set_option autoImplicit false

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

noncomputable section

namespace UJF

abbrev L1 := ℂ [×1]→L[ℝ] ℂ
abbrev L2 := ℂ [×2]→L[ℝ] ℂ
abbrev AA := ℂ × ℂ →L[ℝ] V 1
abbrev BB := ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1

lemma infty_add_one_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  le_of_eq rfl

lemma clm_prod_contDiff {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ContDiff ℝ ∞ (fun AB : (E →L[ℝ] F) × (E →L[ℝ] G) => AB.1.prod AB.2) :=
  (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The fibre defect with `Φ(q)` and `DΦ(q)` replaced by free variables `y` and `A`. -/
def gpt (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (p : Λ) (u : V 1 × AA × L1) : ℂ :=
  let P1 := continuousMultilinearCurryFin1 ℝ ℂ ℂ u.2.2
  let y := u.2.1.inverse (Jt p u.1 (u.2.1 (1, P1 1)))
  y.2 - P1 y.1

/-- The linear map `dz ↦ (A(dz, P dz), B(dz, P dz), Q dz)`. -/
def lin (A : AA) (B : BB) (P : L1) (Q : L2) : ℂ →L[ℝ] V 1 × AA × L1 :=
  let T0 := (ContinuousLinearMap.id ℝ ℂ).prod (continuousMultilinearCurryFin1 ℝ ℂ ℂ P)
  (A.comp T0).prod ((B.comp T0).prod
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ Q))

def GG (Jt : Λ → V 1 → V 1 →L[ℝ] V 1) (x : Λ × V 1 × AA × BB × L1 × L2) : ℂ × L1 :=
  (gpt Jt x.1 (x.2.1, x.2.2.1, x.2.2.2.2.1),
    (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm
      ((fderiv ℝ (gpt Jt x.1) (x.2.1, x.2.2.1, x.2.2.2.2.1)).comp
        (lin x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)))

lemma isInvertible_of_bijective {A : AA} (hA : Function.Bijective A) : A.IsInvertible :=
  ⟨(LinearEquiv.ofBijective (A : ℂ × ℂ →ₗ[ℝ] V 1) hA).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

lemma gpt_contDiffAt (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0}))
    (pu : Λ × (V 1 × AA × L1)) (hy : pu.2.1 ≠ 0) (hA : Function.Bijective pu.2.2.1) :
    ContDiffAt ℝ ∞ (Function.uncurry (gpt Jt)) pu := by
  have hinv : ContDiffAt ℝ ∞ (fun pu : Λ × (V 1 × AA × L1) => pu.2.2.1.inverse) pu := by
    have h0 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse pu.2.2.1 :=
      (isInvertible_of_bijective hA).contDiffAt_map_inverse
    exact ContDiffAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun pu : Λ × (V 1 × AA × L1) => pu.2.2.1) pu h0 contDiffAt_snd.snd.fst
  have hJa : ContDiffAt ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (pu.1, pu.2.1) :=
    hJt.contDiffAt ((isOpen_univ.prod isOpen_ne).mem_nhds ⟨mem_univ _, hy⟩)
  have hJ : ContDiffAt ℝ ∞ (fun pu : Λ × (V 1 × AA × L1) => Jt pu.1 pu.2.1) pu :=
    ContDiffAt.comp (g := fun q : Λ × V 1 => Jt q.1 q.2)
      (f := fun pu : Λ × (V 1 × AA × L1) => (pu.1, pu.2.1)) pu hJa
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hP1 : ContDiffAt ℝ ∞ (fun pu : Λ × (V 1 × AA × L1) =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ pu.2.2.2) pu :=
    ContDiffAt.comp (g := continuousMultilinearCurryFin1 ℝ ℂ ℂ)
      (f := fun pu : Λ × (V 1 × AA × L1) => pu.2.2.2) pu
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).contDiff.contDiffAt contDiffAt_snd.snd.snd
  have hA' : ContDiffAt ℝ ∞ (fun pu : Λ × (V 1 × AA × L1) => pu.2.2.1) pu :=
    contDiffAt_snd.snd.fst
  have hv : ContDiffAt ℝ ∞ (fun pu : Λ × (V 1 × AA × L1) =>
      pu.2.2.1 (1, continuousMultilinearCurryFin1 ℝ ℂ ℂ pu.2.2.2 1)) pu :=
    hA'.clm_apply (contDiffAt_const.prodMk (hP1.clm_apply contDiffAt_const))
  have hy' := hinv.clm_apply (hJ.clm_apply hv)
  exact hy'.snd.sub (hP1.clm_apply hy'.fst)

lemma GG_contDiffAt (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0}))
    (x : Λ × V 1 × AA × BB × L1 × L2) (hy : x.2.1 ≠ 0) (hA : Function.Bijective x.2.2.1) :
    ContDiffAt ℝ ∞ (GG Jt) x := by
  have hu : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      (x.2.1, x.2.2.1, x.2.2.2.2.1)) x :=
    contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk contDiffAt_snd.snd.snd.snd.fst)
  have hg2 : ContDiffAt ℝ ∞ (Function.uncurry fun (x' : Λ × V 1 × AA × BB × L1 × L2)
      (u : V 1 × AA × L1) => gpt Jt x'.1 u) (x, (x.2.1, x.2.2.1, x.2.2.2.2.1)) := by
    have := gpt_contDiffAt Jt hJt (x.1, (x.2.1, x.2.2.1, x.2.2.2.2.1)) hy hA
    exact ContDiffAt.comp (g := Function.uncurry (gpt Jt))
      (f := fun xu : (Λ × V 1 × AA × BB × L1 × L2) × (V 1 × AA × L1) => (xu.1.1, xu.2)) _ this
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hG : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      gpt Jt x.1 (x.2.1, x.2.2.1, x.2.2.2.2.1)) x :=
    ContDiffAt.comp (g := Function.uncurry fun (x' : Λ × V 1 × AA × BB × L1 × L2)
      (u : V 1 × AA × L1) => gpt Jt x'.1 u)
      (f := fun x : Λ × V 1 × AA × BB × L1 × L2 => (x, (x.2.1, x.2.2.1, x.2.2.2.2.1))) x hg2
      (contDiffAt_id.prodMk hu)
  have hDG : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      fderiv ℝ (gpt Jt x.1) (x.2.1, x.2.2.1, x.2.2.2.2.1)) x :=
    hg2.fderiv (f := fun (x' : Λ × V 1 × AA × BB × L1 × L2) (u : V 1 × AA × L1) =>
      gpt Jt x'.1 u) hu infty_add_one_le
  have hP1 : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      continuousMultilinearCurryFin1 ℝ ℂ ℂ x.2.2.2.2.1) x :=
    ContDiffAt.comp (g := continuousMultilinearCurryFin1 ℝ ℂ ℂ)
      (f := fun x : Λ × V 1 × AA × BB × L1 × L2 => x.2.2.2.2.1) x
      (continuousMultilinearCurryFin1 ℝ ℂ ℂ).contDiff.contDiffAt contDiffAt_snd.snd.snd.snd.fst
  have hQ1 : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ x.2.2.2.2.2) x := by
    have h0 : ContDiff ℝ ∞ ⇑(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ) :=
      LinearIsometryEquiv.contDiff _
    have h1 : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 => x.2.2.2.2.2) x :=
      contDiffAt_snd.snd.snd.snd.snd
    exact h0.contDiffAt.comp x h1
  have hT0 : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      (ContinuousLinearMap.id ℝ ℂ).prod (continuousMultilinearCurryFin1 ℝ ℂ ℂ x.2.2.2.2.1)) x :=
    (clm_prod_contDiff (E := ℂ) (F := ℂ) (G := ℂ)).contDiffAt.comp x
      (contDiffAt_const.prodMk hP1)
  have hA' : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 => x.2.2.1) x :=
    contDiffAt_snd.snd.fst
  have hB' : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 => x.2.2.2.1) x :=
    contDiffAt_snd.snd.snd.fst
  have hlin : ContDiffAt ℝ ∞ (fun x : Λ × V 1 × AA × BB × L1 × L2 =>
      lin x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) x := by
    have h1 := hA'.clm_comp hT0
    have h2 := hB'.clm_comp hT0
    have h3 := (clm_prod_contDiff (E := ℂ) (F := AA) (G := L1)).contDiffAt.comp x
      (h2.prodMk hQ1)
    exact (clm_prod_contDiff (E := ℂ) (F := V 1) (G := AA × L1)).contDiffAt.comp x
      (h1.prodMk h3)
  have h4 := (continuousMultilinearCurryFin1 ℝ ℂ ℂ).symm.contDiff.contDiffAt.comp x
    (hDG.clm_comp hlin)
  exact hG.prodMk h4

lemma cylWeight_empty : cylWeight (∅ : Finset ℂ) = fun _ => (1 : ℝ) := by
  funext z; simp [cylWeight]

theorem main (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0})) :
    ∃ G : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
        (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) → ℂ × (ℂ [×1]→L[ℝ] ℂ),
      (∀ x : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
          (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ),
        x.2.1 ≠ 0 → Function.Bijective x.2.2.1 → ContDiffAt ℝ ∞ G x) ∧
      ∀ (Φ : ℂ × ℂ → V 1) (p : Λ) (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q : ℂ [×2]→L[ℝ] ℂ),
        ContDiffAt ℝ 2 Φ (z, b) → Φ (z, b) ≠ 0 → Function.Bijective (fderiv ℝ Φ (z, b)) →
        graphDbarJet Φ (Jt p) ∅ z b P Q =
          G (p, Φ (z, b), fderiv ℝ Φ (z, b), fderiv ℝ (fderiv ℝ Φ) (z, b), P, Q) := by
  refine ⟨GG Jt, fun x hy hA => GG_contDiffAt Jt hJt x hy hA, ?_⟩
  intro Φ p z b P Q hΦ hy hA
  -- the fibre defect factors through the 1-jet of `Φ`
  set π : ℂ × ℂ × L1 →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ (ℂ × L1)).prod
      ((ContinuousLinearMap.fst ℝ ℂ L1).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × L1))) with hπ
  set h : ℂ × ℂ × L1 → V 1 × AA × L1 := fun q =>
    (Φ (q.1, q.2.1), fderiv ℝ Φ (q.1, q.2.1), q.2.2) with hh
  have hfac : graphDbarPoint Φ (Jt p) = gpt Jt p ∘ h := by
    funext q; rfl
  set q0 : ℂ × ℂ × L1 := (z, b, P) with hq0
  have hπq : π q0 = (z, b) := rfl
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (z, b)) (z, b) :=
    (hΦ.differentiableAt (by norm_num)).hasFDerivAt
  have hDd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (z, b)) (z, b) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ Φ) (z, b) := hΦ.fderiv_right (by norm_num)
    exact (h1.differentiableAt (by norm_num)).hasFDerivAt
  have hh' : HasFDerivAt h (((fderiv ℝ Φ (z, b)).comp π).prod
      (((fderiv ℝ (fderiv ℝ Φ) (z, b)).comp π).prod
        ((ContinuousLinearMap.snd ℝ ℂ L1).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × L1))))) q0 := by
    have e1 : HasFDerivAt (fun q : ℂ × ℂ × L1 => Φ (π q)) ((fderiv ℝ Φ (z, b)).comp π) q0 :=
      hΦd.comp q0 π.hasFDerivAt
    have e2 : HasFDerivAt (fun q : ℂ × ℂ × L1 => fderiv ℝ Φ (π q))
        ((fderiv ℝ (fderiv ℝ Φ) (z, b)).comp π) q0 :=
      hDd.comp q0 π.hasFDerivAt
    have e3 : HasFDerivAt (fun q : ℂ × ℂ × L1 => q.2.2)
        ((ContinuousLinearMap.snd ℝ ℂ L1).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × L1))) q0 :=
      ((ContinuousLinearMap.snd ℝ ℂ L1).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × L1))).hasFDerivAt
    exact e1.prodMk (e2.prodMk e3)
  have hhq : h q0 = (Φ (z, b), fderiv ℝ Φ (z, b), P) := rfl
  have hgd : HasFDerivAt (gpt Jt p) (fderiv ℝ (gpt Jt p) (h q0)) (h q0) := by
    have hc := gpt_contDiffAt Jt hJt (p, h q0) hy hA
    have hc' : ContDiffAt ℝ ∞ (gpt Jt p) (h q0) :=
      hc.comp (h q0) (contDiffAt_const.prodMk contDiffAt_id)
    exact (hc'.differentiableAt (by simp)).hasFDerivAt
  have hD : fderiv ℝ (graphDbarPoint Φ (Jt p)) q0 =
      (fderiv ℝ (gpt Jt p) (h q0)).comp (((fderiv ℝ Φ (z, b)).comp π).prod
        (((fderiv ℝ (fderiv ℝ Φ) (z, b)).comp π).prod
          ((ContinuousLinearMap.snd ℝ ℂ L1).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × L1))))) := by
    rw [hfac]; exact (hgd.comp q0 hh').fderiv
  simp only [graphDbarJet, GG, cylWeight_empty, fderiv_const, fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.zero_smulRight, zero_add, one_smul]
  rw [← hq0, hD, hhq]
  refine Prod.ext rfl ?_
  simp only
  congr 2

end UJF

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Set
open scoped ContDiff

theorem solution {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (Jt : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hJt : ContDiffOn ℝ ∞ (fun q : Λ × V 1 => Jt q.1 q.2) (univ ×ˢ {y | y ≠ 0})) :
    ∃ G : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
        (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ) → ℂ × (ℂ [×1]→L[ℝ] ℂ),
      (∀ x : Λ × V 1 × (ℂ × ℂ →L[ℝ] V 1) × (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] V 1) ×
          (ℂ [×1]→L[ℝ] ℂ) × (ℂ [×2]→L[ℝ] ℂ),
        x.2.1 ≠ 0 → Function.Bijective x.2.2.1 → ContDiffAt ℝ ∞ G x) ∧
      ∀ (Φ : ℂ × ℂ → V 1) (p : Λ) (z b : ℂ) (P : ℂ [×1]→L[ℝ] ℂ) (Q : ℂ [×2]→L[ℝ] ℂ),
        ContDiffAt ℝ 2 Φ (z, b) → Φ (z, b) ≠ 0 → Function.Bijective (fderiv ℝ Φ (z, b)) →
        graphDbarJet Φ (Jt p) ∅ z b P Q =
          G (p, Φ (z, b), fderiv ℝ Φ (z, b), fderiv ℝ (fderiv ℝ Φ) (z, b), P, Q) :=
  UJF.main Jt hJt
