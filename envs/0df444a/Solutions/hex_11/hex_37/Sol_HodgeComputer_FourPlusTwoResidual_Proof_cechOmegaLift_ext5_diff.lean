-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:59:21.770481+00:00
-- url     : https://prove2.me/submissions/ccec137a-8428-4054-ba53-6467020bd1fc

import Definitions.hex_5f.hex_07.Def_HodgeComputerFPT_CechOmegaLift_Ext5
import Theorems.hex_2d.hex_ec.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_ext5_scale

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section Ext5DiffProof

private lemma eps5_plucker6 {A : Type*} [CommRing A] (v : Fin 5 → A) (m i j p q r : Fin 5) :
    v j * (eps5 ![m, i, p, q, r] : A) - v i * (eps5 ![m, j, p, q, r] : A) +
      v m * (eps5 ![i, j, p, q, r] : A) =
    v p * (eps5 ![m, i, j, q, r] : A) - v q * (eps5 ![m, i, j, p, r] : A) +
      v r * (eps5 ![m, i, j, p, q] : A) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, _}.eps5_plucker6 v m i j p q r

private lemma sum_wt5_of_eps5_ne_zero {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0) :
    ∑ s : Fin 5, wt5 (y s) = 6 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.sum_wt5_of_eps5_ne_zero hy

private lemma eps5_shift_2 (a b c d e : Fin 5) : eps5 ![c, a, b, d, e] = eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_shift_2 a b c d e

private lemma eps5_shift_3 (a b c d e : Fin 5) : eps5 ![d, a, b, c, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_shift_3 a b c d e

private lemma eps5_shift_4 (a b c d e : Fin 5) : eps5 ![e, a, b, c, d] = eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_shift_4 a b c d e

private lemma eps5_swap_01 (a b c d e : Fin 5) : eps5 ![b, a, c, d, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_01 a b c d e

private lemma eps5_swap_12 (a b c d e : Fin 5) : eps5 ![a, c, b, d, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_12 a b c d e

private lemma eps5_swap_23 (a b c d e : Fin 5) : eps5 ![a, b, d, c, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_23 a b c d e

private lemma eps5_swap_34 (a b c d e : Fin 5) : eps5 ![a, b, c, e, d] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_34 a b c d e

private lemma eps5_swap_02 (a b c d e : Fin 5) : eps5 ![c, b, a, d, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_02 a b c d e

private lemma eps5_swap_03 (a b c d e : Fin 5) : eps5 ![d, b, c, a, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_03 a b c d e

private lemma eps5_swap_04 (a b c d e : Fin 5) : eps5 ![e, b, c, d, a] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_04 a b c d e

section ExtFormsDiffProof

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private lemma sumPairs_congr {c₁ c₂ : Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ a b, a < b → c₁ a b = c₂ a b) : sumPairs c₁ ω = sumPairs c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_congr ω h

private lemma sumTriples_congr {c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ p q r, p < q → q < r → c₁ p q r = c₂ p q r) : sumTriples c₁ ω = sumTriples c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_congr ω h

private lemma sumPairs_add (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b + c₂ a b) ω = sumPairs c₁ ω + sumPairs c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_add c₁ c₂ ω

private lemma sumPairs_sub (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b - c₂ a b) ω = sumPairs c₁ ω - sumPairs c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_sub c₁ c₂ ω

private lemma sumPairs_smul (r : A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => r * c a b) ω = r • sumPairs c ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_smul r c ω

private lemma sumTriples_add (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r + c₂ p q r) ω = sumTriples c₁ ω + sumTriples c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_add c₁ c₂ ω

private lemma sumTriples_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r - c₂ p q r) ω = sumTriples c₁ ω - sumTriples c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_sub c₁ c₂ ω

private lemma sumTriples_smul (s : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => s * c p q r) ω = s • sumTriples c ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_smul s c ω

private lemma wedge1_mul_sumSingles (u c : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ b : Fin 5, c b • ExteriorAlgebra.ι A (ω b)) =
    (sumPairs (fun a b => u a * c b - u b * c a) ω).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.wedge1_mul_sumSingles u c ω

private lemma wedge1_mul_sumPairs (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * (sumPairs c ω).1 =
    (sumTriples (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.wedge1_mul_sumPairs u c ω

private lemma ιA_sq (x : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A x = 0 :=
  ExteriorAlgebra.ι_sq_zero x

private lemma ιA_anticomm (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := A) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ιA_mul_mem2 (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  have hx : ExteriorAlgebra.ι A x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  have hy : ExteriorAlgebra.ι A y ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem hx hy

private lemma ιA_mul3_mem3 (x y z : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A z ∈
      ⋀[A]^3 (KaehlerDifferential K A) := by
  have hz : ExteriorAlgebra.ι A z ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem (ιA_mul_mem2 x y) hz

theorem PhiForm_glue_identity (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    (G j • PhiForm z ω i - G i • PhiForm z ω j).1 =
    (-(∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol3Form ω i j).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * (ThetaForm z ω i j).1 := by
  unfold PhiForm ThetaForm vol3Form
  rw [wedge1_mul_sumPairs]
  have hL : (G j • sumTriples (fun p q r => ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) ω -
      G i • sumTriples (fun p q r => ∑ m, (wt5 m : A) * z m * (eps5 ![m, j, p, q, r] : A)) ω).1 =
      (sumTriples (fun p q r =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (G j * (eps5 ![m, i, p, q, r] : A) - G i * (eps5 ![m, j, p, q, r] : A))) ω).1 := by
    rw [← sumTriples_smul, ← sumTriples_smul, ← sumTriples_sub]
    refine congrArg Subtype.val (sumTriples_congr ω fun p q r _ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hR : (-(∑ m : Fin 5, (wt5 m : A) * z m * G m) • sumTriples (fun p q r => (eps5 ![i, j, p, q, r] : A)) ω).1 +
      (sumTriples (fun p q r =>
        G p * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, q, r] : A)) -
        G q * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, r] : A)) +
        G r * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, q] : A))) ω).1 =
      (sumTriples (fun p q r =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (-(G m * (eps5 ![i, j, p, q, r] : A)) +
            G p * (eps5 ![m, i, j, q, r] : A) - G q * (eps5 ![m, i, j, p, r] : A) +
            G r * (eps5 ![m, i, j, p, q] : A))) ω).1 := by
    rw [← sumTriples_smul, ← Submodule.coe_add, ← sumTriples_add]
    refine congrArg Subtype.val (sumTriples_congr ω fun p q r _ _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      neg_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hR]
  exact congrArg Subtype.val (sumTriples_congr (ω := ω) fun p q r _ _ =>
    Finset.sum_congr rfl fun m _ => by
      have hp := eps5_plucker6 G m i j p q r
      linear_combination (wt5 m : A) * z m * hp)

/-- Corollary of (L2): on `u³ + H = 0` (where `∑ w_s z_s G_s = 0` and `∑ G_s ω_s = 0`),
`G_j • Φ_i = G_i • Φ_j`. -/
theorem PhiForm_glue {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (heuler : ∑ m : Fin 5, (wt5 m : A) * z m * G m = 0)
    (hdG : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G j • PhiForm z ω i = G i • PhiForm z ω j := by
  apply sub_eq_zero.mp; apply Subtype.ext
  rw [PhiForm_glue_identity, heuler, neg_zero, zero_smul, Submodule.coe_zero, zero_add]
  have hdG' : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = 0 := by
    have := congrArg (ExteriorAlgebra.ι A) hdG
    simpa only [map_sum, map_smul, map_zero] using this
  rw [hdG', zero_mul]

/-- **(L3) Čech 1-Cocycle Identity:**
`G_i • Θ_{jr} - G_j • Θ_{ir} + G_r • Θ_{ij} = (∑ w_s z_s G_s) • vol2_{ijr} + (∑ G_s ω_s) ∧ Ψ_{ijr}`. -/
theorem ThetaForm_cocycle_identity (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (i j r : Fin 5) :
    (G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j).1 =
    ((∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol2Form ω i j r).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * PsiForm z ω i j r := by
  unfold PsiForm ThetaForm vol2Form
  rw [wedge1_mul_sumSingles]
  have hL : (G i • sumPairs (fun a b => ∑ m, (wt5 m : A) * z m * (eps5 ![m, j, r, a, b] : A)) ω -
      G j • sumPairs (fun a b => ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, r, a, b] : A)) ω +
      G r • sumPairs (fun a b => ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) ω).1 =
      (sumPairs (fun a b =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (G i * (eps5 ![m, j, r, a, b] : A) - G j * (eps5 ![m, i, r, a, b] : A) +
            G r * (eps5 ![m, i, j, a, b] : A))) ω).1 := by
    rw [← sumPairs_smul, ← sumPairs_smul, ← sumPairs_smul, ← sumPairs_sub, ← sumPairs_add]
    refine congrArg Subtype.val (sumPairs_congr ω fun a b _ => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hR : ((∑ m : Fin 5, (wt5 m : A) * z m * G m) • sumPairs (fun a b => (eps5 ![i, j, r, a, b] : A)) ω).1 +
      (sumPairs (fun a b =>
        G a * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, r, b] : A)) -
        G b * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, r, a] : A))) ω).1 =
      (sumPairs (fun a b =>
        ∑ m : Fin 5, (wt5 m : A) * z m *
          (G m * (eps5 ![i, j, r, a, b] : A) +
            G a * (eps5 ![m, i, j, r, b] : A) - G b * (eps5 ![m, i, j, r, a] : A))) ω).1 := by
    rw [← sumPairs_smul, ← Submodule.coe_add, ← sumPairs_add]
    refine congrArg Subtype.val (sumPairs_congr ω fun a b _ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hR]
  refine congrArg Subtype.val (sumPairs_congr ω fun a b _ => ?_)
  refine Finset.sum_congr rfl fun m _ => ?_
  -- Apply `eps5_plucker6 G m i j r a b` and note signs!
  have hp := eps5_plucker6 G m i j r a b
  -- `eps5 ![m, i, r, a, b]`, `eps5 ![m, j, r, a, b]`, `eps5 ![i, j, r, a, b]` match `![m, i, j, r, a, b]`!
  -- Wait: `eps5_plucker6 G m i j r a b` is:
  --   G j * eps5 ![m,i,r,a,b] - G i * eps5 ![m,j,r,a,b] + G m * eps5 ![i,j,r,a,b]
  --   = G r * eps5 ![m,i,j,a,b] - G a * eps5 ![m,i,j,r,b] + G b * eps5 ![m,i,j,r,a]!
  linear_combination -(wt5 m : A) * z m * hp

/-- Corollary of (L3): on `u³ + H = 0`, `G_i • Θ_{jr} - G_j • Θ_{ir} + G_r • Θ_{ij} = 0`. -/
theorem ThetaForm_cocycle {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (heuler : ∑ m : Fin 5, (wt5 m : A) * z m * G m = 0)
    (hdG : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j = 0 := by
  apply Subtype.ext
  rw [ThetaForm_cocycle_identity, heuler, zero_smul, Submodule.coe_zero, zero_add]
  have hdG' : ∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s) = 0 := by
    have := congrArg (ExteriorAlgebra.ι A) hdG
    simpa only [map_sum, map_smul, map_zero] using this
  rw [hdG', zero_mul]

/-- **(L4) Exterior Derivative of `f • Θ_{ij}`:**
If `df = ∑ s, fs s • dz_s` and `((6 - w_i - w_j) : A) * f + ∑ s, w_s z_s fs_s = 0`
(weighted homogeneity of degree `w_i + w_j - 6`), then
`d(f • Θ_{ij}(z, dz)) = fs j • Φ_i(z, dz) - fs i • Φ_j(z, dz)`. -/
theorem deRhamDiff_smul_ThetaForm (z : Fin 5 → A) (i j : Fin 5) (f : A) (fs : Fin 5 → A)
    (hdf : KaehlerDifferential.D K A f = ∑ s : Fin 5, fs s • KaehlerDifferential.D K A (z s))
    (heuler : ((6 - wt5 i - wt5 j : ℕ) : A) * f + ∑ s : Fin 5, (wt5 s : A) * z s * fs s = 0) :
    deRhamDiff K A 2 (f • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
    fs j • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i -
      fs i • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j := by
  let Dz : Fin 5 → KaehlerDifferential K A := fun s => KaehlerDifferential.D K A (z s)
  let η : Fin 5 → DeRhamAlg K A := fun s => ExteriorAlgebra.ι A (Dz s)
  -- Helper: `d(a • (η x * η y)) = ι(D a) * (η x * η y)`!
  have hd_term : ∀ (a : A) (x y : Fin 5),
      deRhamTotalDiff K A (a • (η x * η y)) = ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) * (η x * η y) := by
    intro a x y
    rw [Algebra.smul_def, deRhamTotalDiff_mul, deRhamTotalDiff_algebraMap, AlgHom.commutes]
    have hxy0 : deRhamTotalDiff K A (η x * η y) = 0 := by
      rw [deRhamTotalDiff_mul, deRhamTotalDiff_ι_D, deRhamTotalDiff_ι_D]
      simp
    rw [hxy0, mul_zero, add_zero]
  -- Compute `d(f • ThetaForm)` via `hd_term`:
  have hdiff : (deRhamDiff K A 2 (f • ThetaForm z Dz i j)).1 =
      (∑ s : Fin 5, fs s • η s) * (ThetaForm z Dz i j).1 +
      f • (∑ a : Fin 5, ∑ b : Fin 5,
        if a < b then
          (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b)
        else 0) := by
    have hsum1 : (∑ s : Fin 5, fs s • η s) * (ThetaForm z Dz i j).1 =
        ∑ a : Fin 5, ∑ b : Fin 5,
          if a < b then
            (∑ s : Fin 5, fs s • η s) *
              ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b))
          else 0 := by
      rw [ThetaForm, sumPairs_val]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rfl
      · simp
    change deRhamTotalDiff K A (f • (ThetaForm z Dz i j).1) = _
    rw [hsum1, ThetaForm, sumPairs_val, Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [smul_smul]
      change deRhamTotalDiff K A ((f * ∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b)) = _
      rw [hd_term]
      have hD : KaehlerDifferential.D K A (f * ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) =
          (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (∑ s : Fin 5, fs s • Dz s) +
          f • (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • Dz m) := by
        rw [Derivation.leibniz, add_comm, hdf, map_sum]
        congr 2
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc, mul_comm (z m), ← mul_assoc, Derivation.leibniz]
        have hc0 : KaehlerDifferential.D K A ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) = 0 := by
          have : (wt5 m : A) * (eps5 ![m, i, j, a, b] : A) =
              algebraMap K A ((wt5 m : K) * (eps5 ![m, i, j, a, b] : K)) := by simp
          rw [this, Derivation.map_algebraMap]
        rw [hc0, smul_zero, add_zero]
      rw [hD, map_add, map_smul, map_smul, map_sum, map_sum, add_mul,
        Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      · congr 1; congr 1; refine Finset.sum_congr rfl fun s _ => map_smul _ _ _
      · congr 1; congr 1; refine Finset.sum_congr rfl fun m _ => map_smul _ _ _
    · simp
  -- Evaluate the 2nd term of `hdiff` as `((6 - wt5 i - wt5 j) * f) • vol3Form Dz i j`:
  have hdTheta : (∑ a : Fin 5, ∑ b : Fin 5,
        if a < b then
          (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b)
        else 0) =
      (((6 - wt5 i - wt5 j : ℕ) : A) • vol3Form Dz i j).1 := by
    have hsplit : ∀ m a b : Fin 5,
        (((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) *
          (if a < b then η a * η b else 0) =
        (if m < a ∧ a < b then ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • (η m * η a * η b) else 0) +
        (if a < m ∧ m < b then (-((wt5 m : A) * (eps5 ![m, i, j, a, b] : A))) • (η a * η m * η b) else 0) +
        (if a < b ∧ b < m then ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • (η a * η b * η m) else 0) := by
      intro m a b
      by_cases hab : a < b
      · have hL : (if a < b then η a * η b else 0) = η a * η b := by split_ifs; rfl
        rw [hL, Algebra.smul_mul_assoc, ← mul_assoc]
        rcases lt_trichotomy m a with hma | rfl | ham
        · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
          rw [add_zero, add_zero]
        · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
          rw [add_zero, add_zero]
          change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz m)) * η b) = 0
          rw [ιA_sq, zero_mul, smul_zero]
        · rcases lt_trichotomy m b with hmb | rfl | hbm
          · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
            rw [zero_add, add_zero]
            change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz a)) * η b) = _
            rw [ιA_anticomm (Dz m) (Dz a), neg_mul, smul_neg, neg_smul]
          · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
            rw [add_zero, add_zero]
            change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz a)) * ExteriorAlgebra.ι A (Dz m)) = 0
            rw [ιA_anticomm (Dz m) (Dz a), neg_mul, mul_assoc, ιA_sq, mul_zero, neg_zero, smul_zero]
          · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
            rw [zero_add, zero_add]
            change _ • ((ExteriorAlgebra.ι A (Dz m) * ExteriorAlgebra.ι A (Dz a)) * ExteriorAlgebra.ι A (Dz b)) = _
            rw [ιA_anticomm (Dz m) (Dz a), neg_mul, mul_assoc, ιA_anticomm (Dz m) (Dz b),
              mul_neg, neg_neg, ← mul_assoc]
      · split_ifs with h0 h1 h2 <;> try (exfalso; omega)
        simp only [mul_zero, add_zero]
    have hpre : (∑ a : Fin 5, ∑ b : Fin 5,
          if a < b then (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b) else 0) =
        ∑ m : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
          (((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (if a < b then η a * η b else 0) := by
      have h1 : ∀ a b : Fin 5,
          (if a < b then (∑ m : Fin 5, ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (η a * η b) else 0) =
          ∑ m : Fin 5, (((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • η m) * (if a < b then η a * η b else 0) := by
        intro a b; split_ifs
        · rw [Finset.sum_mul]
        · simp
      simp_rw [h1]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hpre]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS2 : (∑ m : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
          if a < m ∧ m < b then (-((wt5 m : A) * (eps5 ![m, i, j, a, b] : A))) • (η a * η m * η b) else 0) =
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then (-((wt5 q : A) * (eps5 ![q, i, j, p, r] : A))) • (η p * η q * η r) else 0 := by
      rw [Finset.sum_comm]
    have hS3 : (∑ m : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
          if a < b ∧ b < m then ((wt5 m : A) * (eps5 ![m, i, j, a, b] : A)) • (η a * η b * η m) else 0) =
        ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then ((wt5 r : A) * (eps5 ![r, i, j, p, q] : A)) • (η p * η q * η r) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
    rw [hS2, hS3, vol3Form, ← sumTriples_smul, sumTriples_val]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [← add_smul, ← add_smul]
      congr 1
      rw [eps5_shift_2 i j p q r, eps5_shift_3 i j p q r, eps5_shift_4 i j p q r]
      by_cases hne : eps5 ![i, j, p, q, r] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have hi := wt5_le_two i; have hj := wt5_le_two j
        have hnat : wt5 p + wt5 q + wt5 r = 6 - wt5 i - wt5 j := by omega
        have hcast : (wt5 p : A) + (wt5 q : A) + (wt5 r : A) = ((6 - wt5 i - wt5 j : ℕ) : A) := by
          rw [← hnat]; push_cast; ring
        simp only [Int.cast_neg]
        linear_combination (eps5 ![i, j, p, q, r] : A) * hcast
    · simp
  -- Combine `hdiff`, `hdTheta`, `wedge1_mul_sumPairs`, and `eps5_plucker6`:
  apply Subtype.ext
  rw [hdiff, hdTheta]
  change (∑ s : Fin 5, fs s • ExteriorAlgebra.ι A (Dz s)) * (ThetaForm z Dz i j).1 +
      (f • (((6 - wt5 i - wt5 j : ℕ) : A) • vol3Form Dz i j)).1 =
    (fs j • PhiForm z Dz i - fs i • PhiForm z Dz j).1
  unfold ThetaForm vol3Form PhiForm
  rw [wedge1_mul_sumPairs, ← sumTriples_smul, ← sumTriples_smul, ← Submodule.coe_add, ← sumTriples_add,
    ← sumTriples_smul, ← sumTriples_smul, ← sumTriples_sub]
  refine congrArg Subtype.val (sumTriples_congr Dz fun p q r _ _ => ?_)
  have h1 : fs p * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, q, r] : A)) -
      fs q * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, r] : A)) +
      fs r * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, j, p, q] : A)) =
      ∑ m : Fin 5, (wt5 m : A) * z m *
        (fs j * (eps5 ![m, i, p, q, r] : A) - fs i * (eps5 ![m, j, p, q, r] : A) +
          fs m * (eps5 ![i, j, p, q, r] : A)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hp := eps5_plucker6 fs m i j p q r
    linear_combination -(wt5 m : A) * z m * hp
  rw [h1]
  have h2 : (∑ m : Fin 5, (wt5 m : A) * z m *
        (fs j * (eps5 ![m, i, p, q, r] : A) - fs i * (eps5 ![m, j, p, q, r] : A) +
          fs m * (eps5 ![i, j, p, q, r] : A))) =
      fs j * (∑ m, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) -
      fs i * (∑ m, (wt5 m : A) * z m * (eps5 ![m, j, p, q, r] : A)) +
      (∑ m, (wt5 m : A) * z m * fs m) * (eps5 ![i, j, p, q, r] : A) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2]
  linear_combination (eps5 ![i, j, p, q, r] : A) * heuler

/-- **(L5) Vanishing of `Ω⁴` from 3 Generators:**
If `Ω¹_{A/K}` is generated over `A` by 3 elements, then `Ω⁴_{A/K} = 0`. -/
theorem deRhamModule_four_eq_zero_of_three_gens (e : Fin 3 → KaehlerDifferential K A)
    (hspan : Submodule.span A (Set.range e) = ⊤) (α : deRhamModule K A 4) : α = 0 := by
  apply Subtype.ext
  change α.1 = 0
  have hmem : α.1 ∈ Submodule.span A (Set.range (ExteriorAlgebra.ιMulti A 4)) := by
    rw [ExteriorAlgebra.ιMulti_span_fixedDegree]; exact α.2
  refine Submodule.span_induction (p := fun x _ => x = 0) ?_ rfl ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    -- Express each `v k` as `∑ j : Fin 3, c k j • e j` using `hspan`:
    have hv : ∀ k : Fin 4, ∃ c : Fin 3 → A, v k = ∑ j : Fin 3, c j • e j := by
      intro k
      have hk : v k ∈ Submodule.span A (Set.range e) := by rw [hspan]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hk
      obtain ⟨c, hc⟩ := hk
      exact ⟨c, hc.symm⟩
    choose c hc using hv
    have hv_eq : v = fun k => ∑ j : Fin 3, c k j • e j := funext hc
    rw [hv_eq]
    -- Expand `ιMulti A 4` via `MultilinearMap.map_sum_finset`:
    have hexp : ExteriorAlgebra.ιMulti A 4 (fun k => ∑ j : Fin 3, c k j • e j) =
        ∑ f : Fin 4 → Fin 3, (∏ k : Fin 4, c k (f k)) •
          ExteriorAlgebra.ιMulti A 4 (fun k => e (f k)) := by
      have h1 := ((ExteriorAlgebra.ιMulti A 4).toMultilinearMap).map_sum_finset
        (g := fun k (j : Fin 3) => c k j • e j) (A := fun _ : Fin 4 => (Finset.univ : Finset (Fin 3)))
      have hpi : Fintype.piFinset (fun _ : Fin 4 => (Finset.univ : Finset (Fin 3))) = Finset.univ := by
        ext f; simp
      rw [hpi] at h1
      change ((ExteriorAlgebra.ιMulti A 4).toMultilinearMap) (fun k => ∑ j ∈ Finset.univ, c k j • e j) = _
      rw [h1]
      refine Finset.sum_congr rfl fun f _ => ?_
      exact (ExteriorAlgebra.ιMulti A 4).map_smul_univ (fun k => c k (f k)) (fun k => e (f k))
    rw [hexp]
    refine Finset.sum_eq_zero fun f _ => ?_
    -- By pigeonhole `4 > 3`, `∃ a ≠ b` with `f a = f b`, so `ιMulti A 4 (e ∘ f) = 0`!
    have hnotinj : ¬ Function.Injective f := fun hinj => by
      have := Fintype.card_le_of_injective f hinj
      simp at this
    obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin 4, f a = f b ∧ a ≠ b := by
      by_contra hall; push Not at hall
      exact hnotinj fun a b h => hall a b h
    have hz : ExteriorAlgebra.ιMulti A 4 (fun k => e (f k)) = 0 :=
      (ExteriorAlgebra.ιMulti A 4).map_eq_zero_of_eq _ (by simp [hab]) hne
    rw [hz, smul_zero]
  · intro x y _ _ hx hy; rw [hx, hy, add_zero]
  · intro a x _ hx; rw [hx, smul_zero]

end ExtFormsDiffProof

private theorem ext5DiffBundle_proof.{u, v} : Ext5DiffBundle.{u, v} where
  PhiForm_glue_identity := @PhiForm_glue_identity.{u, v}
  PhiForm_glue := @PhiForm_glue.{u, v}
  ThetaForm_cocycle_identity := @ThetaForm_cocycle_identity.{u, v}
  ThetaForm_cocycle := @ThetaForm_cocycle.{u, v}
  deRhamDiff_smul_ThetaForm := @deRhamDiff_smul_ThetaForm.{u, v}
  deRhamModule_four_eq_zero_of_three_gens := @deRhamModule_four_eq_zero_of_three_gens.{u, v}

end Ext5DiffProof

end FptCechOmegaLift

universe u v

theorem solution : FptCechOmegaLift.Ext5DiffBundle.{u, v} :=
  FptCechOmegaLift.ext5DiffBundle_proof.{u, v}
