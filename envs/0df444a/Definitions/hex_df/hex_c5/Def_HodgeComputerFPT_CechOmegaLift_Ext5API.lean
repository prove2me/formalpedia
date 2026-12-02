-- Prove2me | Definitions.hex_df.hex_c5.Def_HodgeComputerFPT_CechOmegaLift_Ext5API
-- name    : HodgeComputerFPT_CechOmegaLift_Ext5API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:00:49.223623+00:00
-- url     : https://prove2.me/theorems/dfc58511-72f6-582d-a10b-0b97b7337ec8
-- title:
--   HodgeComputer definitions: CechOmegaLift Ext5API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CechOmegaLift_Ext5API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCechOmegaLift.lean

import Definitions.hex_5f.hex_07.Def_HodgeComputerFPT_CechOmegaLift_Ext5
import Theorems.hex_2d.hex_ec.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_ext5_scale
import Theorems.hex_11.hex_37.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechOmegaLift_ext5_diff

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section WeightedExt5

theorem eps5_plucker {A : Type*} [CommRing A] (x : Fin 6 → Fin 5) (v : Fin 5 → A) :
    ∑ k : Fin 6, ((-1 : ℤ) ^ k.1) • (v (x k) * (eps5 (x ∘ k.succAbove) : A)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, _}.eps5_plucker x v

theorem eps5_plucker6 {A : Type*} [CommRing A] (v : Fin 5 → A) (m i j p q r : Fin 5) :
    v j * (eps5 ![m, i, p, q, r] : A) - v i * (eps5 ![m, j, p, q, r] : A) +
      v m * (eps5 ![i, j, p, q, r] : A) =
    v p * (eps5 ![m, i, j, q, r] : A) - v q * (eps5 ![m, i, j, p, r] : A) +
      v r * (eps5 ![m, i, j, p, q] : A) :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, _}.eps5_plucker6 v m i j p q r

lemma sum_wt5_of_eps5_ne_zero {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0) :
    ∑ s : Fin 5, wt5 (y s) = 6 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.sum_wt5_of_eps5_ne_zero hy

lemma prod_of_eps5_ne_zero {R : Type*} [CommMonoid R] {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0)
    (f : Fin 5 → R) : ∏ s : Fin 5, f (y s) = ∏ s : Fin 5, f s :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, _}.prod_of_eps5_ne_zero hy f

lemma eps5_shift_2 (a b c d e : Fin 5) : eps5 ![c, a, b, d, e] = eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_shift_2 a b c d e

lemma eps5_shift_3 (a b c d e : Fin 5) : eps5 ![d, a, b, c, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_shift_3 a b c d e

lemma eps5_shift_4 (a b c d e : Fin 5) : eps5 ![e, a, b, c, d] = eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_shift_4 a b c d e

lemma eps5_swap_01 (a b c d e : Fin 5) : eps5 ![b, a, c, d, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_01 a b c d e

lemma eps5_swap_12 (a b c d e : Fin 5) : eps5 ![a, c, b, d, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_12 a b c d e

lemma eps5_swap_23 (a b c d e : Fin 5) : eps5 ![a, b, d, c, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_23 a b c d e

lemma eps5_swap_34 (a b c d e : Fin 5) : eps5 ![a, b, c, e, d] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_34 a b c d e

lemma eps5_swap_02 (a b c d e : Fin 5) : eps5 ![c, b, a, d, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_02 a b c d e

lemma eps5_swap_03 (a b c d e : Fin 5) : eps5 ![d, b, c, a, e] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_03 a b c d e

lemma eps5_swap_04 (a b c d e : Fin 5) : eps5 ![e, b, c, d, a] = -eps5 ![a, b, c, d, e] :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.{0, 0}.eps5_swap_04 a b c d e

section ExtForms

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

lemma sumPairs_congr {c₁ c₂ : Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ a b, a < b → c₁ a b = c₂ a b) : sumPairs c₁ ω = sumPairs c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_congr ω h

lemma sumTriples_congr {c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ p q r, p < q → q < r → c₁ p q r = c₂ p q r) : sumTriples c₁ ω = sumTriples c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_congr ω h

lemma sumPairs_add (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b + c₂ a b) ω = sumPairs c₁ ω + sumPairs c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_add c₁ c₂ ω

lemma sumPairs_sub (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b - c₂ a b) ω = sumPairs c₁ ω - sumPairs c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_sub c₁ c₂ ω

lemma sumPairs_smul (r : A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => r * c a b) ω = r • sumPairs c ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumPairs_smul r c ω

lemma sumTriples_add (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r + c₂ p q r) ω = sumTriples c₁ ω + sumTriples c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_add c₁ c₂ ω

lemma sumTriples_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r - c₂ p q r) ω = sumTriples c₁ ω - sumTriples c₂ ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_sub c₁ c₂ ω

lemma sumTriples_smul (s : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => s * c p q r) ω = s • sumTriples c ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.sumTriples_smul s c ω

lemma wedge1_mul_sumSingles (u c : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ b : Fin 5, c b • ExteriorAlgebra.ι A (ω b)) =
    (sumPairs (fun a b => u a * c b - u b * c a) ω).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.wedge1_mul_sumSingles u c ω

lemma wedge1_mul_sumPairs (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * (sumPairs c ω).1 =
    (sumTriples (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.wedge1_mul_sumPairs u c ω

lemma ThetaForm_self (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    ThetaForm z ω i i = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.ThetaForm_self z ω i

lemma ThetaForm_anticomm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    ThetaForm z ω j i = -ThetaForm z ω i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.ThetaForm_anticomm z ω i j

theorem PhiForm_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i : Fin 5) :
    PhiForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i =
    (lam ^ (6 - wt5 i)) • PhiForm z ω i :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.PhiForm_scale z ω lam dlam i

theorem ThetaForm_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i j : Fin 5) :
    ThetaForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i j =
    (lam ^ (6 - wt5 i - wt5 j)) • ThetaForm z ω i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.ThetaForm_scale z ω lam dlam i j

theorem PhiForm_diag_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (c : Fin 5 → A) (i : Fin 5) :
    c i • PhiForm (fun s => c s * z s) (fun s => c s • ω s) i =
    (∏ s : Fin 5, c s) • PhiForm z ω i :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.PhiForm_diag_scale z ω c i

theorem ThetaForm_diag_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (c : Fin 5 → A) (i j : Fin 5) :
    (c i * c j) • ThetaForm (fun s => c s * z s) (fun s => c s • ω s) i j =
    (∏ s : Fin 5, c s) • ThetaForm z ω i j :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale.ThetaForm_diag_scale z ω c i j

theorem PhiForm_glue_identity (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    (G j • PhiForm z ω i - G i • PhiForm z ω j).1 =
    (-(∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol3Form ω i j).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * (ThetaForm z ω i j).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff.PhiForm_glue_identity z G ω i j

theorem PhiForm_glue {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (heuler : ∑ m : Fin 5, (wt5 m : A) * z m * G m = 0)
    (hdG : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G j • PhiForm z ω i = G i • PhiForm z ω j :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff.PhiForm_glue heuler hdG i j

theorem ThetaForm_cocycle_identity (z G : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (i j r : Fin 5) :
    (G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j).1 =
    ((∑ m : Fin 5, (wt5 m : A) * z m * G m) • vol2Form ω i j r).1 +
    (∑ s : Fin 5, G s • ExteriorAlgebra.ι A (ω s)) * PsiForm z ω i j r :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff.ThetaForm_cocycle_identity z G ω i j r

theorem ThetaForm_cocycle {z G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (heuler : ∑ m : Fin 5, (wt5 m : A) * z m * G m = 0)
    (hdG : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G i • ThetaForm z ω j r - G j • ThetaForm z ω i r + G r • ThetaForm z ω i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff.ThetaForm_cocycle heuler hdG i j r

theorem deRhamDiff_smul_ThetaForm (z : Fin 5 → A) (i j : Fin 5) (f : A) (fs : Fin 5 → A)
    (hdf : KaehlerDifferential.D K A f = ∑ s : Fin 5, fs s • KaehlerDifferential.D K A (z s))
    (heuler : ((6 - wt5 i - wt5 j : ℕ) : A) * f + ∑ s : Fin 5, (wt5 s : A) * z s * fs s = 0) :
    deRhamDiff K A 2 (f • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
    fs j • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i -
      fs i • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff.deRhamDiff_smul_ThetaForm z i j f fs hdf heuler

theorem deRhamModule_four_eq_zero_of_three_gens (e : Fin 3 → KaehlerDifferential K A)
    (hspan : Submodule.span A (Set.range e) = ⊤) (α : deRhamModule K A 4) : α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_diff.deRhamModule_four_eq_zero_of_three_gens e hspan α

end ExtForms

end WeightedExt5

end FptCechOmegaLift


