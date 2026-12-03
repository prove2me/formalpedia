-- Prove2me | Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
-- name    : HodgeComputerFPT_GlobalOneForm_RegPrepAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:49:34.357052+00:00
-- url     : https://prove2.me/theorems/a5f30722-d648-5d80-bfd8-2625f529bd53
-- title:
--   HodgeComputer definitions: GlobalOneForm RegPrepAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegPrepAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs
import Theorems.hex_a0.hex_f6.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_prep

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

lemma eval2_homog_monic_deg {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (a b : S) {m : ℕ} {H : MvPolynomial (Fin 4) R} (hH : H.IsHomogeneous m)
    {idx : Fin 2}
    (hno : ∀ e ∈ H.support, e (if idx = 0 then (3 : Fin 4) else 2) = 0)
    (hmon : H.coeff (Finsupp.single (if idx = 0 then (2 : Fin 4) else 3) m) = 1) :
    let v : Fin 4 → Polynomial S :=
      if idx = 0 then ![Polynomial.C a, Polynomial.C b, Polynomial.X, 0]
      else ![Polynomial.C a, Polynomial.C b, 0, Polynomial.X]
    let p : Polynomial S := MvPolynomial.eval₂ (Polynomial.C.comp φ) v H
    p.Monic ∧ p.natDegree = m :=
  RegPrepBundle.eval2_homog_monic_deg HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep φ a b hH hno hmon

lemma normContact_linChange_identities {A : Type} [CommRing A] [Algebra K A]
    [Algebra LGamma A] [IsScalarTower K LGamma A]
    (M : Matrix (Fin 4) (Fin 4) K) (z : Fin 5 → A)
    (hQ2z : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hhz : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))) :
    let MR1 := M.map (algebraMap K R1)
    let _ML := M.map (algebraMap K LGamma)
    let H' := linChangeHom M FptSymbols.genericH
    let Q1' := linChangeHom MR1 Q1_R1
    let Q2' := linChangeHom MR1 Q2_R1
    let g2' := linChangeHom MR1 g2_R1
    let A' := linChangeHom MR1 A_R1
    let B' := linChangeHom MR1 B_R1
    let h' := linChangeHom MR1 h_R1
    let zbase : Fin 4 → A := fun j => z j.castSucc
    let ev : MvPolynomial (Fin 4) R1 → A := fun P => MvPolynomial.aeval zbase (MvPolynomial.map r1ToLGamma P)
    z 4 ^ 3 + MvPolynomial.aeval zbase H' = 0 ∧
    ev g2' * ev (derMvPoly derR1 Q2') + (ev A' - ev B') * ev (derMvPoly derR1 h') +
      (3 * ev Q1' ^ 2) * ev (derMvPoly derR1 Q1') = 0 ∧
    (∀ k : Fin 4, MvPolynomial.aeval zbase (MvPolynomial.pderiv k H') =
      ev g2' * ev (MvPolynomial.pderiv k Q2') + (ev A' - ev B') * ev (MvPolynomial.pderiv k h') +
      (3 * ev Q1' ^ 2) * ev (MvPolynomial.pderiv k Q1')) ∧
    3 * z 4 ^ 2 = 3 * ev Q1' ^ 2 :=
  RegPrepBundle.normContact_linChange_identities HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep M z hQ2z hhz hz4

lemma dvr_ML_comp (M : Matrix (Fin 4) (Fin 4) K) :
    (M.map (algebraMap K R1)).map r1ToLGamma = M.map (algebraMap K LGamma) :=
  RegPrepBundle.dvr_ML_comp HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep M

lemma dvr_Q2_R1_map (M : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) Q2_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) Q2_L :=
  RegPrepBundle.dvr_Q2_R1_map HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep M

lemma dvr_h_R1_map (M : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) h_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) h_L :=
  RegPrepBundle.dvr_h_R1_map HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep M

lemma dvr_Q1_R1_map (M : Matrix (Fin 4) (Fin 4) K) :
    MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) Q1_R1) =
      linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1) :=
  RegPrepBundle.dvr_Q1_R1_map HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep M

lemma dvr_Art_map (M : Matrix (Fin 4) (Fin 4) K) (j : Fin 4) :
    let ML := M.map (algebraMap K LGamma)
    linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)) =
      match j with
      | 0 => linChangeHom ML Q2_L
      | 1 => linChangeHom ML h_L
      | 2 => (3 : LGamma) • (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)) ^ 2
      | 3 => MvPolynomial.map r1ToLGamma (linChangeHom (M.map (algebraMap K R1)) g2_R1) :=
  RegPrepBundle.dvr_Art_map HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_prep M j

end FptGlobalOneForm


