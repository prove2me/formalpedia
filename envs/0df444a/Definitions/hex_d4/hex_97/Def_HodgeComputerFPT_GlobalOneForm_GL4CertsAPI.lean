-- Prove2me | Definitions.hex_d4.hex_97.Def_HodgeComputerFPT_GlobalOneForm_GL4CertsAPI
-- name    : HodgeComputerFPT_GlobalOneForm_GL4CertsAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:41:42.322517+00:00
-- url     : https://prove2.me/theorems/d4973d7f-a5ad-562a-b3b3-aca74e99ae70
-- title:
--   HodgeComputer definitions: GlobalOneForm GL4CertsAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_GL4CertsAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_31.hex_1b.Def_HodgeComputerFPT_GlobalOneForm_GL4Certs
import Theorems.hex_1b.hex_9f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_gl4_certs

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

open FptNormContactSeed FptNormContactMap

theorem exists_artMatL_linChange (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) :
    let ML := M.map (algebraMap K LGamma)
    let f' : Fin 4 → MvPolynomial (Fin 4) LGamma :=
      fun j => linChangeHom ML (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j))
    ∃ A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma),
      (∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j)) ∧
      (∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 = ∑ j : Fin 4, A' i j * f' j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_gl4_certs.exists_artMatL_linChange M hM

theorem smooth_linChange_C_L (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) (k : Fin 4) :
    let ML := M.map (algebraMap K LGamma)
    let Q2' := linChangeHom ML Q2_L
    let h' := linChangeHom ML h_L
    (MvPolynomial.X k : MvPolynomial (Fin 4) LGamma) ^ 21 ∈
      Ideal.span ({Q2', h'} ∪ Set.range fun ab : Fin 4 × Fin 4 =>
        MvPolynomial.pderiv ab.1 Q2' * MvPolynomial.pderiv ab.2 h' -
        MvPolynomial.pderiv ab.2 Q2' * MvPolynomial.pderiv ab.1 h') :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_gl4_certs.smooth_linChange_C_L M hM k

theorem smooth_linChange_H (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) :
    ∀ k : Fin 4, ∃ N : ℕ, (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j (linChangeHom M FptSymbols.genericH)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_gl4_certs.smooth_linChange_H M hM

end FptGlobalOneForm


