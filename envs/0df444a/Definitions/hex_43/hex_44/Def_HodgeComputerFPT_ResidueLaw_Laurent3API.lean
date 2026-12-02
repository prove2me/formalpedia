-- Prove2me | Definitions.hex_43.hex_44.Def_HodgeComputerFPT_ResidueLaw_Laurent3API
-- name    : HodgeComputerFPT_ResidueLaw_Laurent3API
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:06:35.27747+00:00
-- url     : https://prove2.me/theorems/43448b09-3465-5d7a-9d5d-99c370556113
-- title:
--   HodgeComputer definitions: ResidueLaw Laurent3API
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_Laurent3API` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_67.hex_86.Def_HodgeComputerFPT_ResidueLaw_Laurent3
import Theorems.hex_4b.hex_bb.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_laurent3

set_option autoImplicit false

open HodgeComputer.CechDeRham

namespace FptResidueLaw

universe u

lemma deRhamModule_three_eq_smul_vol3 {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A))
    (ω : deRhamModule K A 3) :
    ω = topCoord3 b ω • vol3 b :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_laurent3.{u}.deRhamModule_three_eq_smul_vol3 b ω

lemma deRhamModule_four_subsingleton_of_basis3 {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] (b : Module.Basis (Fin 3) A (KaehlerDifferential K A)) :
    Subsingleton (deRhamModule K A 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_laurent3.{u}.deRhamModule_four_subsingleton_of_basis3 b

theorem laurent3Residue_diff_eq_zero (K : Type u) [Field K] (η : deRhamModule K (Laurent3 K) 2) :
    laurent3Residue K (deRhamDiff K (Laurent3 K) 2 η) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_laurent3.{u}.laurent3Residue_diff_eq_zero K η

end FptResidueLaw


