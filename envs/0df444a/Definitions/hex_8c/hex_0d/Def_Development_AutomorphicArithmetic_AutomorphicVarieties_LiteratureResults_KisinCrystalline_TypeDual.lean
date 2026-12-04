-- Prove2me | Definitions.hex_8c.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeDual
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:55:09.217091+00:00
-- url     : https://prove2.me/theorems/8c0dd26c-46bb-557f-93e3-0375d7bdf5f8
-- title:
--   Type Dual
-- statement:
--   Definitions and structural lemmas for Type Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KisinCrystalline/TypeDual.lean

import Definitions.hex_04.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinDefs
import Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Definitions.hex_ae.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CycFacts
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_e5.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_KisinPhiModules_TypeDualTwistIff
import Theorems.hex_10.hex_c3.Thm_UpperTheory_V_Loc_Thick_Red_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc UpperTheory.V.Lit GlobalTheory.Pst GlobalTheory.RegularRing GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation
noncomputable section
namespace UpperTheory.V.Lit.TypeDual
section Alg
variable {Q A V F P J ι : Type} [Field Q] [CommRing A] [Algebra Q A] [AddCommGroup V] [Module A V] [Module Q V]
  [IsScalarTower Q A V] [Field F] [Algebra Q F] [CommRing P] [Algebra Q P] [Algebra F P] [IsScalarTower Q F P]
  [Fintype J] [Fintype ι] (α : Basis J Q A)
end Alg
section Dual
variable {l : ℕ} [Fact l.Prime]
end Dual
section Cov
variable {l : ℕ} [Fact l.Prime] {A V : Type} [CommRing A] [Algebra ℚ_[l] A]
  [AddCommGroup V] [Module A V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V]
local notation "ci" => crisIncl (PP l) ℚ_[l] V
local notation "cm" => TensorProduct.comm ℚ_[l] (Bst (PP l)) V
def jU (A : Type) [CommRing A] [Algebra ℚ_[l] A] (L : FinExt l) :
    A ⊗[ℚ_[l]] ↥(K0 L) →ₐ[ℚ_[l]] A ⊗[ℚ_[l]] ↥(MaximalUnramifiedExtension l) :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IntermediateField.inclusion (inf_le_right : K0 L ≤ MaximalUnramifiedExtension l))
variable [FiniteDimensional ℚ_[l] V]
variable [Module.Finite ℚ_[l] A]
end Cov
end UpperTheory.V.Lit.TypeDual
end
open UpperTheory.V.Lit UpperTheory.V.Published


