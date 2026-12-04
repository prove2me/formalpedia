-- Prove2me | solution 1 for GlobalTheory.AdelicLatticeIntegral.exists_nsmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:13:48.398248+00:00
-- url     : https://prove2.me/submissions/8228682e-79c6-4613-8df9-90fc5f6b3704

import Mathlib
import Definitions.hex_0a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchFiniteSetVacuum
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_ed.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RankAlgebraicDataSchrodingerModelLeAleph0
import Definitions.hex_17.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulMemLattice
import Definitions.hex_63.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetIntegralAdeleMulVecMemLatticeClosure
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ff.hex_6e.Thm_GlobalTheory_NatMultipleInLattice_exists_nsmul_mem_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
open GlobalTheory GlobalTheory.AdelicLatticeIntegral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicLatticeIntegral
theorem _root_.solution {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.IsLattice E)
    (x : Fin n → E) : ∃ D : ℕ, D ≠ 0 ∧ D • x ∈ L := by
  first
  | exact @_root_.GlobalTheory.NatMultipleInLattice.exists_nsmul_mem_lattice
  | exact _root_.GlobalTheory.NatMultipleInLattice.exists_nsmul_mem_lattice
  | (apply _root_.GlobalTheory.NatMultipleInLattice.exists_nsmul_mem_lattice <;> assumption)
  | (intros; apply _root_.GlobalTheory.NatMultipleInLattice.exists_nsmul_mem_lattice <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NatMultipleInLattice.exists_nsmul_mem_lattice <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NatMultipleInLattice.exists_nsmul_mem_lattice ..)
end GlobalTheory.AdelicLatticeIntegral
