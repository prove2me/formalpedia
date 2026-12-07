-- Prove2me | Definitions.hex_7b.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExModel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExModel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:39:29.304496+00:00
-- url     : https://prove2.me/theorems/7ba8b0ea-b300-50e2-afa0-091511fb03bb
-- title:
--   Ex Model
-- statement:
--   Definitions and structural lemmas for Ex Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ExModel.lean

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_70.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyLocalFramesOfGoodData
import Definitions.hex_06.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SmoothPtPartOfSmoothPtAssociatedGraded
import Definitions.hex_d7.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_NonemptyCoverOfRelativePresentationSmoothPt
import Definitions.hex_77.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsSmoothQuotientByWeightedEquations
import Definitions.hex_f1.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsPointDerivationFramedCommutatorTangent
import Definitions.hex_20.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExistsQuotientDerivationOfShaCocycle
import Definitions.hex_76.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SixBlock
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement.ExM
def p6 : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 3), (2, 1), (1, 0), (3, 0), (1, 2)]
def p4 : Fin 4 → Fin 4 × Fin 4 := ![(0, 2), (2, 0), (0, 0), (1, 1)]
def p2 : Fin 2 → Fin 4 × Fin 4 := ![(0, 2), (2, 0)]
def wp (x : Fin 4 × Fin 4) : ℤ × ℤ := wt x.1 x.2
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
  {L : LocBase D} (F : Fr D L)
noncomputable def tOdd (k : D.T × Fin 6) : F.U :=
  (if k.1 = ⟨l, D.residueChar_mem_levelPrimes⟩ then F.r.hom D.ph else F.α k.1) (p6 k.2).1 (p6 k.2).2
noncomputable def sEq : (D.Sb × Fin 4) ⊕ Fin 2 → F.U
  | .inl k => (F.α ⟨k.1, D.mem_T k.1.2⟩ - 1) (p4 k.2).1 (p4 k.2).2
  | .inr k => D.hEl F.r.hom (p2 k).1 (p2 k).2
def wEq (D : Raw Ω c) : (D.Sb × Fin 4) ⊕ Fin 2 → ℤ × ℤ := Sum.elim (fun k => wp (p4 k.2)) fun k => wp (p2 k)
variable {S : Type} [CommRing S] [Algebra c.O S] [IsCO c.O S] (σ : F.U →ₐ[c.O] S)
end
end UpperTheory.V.GradeZeroInterpolatingElement.ExM


