-- Prove2me | Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:13.00367+00:00
-- url     : https://prove2.me/theorems/f9faf12e-6522-510b-9160-a38d58280ef6
-- title:
--   Compact Subgroups Act On Fock Vectors All Signatures
-- statement:
--   Definitions and structural lemmas for Compact Subgroups Act On Fock Vectors All Signatures, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactSubgroupsActOnFockVectorsAllSignatures.lean

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompactFockAction
section Blocks
variable {m n : ℕ}
def blockExt (ε : Fin n → Bool) (e : Bool) (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if ε i = e then a i j else if i = j then 1 else 0
def IsBlock (ε : Fin n → Bool) (a : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ i j, ε i ≠ ε j → a i j = 0
end Blocks
variable {D : D7}
section Frames
variable {V : HSp D} (A : Fr V) (τ : D.what₂.Tau)
variable {τ} {h : Matrix (Fin V.rank) (Fin V.rank) ℂ}
open Classical in

def atPl {k : ℕ} (τ : D.what₂.Tau) (h : Matrix (Fin k) (Fin k) ℂ) (ρ : D.what₂.Tau) : Matrix (Fin k) (Fin k) ℂ :=
  if ρ = τ then h else 1
end Frames
section Characters
variable {θ : InfFam D}
end Characters
section Fock
variable {V W : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (A : Fr V) (B : Fr W)
end Fock
end GlobalTheory.CompactFockAction
end


