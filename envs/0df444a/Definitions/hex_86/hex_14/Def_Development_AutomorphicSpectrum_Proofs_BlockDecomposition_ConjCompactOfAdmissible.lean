-- Prove2me | Definitions.hex_86.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfAdmissible
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjCompactOfAdmissible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:35:21.766638+00:00
-- url     : https://prove2.me/theorems/86148d3a-7c4d-50aa-8f25-59d195a07b43
-- title:
--   Conj Compact Of Admissible
-- statement:
--   Definitions and structural lemmas for Conj Compact Of Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjCompactOfAdmissible.lean

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_26.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryLocallyCompactHausdorff
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open GroundTheory.Automorphic.Reduction (adelicBorel posIdele diagUnits coe_diagUnits)
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.E1
namespace GlobalTheory.CompanionTheory.SiegelConj
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
def scal (s : ℝ) : Ad E := 1 - GlobalTheory.CuspRep.sInf E 1 + GlobalTheory.CuspRep.sInf E (fun _ => (s : ℂ))
variable {E}
variable {n : ℕ}
def cell (S : Set (GA E n)) (R : ℝ) : Set (Matrix (Fin n) (Fin n) (Ad E)) :=
  (fun q : GA E n × (Fin n → Fin n → ℝ) =>
    Matrix.of fun i j => (q.1 : Matrix (Fin n) (Fin n) (Ad E)) i j * scal E (q.2 i j)) ''
    (S ×ˢ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 R)
end GlobalTheory.CompanionTheory.SiegelConj
end


