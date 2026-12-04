-- Prove2me | Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:43:38.524004+00:00
-- url     : https://prove2.me/theorems/2b74602a-06fe-5511-9c9f-3e8b60e022c2
-- title:
--   Fock Vacuum Real Restriction Gaussian Entire
-- statement:
--   Definitions and structural lemmas for Fock Vacuum Real Restriction Gaussian Entire, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumRealRestrictionGaussianEntire.lean

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockPos
end GlobalTheory.FockPos
open GlobalTheory.FockCompare GlobalTheory.VacUnique
noncomputable section
namespace GlobalTheory.FockPos
variable {D : D7}
def frLin {S T : HSp D} (frS : GL (Fin S.rank) D.host.E) (frT : GL (Fin T.rank) D.host.E) :
    Formalism.MainNotions.TaylorLogMetric.VC D S.rank T.rank →L[ℂ] RW T S :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z τ => (frAt frT τ * Matrix.of (Z τ) * (frAt frS τ)⁻¹ : Matrix (Fin T.rank) (Fin S.rank) ℂ)
      map_add' := fun Y Z => by
        funext τ
        show (frAt frT τ * (Matrix.of (Y τ) + Matrix.of (Z τ)) * (frAt frS τ)⁻¹ : Matrix (Fin T.rank) (Fin S.rank) ℂ) = _ + _
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Z => by
        funext τ
        show (frAt frT τ * (c • Matrix.of (Z τ)) * (frAt frS τ)⁻¹ : Matrix (Fin T.rank) (Fin S.rank) ℂ) = c • _
        rw [Matrix.mul_smul, Matrix.smul_mul] }
end GlobalTheory.FockPos
end


