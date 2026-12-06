-- Prove2me | solution 1 for GlobalTheory.HolRead.AntiHol.perm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:00.013244+00:00
-- url     : https://prove2.me/submissions/75e9ea8b-2387-4406-a62b-995845b0331b

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorAnnihilatedStatement
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicExtremalNegativeFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.AntiHol
variable {D : D7} (θ : InfFam D) (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)
namespace GlobalTheory.HolRead.AntiHol
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A) (e : Equiv.Perm (Fin n))
    (W : Matrix (Fin n) (Fin n) ℂ) :
    A⁻¹.submatrix id e * W.submatrix e e * (A⁻¹.submatrix id e)⁻¹ = A⁻¹ * W * A := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have h1 : (A⁻¹.submatrix id e)⁻¹ = A.submatrix e id := by
    apply Matrix.inv_eq_right_inv
    rw [submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hd, submatrix_id_id]
  rw [h1, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
end GlobalTheory.HolRead.AntiHol
