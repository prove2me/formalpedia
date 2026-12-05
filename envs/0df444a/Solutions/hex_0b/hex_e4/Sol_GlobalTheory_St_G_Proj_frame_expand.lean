-- Prove2me | solution 1 for GlobalTheory.St.G.Proj.frame_expand
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:42.775351+00:00
-- url     : https://prove2.me/submissions/3f5c6926-31a5-40a2-a123-cbca4a4e5abd

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Proj
open Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem solution (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (Q : Matrix (Fin X.B.I.n) (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) X.B.I.E)
    (Qi : Matrix (Fin (D.R.N 0) ⊕ (Fin D.R.rS ⊕ Fin D.R.rS ⊕ Unit)) (Fin X.B.I.n) X.B.I.E)
    (hQ : Q * Qi = 1) (hq : ∀ j i, Q i (Sum.inl j) = X.crd (qFr wt j) i)
    (he : ∀ a i, Q i (Sum.inr (Sum.inl a)) = X.eR a i)
    (hf : ∀ a i, Q i (Sum.inr (Sum.inr (Sum.inl a))) = X.fR a i)
    (hz : ∀ i, Q i (Sum.inr (Sum.inr (Sum.inr ()))) = X.zR u i) (y : VA X.B.I) :
    ∃ (w : Fin (D.R.N 0) → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) (s t : Fin D.R.rS → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)
      (r : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F),
      y = ∑ j, w j • qA X wt j + (∑ a, s a • incl X.B.I (X.eR a) + (∑ a, t a • incl X.B.I (X.fR a) +
        r • incl X.B.I (X.zR u))) := by
  let f : X.B.I.E →+* X.B.I.E ⊗[X.B.I.F] Af X.B.I.F := Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)
  set v := (Qi.map f) *ᵥ y with hv
  have h1 : (Q.map f) *ᵥ v = y := by
    rw [hv, mulVec_mulVec, ← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero f) (map_one f), one_mulVec]
  refine ⟨fun j => v (Sum.inl j), fun a => v (Sum.inr (Sum.inl a)), fun a => v (Sum.inr (Sum.inr (Sum.inl a))),
    v (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩
  conv_lhs => rw [← h1]
  funext i
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hq, he, hf, hz, qA, incl, Fintype.sum_unique]
  simp only [mul_comm]
  rfl
