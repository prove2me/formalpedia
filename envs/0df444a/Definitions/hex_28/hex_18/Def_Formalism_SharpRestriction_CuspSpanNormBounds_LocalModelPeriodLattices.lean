-- Prove2me | Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:01:04.767903+00:00
-- url     : https://prove2.me/theorems/28184b18-b79c-47a9-8a7c-db5529ec8d75
-- title:
--   Local Model Period Lattices
-- statement:
--   Definitions and structural lemmas for Local Model Period Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Theorems.hex_7e.hex_11.Thm_Formalism_FourierDecayAlt_P_A5x7_datum
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LocalModelPeriodLattices
section Global
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
theorem cmE (D : Formalism.BasicNotions.D7) : IsCMField D.host.E :=
  D.host.isCMField_hostE
def PlacesTau (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ l : D.host.E, ∏ τ : D.what₂.Tau, ‖D.host.emb (D.eTau τ) l‖ = ∏ w : InfinitePlace D.host.E, w l
def LaIsPeriod (δ : ∀ p, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (ν s : ℕ) : Prop :=
  ∀ t, t ∈ La M δ ν s ↔ t ∈ gdd (D := D) 1 ν ∧ t - (-1) ^ s * D.conjF t ∈ gdd (D := D) 2 ν
end Global
section Local
open Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.DoubleCosetMeasures ValuativeRel
open scoped ComplexConjugate ComplexOrder
section Points
variable {E : Type} [CommRing E]
def tr {n : ℕ} (w : Pt E n) : A5.Point E :=
  (w.blocks.map (fun b => (b.2 : ℕ)), fun i => (w.blocks.map Prod.fst).getD i 1)
theorem tr_sum {n : ℕ} (w : Pt E n) : (tr w).1.sum = n := by
  exact w.size
end Points
section PartA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
structure Ident (M : Model F E) : Prop where
  top : IsTopologicalRing E
  datum : A5.LocalDatum E M.R M.psiR
  kk : ∀ (n : ℕ) (w w' : Pt E n), M.Kk n w w' = A5.Kp M.R M.psiR (tr w) (tr w')
  modK : ∀ x : Eˣ, M.modK (x : E) = A5.modK M.R (x : E)
variable {M : Model F E}
theorem mem_Rsub (M : Model F E) (x : E) : x ∈ M.Rsub ↔ x ∈ M.R := by
  show x ∈ LinearMap.range (Algebra.linearMap M.R E) ↔ x ∈ M.R
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨r, rfl⟩
    exact r.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
theorem toAddSubgroup_Rsub (M : Model F E) : M.Rsub.toAddSubgroup = M.R.toAddSubgroup := by
  ext x
  exact mem_Rsub M x
def quotE (M : Model F E) : (E ⧸ M.Rsub) ≃ (E ⧸ M.R.toAddSubgroup) :=
  (QuotientAddGroup.quotientAddEquivOfEq (toAddSubgroup_Rsub M)).toEquiv
end PartA
section SelfDual
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end SelfDual
section Min
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
theorem finite_E (M : Model F E) : Module.Finite F E := by
  haveI := M.L.free
  exact Module.finite_of_finrank_pos (by rw [M.L.rank]; norm_num)
theorem top_of_OK (M : Model F E) (hOK : M.OK) : IsTopologicalRing E := by
  have := hOK.loc
  have := M.L.top
  have := finite_E M
  exact IsModuleTopology.isTopologicalRing F E
end Min
section Min2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Min2
section Topo
open Polynomial Topology
section Top
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
end Top
section Top2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable (L : LocE F E)
end Top2
section Top3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable [MeasurableSpace E]
end Top3
end Topo
section Meas
open Topology MeasureTheory
section Mod
variable {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [MeasurableSpace E] [BorelSpace E]
end Mod
section Mod2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Mod2
end Meas
section KKdef
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
def KK (M : Model F E) : Prop :=
  ∀ (n : ℕ) (w w' : Pt E n), M.Kk n w w' = A5.Kp M.R M.psiR (tr w) (tr w')
end KKdef
section PartA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E}
def KKAll : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK → KK M
def BBFin (M : Model F E) (r : ℕ) : Prop := ∀ w : Pt E (r + 1), {c : M.Cls r | M.BB w c ≠ 0}.Finite
end PartA
section Meas2
open Topology MeasureTheory
section Fin1
variable {A : Type} [CommRing A]
def redV (I : Ideal A) {n : ℕ} (v : Fin n → A) : Fin n → A ⧸ I := fun i => Ideal.Quotient.mk I (v i)
end Fin1
section Fin2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Fin2
section Fin3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Fin3
end Meas2
section Final
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Final
end Local
end Formalism.MainNotions.LocalModelPeriodLattices
end


