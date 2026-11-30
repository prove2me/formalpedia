-- Prove2me | Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
-- name    : Formalism_LocalRingCardinality_DataRRMetric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:59:45.495488+00:00
-- url     : https://prove2.me/theorems/bc87ae0e-c887-4b65-817d-be6e10581cb3
-- title:
--   Data RRMetric
-- statement:
--   Definitions and structural lemmas for Data RRMetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataRRMetric.lean

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions
open NumberField
namespace DV
variable {D : D7}
def UL (A : AmbForm D (RowSide.sharp D)) : Set (A.MtH D.what₂.mu0).V :=
  {u | A.jAmb D.what₂.mu0 u ∈ (RowSide.sharp D).Usp D.what₂.mu0}
def quotNorm (A : AmbForm D (RowSide.sharp D)) (v : InfinitePlace D.what₂.LL) (x : (A.MtH D.what₂.mu0).V) : ℝ :=
  ⨅ u : UL A, Formalism.HermitianLatticesTheory.normAt (A.MtH D.what₂.mu0).b (A.MtH D.what₂.mu0).X v (x + u)
end DV
structure EigIdx (D : D7) (X : DivX D) where
  Pi : Type
  [fin : Fintype Pi]
  [dec : DecidableEq Pi]
  cOf : D.what₂.FT → Pi
  lam_const : ∀ j ∈ SizeData₂.lifts D, ∀ π π' e, D.what₂.isot j π ≠ ⊥ → D.what₂.isot j π' ≠ ⊥ → cOf π = cOf π' →
    X.logLam j π e = X.logLam j π' e
attribute [instance] EigIdx.fin EigIdx.dec
def DV.ftP {D : D7} {X : DivX D} (E : EigIdx D X) (σ : Fin D.what₂.Drows) : E.Pi := E.cOf (D.what₂.ft σ)
def DV.sum₃ {D : D7} {X : DivX D} (E : EigIdx D X) (j : ℕ) (c : E.Pi) : Submodule ℂ (D.what₂.Mj j) :=
  ⨆ π, ⨆ (_ : E.cOf π = c), D.what₂.isot j π
def DV.EEcpart (D : D7) {X : DivX D} (E : EigIdx D X) (c : E.Pi) : Submodule ℂ D.what₂.EE :=
  Submodule.span ℂ (D.what₂.onb '' {σ | E.cOf (D.what₂.ft σ) = c})
open Classical in

def DV.logLamC {D : D7} {X : DivX D} (E : EigIdx D X) (j : ℕ) (c : E.Pi) (e : D.what₂.LL →+* ℂ) : ℝ :=
  if h : ∃ π, E.cOf π = c ∧ D.what₂.isot j π ≠ ⊥ then X.logLam j h.choose e else 0
def RRMetricDef (D : D7) (X : DivX D) (A : AmbForm D (RowSide.sharp D)) (E : EigIdx D X) : Prop :=
  ∀ v : InfinitePlace D.what₂.LL, v ≠ InfinitePlace.mk D.what₂.embLL →
    ∀ (x : E.Pi → D.div.RR.V) (q : E.Pi → (A.MtH D.what₂.mu0).V),
      (∀ c, A.jAmb D.what₂.mu0 (q c) ∈ (RowSide.sharp D).V0 D.what₂.mu0) →
      (∀ c, D.jEE (x c) = (RowSide.sharp D).iota D.what₂.mu0 (A.jAmb D.what₂.mu0 (q c))) →
      (∀ c, D.jEE (x c) ∈ DV.EEcpart D E c) →
        Formalism.HermitianLatticesTheory.normAt D.div.RR.b D.div.RR.X v (∑ c, x c) ^ 2 =
          ∑ c, X.kapR v.embedding * Real.exp (∑ j ∈ SizeData₂.lifts D, DV.logLamC E j c v.embedding) *
            DV.quotNorm A v (q c) ^ 2
def DV.RowsRational (D : D7) {X : DivX D} (A : AmbForm D (RowSide.sharp D)) (E : EigIdx D X) : Prop :=
  Submodule.span ℂ (A.jAmb D.what₂.mu0 '' {x | A.jAmb D.what₂.mu0 x ∈ (RowSide.sharp D).V0 D.what₂.mu0}) =
    (RowSide.sharp D).V0 D.what₂.mu0 ∧
  Submodule.span ℂ (A.jAmb D.what₂.mu0 '' DV.UL A) = (RowSide.sharp D).Usp D.what₂.mu0 ∧
  (∀ x : (A.MtH D.what₂.mu0).V, A.jAmb D.what₂.mu0 x ∈ (RowSide.sharp D).V0 D.what₂.mu0 →
    ∃ y : D.div.RR.V, D.jEE y = (RowSide.sharp D).iota D.what₂.mu0 (A.jAmb D.what₂.mu0 x)) ∧
  ∀ c : E.Pi, Submodule.span ℂ (D.jEE '' {y | D.jEE y ∈ DV.EEcpart D E c}) = DV.EEcpart D E c
end Formalism.BasicNotions
end


